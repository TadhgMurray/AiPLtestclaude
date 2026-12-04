#include "util.h"
#include <strings.h>
#include <unistd.h>

int error_count = 0, warning_count = 0;
bool quiet_warnings = false;

// ---- arena ----
static char *arena_cur = NULL;
static size_t arena_left = 0;

void *xalloc(size_t n) {
    n = (n + 15) & ~(size_t)15;
    if (n > arena_left) {
        size_t chunk = n > (1u << 20) ? n : (1u << 20);
        arena_cur = calloc(1, chunk);
        if (!arena_cur) { fprintf(stderr, "csafe: out of memory\n"); exit(2); }
        arena_left = chunk;
    }
    void *p = arena_cur;
    arena_cur += n;
    arena_left -= n;
    return p;
}

void *xgrow(void *p, size_t oldn, size_t newn) {
    void *q = xalloc(newn);
    if (p && oldn) memcpy(q, p, oldn);
    return q;
}

char *xstrndup(const char *s, size_t n) {
    char *p = xalloc(n + 1);
    memcpy(p, s, n);
    p[n] = 0;
    return p;
}

char *xfmt(const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    char *p = xalloc((size_t)n + 1);
    vsnprintf(p, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return p;
}

// ---- interning ----
typedef struct InternEnt { const char *s; size_t n; struct InternEnt *next; } InternEnt;
#define INTERN_BUCKETS 8192
static InternEnt *intern_tab[INTERN_BUCKETS];

const char *intern_n(const char *s, size_t n) {
    uint64_t h = 1469598103934665603ull;
    for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ull; }
    InternEnt **b = &intern_tab[h % INTERN_BUCKETS];
    for (InternEnt *e = *b; e; e = e->next)
        if (e->n == n && memcmp(e->s, s, n) == 0) return e->s;
    InternEnt *e = xalloc(sizeof *e);
    e->s = xstrndup(s, n);
    e->n = n;
    e->next = *b;
    *b = e;
    return e->s;
}

const char *intern(const char *s) { return intern_n(s, strlen(s)); }

// ---- string builder ----
static void sb_need(SB *b, size_t extra) {
    if (b->len + extra + 1 > b->cap) {
        size_t ncap = b->cap ? b->cap * 2 : 256;
        while (ncap < b->len + extra + 1) ncap *= 2;
        char *nd = malloc(ncap);
        if (!nd) { fprintf(stderr, "csafe: out of memory\n"); exit(2); }
        if (b->data) { memcpy(nd, b->data, b->len); free(b->data); }
        b->data = nd;
        b->cap = ncap;
    }
}
void sb_putc(SB *b, char c) { sb_need(b, 1); b->data[b->len++] = c; b->data[b->len] = 0; }
void sb_putn(SB *b, const char *s, size_t n) { sb_need(b, n); memcpy(b->data + b->len, s, n); b->len += n; b->data[b->len] = 0; }
void sb_puts(SB *b, const char *s) { sb_putn(b, s, strlen(s)); }
void sb_printf(SB *b, const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    sb_need(b, (size_t)n);
    vsnprintf(b->data + b->len, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    b->len += (size_t)n;
}
char *sb_str(SB *b) { sb_need(b, 0); b->data[b->len] = 0; return b->data; }

// ---- source files ----
typedef struct { const char *path; const char *text; const char *shown; } SrcFile;
static VEC(SrcFile) srcs;

int src_add(const char *path, const char *text) {
    SrcFile f = { intern(path), text };
    vec_push(srcs, f);
    return srcs.len - 1;
}
const char *src_path(int file) { return file >= 0 && file < srcs.len ? srcs.data[file].path : "?"; }

// A file of the standard library is shown in messages as `lib/NAME.csafe`, wherever it is installed.
void src_mark_lib(int file) {
    if (file < 0 || file >= srcs.len) return;
    const char *p = srcs.data[file].path, *base = strrchr(p, '/');
    srcs.data[file].shown = intern(xfmt("lib/%s", base ? base + 1 : p));
}
static const char *src_shown(int file) {
    return file >= 0 && file < srcs.len && srcs.data[file].shown ? srcs.data[file].shown : src_path(file);
}
const char *src_text(int file) { return file >= 0 && file < srcs.len ? srcs.data[file].text : ""; }

char *read_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n < 0) { fclose(f); return NULL; }
    char *buf = xalloc((size_t)n + 1);
    size_t got = fread(buf, 1, (size_t)n, f);
    fclose(f);
    buf[got] = 0;
    return buf;
}

// ---- messages ----
// A message is a headline, the line of source it is about with a marker under the
// problem, and any number of extra lines. The text handed to error_at or warn_at may
// hold several lines: the first is the headline, and each later one ("help: ..." or
// "note: ...") is printed under the source line. note_at adds a second place to the
// message before it. Warnings are held back and printed only if there is no error.
int message_color = 0;
bool message_json = false;

static int shown_errors;
static bool last_hidden;      // the last message was not printed, so its notes are not either
static bool last_warning;     // the last message was a warning, so its notes wait with it
static bool at_exit_set;
static int use_color = -1;
static SB held;               // the warnings so far
static SB json;               // the message being put together, when messages are printed as JSON
typedef struct { Loc loc; const char *text; } Seen;
static VEC(Seen) seen;

static const char *paint(const char *code) {
    if (use_color < 0) {
        const char *term = getenv("TERM");
        use_color = message_color == 1 ||
                    (message_color == 0 && !message_json && isatty(2) && !getenv("NO_COLOR") && !(term && strcmp(term, "dumb") == 0));
    }
    return use_color ? code : "";
}
#define C_RESET paint("\033[0m")
#define C_BOLD  paint("\033[1m")
#define C_EDGE  paint("\033[1;34m")

static const char *kind_color(const char *kind) {
    switch (kind[0]) {
    case 'e': return paint("\033[1;31m");
    case 'w': return paint("\033[1;33m");
    case 'h': return paint("\033[1;32m");
    default: return paint("\033[1;36m");
    }
}

// The line of source a place is on. False if the place has no line.
static bool source_line(Loc loc, const char **start, const char **end) {
    if (loc.line <= 0) return false;
    const char *t = src_text(loc.file);
    int line = 1;
    while (*t && line < loc.line) { if (*t == '\n') line++; t++; }
    if (line != loc.line) return false;
    const char *e = t;
    while (*e && *e != '\n') e++;
    *start = t;
    *end = e;
    return true;
}

static bool word_char(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || ((unsigned char)c & 0x80);
}

// How many characters the marker under a place covers: the whole word, number, text or
// operator that starts there.
static int mark_width(const char *p, const char *e) {
    static const char *const ops[] = {
        "<<=", ">>=", "+%=", "-%=", "*%=", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "%=",
        "&=", "|=", "^=", "<<", ">>", "+%", "-%", "*%", "++", "--", "=>", "..", "??", NULL };
    if (p >= e) return 1;
    const char *q = p;
    if (*p >= '0' && *p <= '9') {
        // digits, a point with a digit after it, and the sign of an exponent, as in `1.5e-3`
        while (q < e && (word_char(*q) || (q + 1 < e && q[1] >= '0' && q[1] <= '9' &&
               (*q == '.' || ((*q == '-' || *q == '+') && (q[-1] == 'e' || q[-1] == 'E') && !(p[0] == '0' && p + 1 < e && (p[1] == 'x' || p[1] == 'X'))))))) q++;
    } else if (p + 2 < e && p[0] == '"' && p[1] == '"' && p[2] == '"') {   // the start of text on several lines
        q = p + 3;
    } else if (*p == 'r' && p + 1 < e && p[1] == '"') {          // raw text: `\` means itself
        q = p + 2;
        while (q < e && *q != '"') q++;
        if (q < e) q++;
    } else if (word_char(*p)) {
        while (q < e && word_char(*q)) q++;
    } else if (*p == '"' || *p == '\'') {
        q++;
        while (q < e && *q != *p) { if (*q == '\\' && q + 1 < e) q++; q++; }
        if (q < e) q++;
    } else {
        q++;
        for (int i = 0; ops[i]; i++) {
            size_t n = strlen(ops[i]);
            if ((size_t)(e - p) >= n && memcmp(p, ops[i], n) == 0) { q = p + n; break; }
        }
    }
    int n = 0;
    for (; p < q; p++) if (((unsigned char)*p & 0xC0) != 0x80) n++;
    return n > 0 ? n : 1;
}

// The byte a place's column points at. The column counts characters, not bytes.
static const char *mark_start(Loc loc, const char *t, const char *e) {
    for (int i = 1; i < loc.col && t < e; i++) {
        t++;
        while (t < e && ((unsigned char)*t & 0xC0) == 0x80) t++;
    }
    return t;
}

// How far each expression reaches, as the parser noted it. A later note for the same place
// replaces an earlier one.
typedef struct { Loc at, first, last; } Span;
static VEC(Span) spans;

void span_note(Loc at, Loc first, Loc last) {
    Span s = { at, first, last };
    vec_push(spans, s);
}

// Where the code on a line ends: before a `//` comment and before the blanks at the end.
static const char *code_end(const char *t, const char *e) {
    const char *q = t;
    char in = 0;
    for (; q < e; q++) {
        if (in) { if (*q == '\\' && q + 1 < e) q++; else if (*q == in) in = 0; }
        else if (*q == '"' || *q == '\'') in = *q;
        else if (*q == '/' && q + 1 < e && q[1] == '/') break;
    }
    while (q > t && (q[-1] == ' ' || q[-1] == '\t' || q[-1] == '\r')) q--;
    return q;
}

// The column of a byte of the line that starts at `t`. Columns count characters.
static int column_of(const char *t, const char *p) {
    int n = 1;
    for (; t < p; t++) if (((unsigned char)*t & 0xC0) != 0x80) n++;
    return n;
}

// The columns a marker covers on the line `t`..`e`. The word at the place itself is `*width`
// columns from `*col`. The whole expression there, if the parser noted one, is `*from`..`*to`:
// as much of it as is on this line.
static void mark_columns(Loc loc, const char *t, const char *e, int *col, int *width, int *from, int *to) {
    const char *m = mark_start(loc, t, e);
    *col = column_of(t, m);
    *width = mark_width(m, e);
    *from = *col;
    *to = *col + *width - 1;
    for (int i = spans.len - 1; i >= 0; i--) {
        Span *s = &spans.data[i];
        if (s->at.file != loc.file || s->at.line != loc.line || s->at.col != loc.col) continue;
        int a = *from, b = *to;
        if (s->first.line == loc.line) a = s->first.col;
        else if (s->first.line < loc.line) {           // it starts on a line above: from the first character of this one
            const char *q = t;
            while (q < e && (*q == ' ' || *q == '\t')) q++;
            a = column_of(t, q);
        }
        if (s->last.line == loc.line) b = s->last.col + mark_width(mark_start(s->last, t, e), e) - 1;
        else if (s->last.line > loc.line) b = column_of(t, code_end(t, e)) - 1;   // it ends on a line below
        if (a < *from) *from = a;
        if (b > *to) *to = b;
        break;
    }
}

// The marker line for a place on the source line `t`..`e`: blanks up to the expression (a tab
// where the source has one, so that the two lines stay in step), then `^` under the word at
// the place and `~` under the rest of the expression it belongs to. `color` is written where
// the marker starts.
static void put_marker(SB *o, Loc loc, const char *t, const char *e, const char *color) {
    int col, width, from, to;
    mark_columns(loc, t, e, &col, &width, &from, &to);
    const char *p = t;
    for (int c = 1; c <= to; c++) {
        if (c == from) sb_puts(o, color);
        if (p < e && *p == '\t') sb_putc(o, '\t');
        else sb_putc(o, c < from ? ' ' : c >= col && c < col + width ? '^' : '~');
        if (p < e) { p++; while (p < e && ((unsigned char)*p & 0xC0) == 0x80) p++; }
    }
}

// The source line with its number, and the marker under it. Returns the width of the left edge.
static int show_source(SB *o, Loc loc, const char *kind) {
    const char *t, *e;
    if (!source_line(loc, &t, &e)) return 1;
    int w = 1;
    for (int n = loc.line; n >= 10; n /= 10) w++;
    sb_printf(o, "%s%*s |%s\n", C_EDGE, w, "", C_RESET);
    sb_printf(o, "%s%*d |%s %.*s\n", C_EDGE, w, loc.line, C_RESET, (int)(e - t), t);
    sb_printf(o, "%s%*s |%s ", C_EDGE, w, "", C_RESET);
    put_marker(o, loc, t, e, kind_color(kind));
    sb_printf(o, "%s\n", C_RESET);
    return w;
}

// The source text of a call from its name to its closing bracket, `old(xs[0])`, when it is all
// on one line; NULL otherwise.
char *source_call_text(Loc loc) {
    const char *t, *e;
    if (!source_line(loc, &t, &e)) return NULL;
    const char *p = mark_start(loc, t, e), *q = p;
    int depth = 0;
    char quote = 0;
    for (; q < e; q++) {
        if (quote) { if (*q == '\\') q++; else if (*q == quote) quote = 0; continue; }
        if (*q == '"' || *q == '\'') quote = *q;
        else if (*q == '(' || *q == '[' || *q == '{') depth++;
        else if (*q == ')' || *q == ']' || *q == '}') { if (--depth == 0) return xstrndup(p, (size_t)(q + 1 - p)); }
    }
    return NULL;
}

// For a stop at run time, which the program reports itself: the line of source a place is on,
// and the marker line that goes under it. False if the place has no line.
bool source_excerpt(Loc loc, const char **text, const char **mark) {
    const char *t, *e;
    if (!source_line(loc, &t, &e)) return false;
    SB m = {0};
    put_marker(&m, loc, t, e, "");
    *text = xstrndup(t, (size_t)(e - t));
    *mark = xstrndup(m.data ? m.data : "", m.len);
    free(m.data);
    return true;
}

// An extra line of a message. The word of a "help: ..." or "note: ..." line is coloured.
static void show_extra(SB *o, int w, const char *line, size_t n) {
    const char *kind = n > 6 && memcmp(line, "help: ", 6) == 0 ? "help" : n > 6 && memcmp(line, "note: ", 6) == 0 ? "note" : NULL;
    sb_printf(o, "%s%*s =%s ", C_EDGE, w, "", C_RESET);
    if (kind) sb_printf(o, "%s%s%s%.*s\n", kind_color(kind), kind, C_RESET, (int)n - 4, line + 4);
    else sb_printf(o, "%.*s\n", (int)n, line);
}

static void json_text(const char *s, size_t n) {
    sb_putc(&json, '"');
    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '"' || c == '\\') { sb_putc(&json, '\\'); sb_putc(&json, (char)c); }
        else if (c == '\n') sb_puts(&json, "\\n");
        else if (c == '\t') sb_puts(&json, "\\t");
        else if (c < 0x20) sb_printf(&json, "\\u%04x", c);
        else sb_putc(&json, (char)c);
    }
    sb_putc(&json, '"');
}

static void json_place(Loc loc) {
    const char *t, *e;
    int col = 0, width = 0, from = 0, to = 0;
    if (source_line(loc, &t, &e)) mark_columns(loc, t, e, &col, &width, &from, &to);
    const char *path = loc.line > 0 ? src_path(loc.file) : "";
    sb_puts(&json, "\"file\":");
    json_text(path, strlen(path));
    sb_printf(&json, ",\"line\":%d,\"column\":%d,\"width\":%d,\"start\":%d,\"end\":%d,\"message\":",
              loc.line > 0 ? loc.line : 0, loc.line > 0 ? loc.col : 0, width, from, to);
}

// Closes the JSON message being put together and prints it, or holds it if it is a warning.
static void json_end(void) {
    if (!json.len) return;
    sb_puts(&json, "]}\n");
    if (last_warning) sb_puts(&held, sb_str(&json));
    else fputs(sb_str(&json), stderr);
    json.len = 0;
}

// Prints the warnings held back so far, unless an error was printed: then they would only
// be in the way. Called once the program has been checked, and again when the compiler exits.
void show_warnings(void) {
    if (message_json) json_end();
    if (held.len && !shown_errors) fputs(sb_str(&held), stderr);
    held.len = 0;
}

static void flush_later(void);

static void messages_end(void) {
    flush_later();
    show_warnings();
    if (!shown_errors || message_json) return;
    fprintf(stderr, "\n%scsafe: %d error%s%s\n", C_BOLD, shown_errors, shown_errors == 1 ? "" : "s", C_RESET);
}

static char *xvfmt(const char *fmt, va_list ap) {
    va_list ap2;
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    char *p = xalloc((size_t)n + 1);
    vsnprintf(p, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return p;
}

// Puts one message together and prints or holds it. False if the same message was
// already given for the same place.
static bool vreport(Loc loc, const char *kind, const char *fmt, va_list ap) {
    char *msg = xvfmt(fmt, ap);
    bool is_note = kind[0] == 'n';
    if (!at_exit_set) { at_exit_set = true; atexit(messages_end); }
    if (!is_note) {
        const char *key = intern(msg);
        for (int i = 0; i < seen.len; i++) {
            Seen *s = &seen.data[i];
            if (s->text == key && s->loc.file == loc.file && s->loc.line == loc.line && s->loc.col == loc.col) return false;
        }
        Seen s = { loc, key };
        vec_push(seen, s);
    }
    size_t head = strcspn(msg, "\n");
    if (message_json) {
        if (!is_note) {
            json_end();
            last_warning = kind[0] == 'w';
            sb_printf(&json, "{\"kind\":\"%s\",", kind);
        } else {
            if (!json.len) return false;
            if (json.data[json.len - 1] != '[') sb_putc(&json, ',');
            sb_putc(&json, '{');
        }
        json_place(loc);
        json_text(msg, head);
        if (is_note) { sb_putc(&json, '}'); return true; }
        sb_puts(&json, ",\"lines\":[");
        for (const char *p = msg + head; *p; ) {
            p++;
            size_t n = strcspn(p, "\n");
            if (p != msg + head + 1) sb_putc(&json, ',');
            json_text(p, n);
            p += n;
        }
        sb_puts(&json, "],\"notes\":[");
        return true;
    }
    if (!is_note) last_warning = kind[0] == 'w';
    SB o = {0};
    if (!is_note && (last_warning ? held.len != 0 : shown_errors != 0)) sb_putc(&o, '\n');
    if (loc.line > 0) sb_printf(&o, "%s%s:%d:%d: %s", C_BOLD, src_shown(loc.file), loc.line, loc.col, C_RESET);
    else sb_printf(&o, "%scsafe: %s", C_BOLD, C_RESET);
    sb_printf(&o, "%s%s:%s %s%.*s%s\n", kind_color(kind), kind, C_RESET, C_BOLD, (int)head, msg, C_RESET);
    int w = show_source(&o, loc, kind);
    for (const char *p = msg + head; *p; ) {
        p++;
        size_t n = strcspn(p, "\n");
        show_extra(&o, w, p, n);
        p += n;
    }
    if (last_warning) sb_puts(&held, sb_str(&o));
    else fputs(sb_str(&o), stderr);
    free(o.data);
    return true;
}

// Notes that belong to the error reported last but come after the notes its caller gives:
// the calls that chose the types a body was checked with.
typedef struct { Loc loc; const char *text; } LaterNote;
static VEC(LaterNote) later;
Loc (*error_place)(Loc loc);

void later_note(Loc loc, const char *text) {
    LaterNote n = { loc, text };
    vec_push(later, n);
}

static void flush_later(void) {
    if (!later.len) return;
    int n = later.len;
    LaterNote *ns = later.data;
    later.data = NULL;
    later.len = later.cap = 0;
    for (int i = 0; i < n; i++) note_at(ns[i].loc, "%s", ns[i].text);
}

void error_at(Loc loc, const char *fmt, ...) {
    flush_later();
    if (error_place) loc = error_place(loc);
    va_list ap;
    va_start(ap, fmt);
    last_hidden = !vreport(loc, "error", fmt, ap);
    va_end(ap);
    error_count++;
    if (last_hidden) later.len = 0;
    if (!last_hidden && ++shown_errors >= 20) {   // a message that was not shown again does not count
        flush_later();
        if (message_json) { json_end(); fputs("{\"kind\":\"stopped\",\"message\":\"too many errors, giving up\"}\n", stderr); }
        else fputs("\ncsafe: too many errors, giving up\n", stderr);
        exit(1);
    }
}

void warn_at(Loc loc, const char *fmt, ...) {
    flush_later();
    warning_count++;
    last_hidden = true;
    if (quiet_warnings) return;
    va_list ap;
    va_start(ap, fmt);
    last_hidden = !vreport(loc, "warning", fmt, ap);
    va_end(ap);
}

// A second place that belongs to the message given just before.
void note_at(Loc loc, const char *fmt, ...) {
    if (last_hidden || loc.line <= 0) return;
    va_list ap;
    va_start(ap, fmt);
    vreport(loc, "note", fmt, ap);
    va_end(ap);
}

void fatal(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    if (message_json) {
        char *msg = xvfmt(fmt, ap);
        json_end();
        last_warning = false;
        sb_puts(&json, "{\"kind\":\"fatal\",");
        json_place((Loc){ 0, 0, 0 });
        json_text(msg, strlen(msg));
        sb_puts(&json, ",\"lines\":[],\"notes\":[");
        json_end();
    } else {
        fprintf(stderr, "csafe: ");
        vfprintf(stderr, fmt, ap);
        fputc('\n', stderr);
    }
    va_end(ap);
    exit(2);
}

// ---- the closest name ----
// When a name is not found, the checker offers every name that would have been allowed
// there, and the closest one is suggested.
static const char *near_name, *near_best;
static int near_best_d;
static bool near_other;       // the best match is another language's name for the same thing

// What people coming from other languages write, and what it is called here.
static const char *const other_names[][2] = {
    { "length", "len" }, { "size", "len" }, { "count", "len" }, { "strlen", "len" },
    { "println", "print" }, { "printf", "print" }, { "puts", "print" }, { "echo", "print" },
    { "input", "read_line" }, { "readline", "read_line" }, { "getline", "read_line" }, { "gets", "read_line" },
    { "atoi", "parse_int" }, { "stoi", "parse_int" }, { "parseInt", "parse_int" }, { "to_int", "parse_int" },
    { "atof", "parse_float" }, { "stof", "parse_float" }, { "parseFloat", "parse_float" }, { "to_float", "parse_float" },
    { "append", "push" }, { "push_back", "push" }, { "add", "push" }, { "pop_back", "pop" },
    { "has", "contains" }, { "includes", "contains" }, { "has_key", "contains" },
    { "erase", "remove" }, { "delete", "remove" }, { "discard", "remove" },
    { "erase", "remove_at" }, { "delete", "remove_at" }, { "remove", "remove_at" },
    { "indexOf", "index_of" }, { "index", "index_of" }, { "find", "index_of" }, { "indexOf", "find" }, { "index", "find" },
    { "front", "first" }, { "head", "first" }, { "back", "last" },
    { "toUpperCase", "upper" }, { "toupper", "upper" }, { "to_upper", "upper" }, { "uppercase", "upper" },
    { "toLowerCase", "lower" }, { "tolower", "lower" }, { "to_lower", "lower" }, { "lowercase", "lower" },
    { "strip", "trim" }, { "startsWith", "starts_with" }, { "startswith", "starts_with" },
    { "eprintln", "eprint" }, { "readAll", "read_all" }, { "read_to_string", "read_all" }, { "readlines", "lines" },
    { "splitlines", "lines" }, { "rjust", "pad_left" }, { "padStart", "pad_left" }, { "ljust", "pad_right" }, { "padEnd", "pad_right" },
    { "isEmpty", "is_empty" }, { "empty", "is_empty" }, { "charAt", "char_at" }, { "times", "repeat" },
    { "endsWith", "ends_with" }, { "endswith", "ends_with" }, { "fold", "reduce" }, { "forEach", "map" },
    { "String", "string" }, { "str", "string" }, { "Int", "int" }, { "Integer", "int" }, { "integer", "int" }, { "long", "int" },
    { "Float", "float" }, { "Double", "float" }, { "double", "float" }, { "Bool", "bool" }, { "Boolean", "bool" }, { "boolean", "bool" },
    { "Char", "char" }, { "Byte", "byte" }, { "Void", "void" }, { "short", "i16" }, { "unsigned", "u64" }, { "size_t", "int" },
    { "int8_t", "i8" }, { "int16_t", "i16" }, { "int32_t", "i32" }, { "int64_t", "int" },
    { "uint8_t", "u8" }, { "uint16_t", "u16" }, { "uint32_t", "u32" }, { "uint64_t", "u64" },
    { "null", "none" }, { "nil", "none" }, { "None", "none" }, { "Null", "none" }, { "Nil", "none" }, { "nullptr", "none" }, { "NULL", "none" },
    { "True", "true" }, { "False", "false" }, { "TRUE", "true" }, { "FALSE", "false" }, { "self", "this" },
};

void near_start(const char *name) { near_name = name; near_best = NULL; near_best_d = 1000; near_other = false; }

// A reserved word: suggested only when the name is another language's word for it
// (`null` for `none`), never for being spelled alike.
void near_word(const char *cand) {
    if (!near_name || near_other) return;   // the first name found this way stays
    for (size_t i = 0; i < sizeof other_names / sizeof other_names[0]; i++)
        if (strcmp(other_names[i][0], near_name) == 0 && strcmp(other_names[i][1], cand) == 0) {
            near_best = cand; near_best_d = -1; near_other = true;
            return;
        }
}

// How many single changes turn `a` into `b`: a letter added, dropped or replaced, or two
// neighbours swapped. 99 when they are too far apart for one to be a slip of the hand.
static int near_distance(const char *a, const char *b) {
    int n = (int)strlen(a), m = (int)strlen(b);
    if (n > 40 || m > 40) return 99;
    if (strcasecmp(a, b) == 0) return 0;
    int back[42], prev[42], cur[42];
    for (int j = 0; j <= m; j++) { prev[j] = j; back[j] = 0; }
    for (int i = 1; i <= n; i++) {
        cur[0] = i;
        for (int j = 1; j <= m; j++) {
            int v = prev[j - 1] + (a[i - 1] != b[j - 1]);
            if (prev[j] + 1 < v) v = prev[j] + 1;
            if (cur[j - 1] + 1 < v) v = cur[j - 1] + 1;
            if (i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] && back[j - 2] + 1 < v) v = back[j - 2] + 1;
            cur[j] = v;
        }
        for (int j = 0; j <= m; j++) { back[j] = prev[j]; prev[j] = cur[j]; }
    }
    return prev[m] > (n > m ? n : m) / 3 ? 99 : prev[m];
}

void near_try(const char *cand) {
    if (!near_name || !cand || !((cand[0] >= 'a' && cand[0] <= 'z') || (cand[0] >= 'A' && cand[0] <= 'Z')) || strcmp(cand, near_name) == 0) return;
    near_word(cand);
    if (near_best == cand) return;
    int d = near_distance(near_name, cand);
    // more than one slip is believed only when the first letter is right (`iter` is not `filter`)
    if (d > 1 && ((near_name[0] ^ cand[0]) & ~0x20)) d = 99;
    // one slip away from another language's long word for it: `lenght` is `length`, which is `len`
    for (size_t i = 0; i < sizeof other_names / sizeof other_names[0]; i++)
        if (d > 1 && strlen(other_names[i][0]) >= 6 && strcmp(other_names[i][1], cand) == 0 && near_distance(near_name, other_names[i][0]) <= 1) d = 1;
    if (d < 99 && d < near_best_d) { near_best = cand; near_best_d = d; }
}

// An extra line for the message, or nothing when no name was close.
const char *near_help(void) {
    const char *name = near_name, *best = near_best;
    near_name = NULL;
    near_best = NULL;
    if (!best) return "";
    if (near_other) return xfmt("\nhelp: `%s` is called `%s` in CSafe", name, best);
    return xfmt("\nhelp: did you mean `%s`?", best);
}
