#include "util.h"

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
typedef struct { const char *path; const char *text; } SrcFile;
static VEC(SrcFile) srcs;

int src_add(const char *path, const char *text) {
    SrcFile f = { intern(path), text };
    vec_push(srcs, f);
    return srcs.len - 1;
}
const char *src_path(int file) { return file >= 0 && file < srcs.len ? srcs.data[file].path : "?"; }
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
static void show_source(Loc loc) {
    if (loc.line <= 0) return;
    const char *t = src_text(loc.file);
    int line = 1;
    while (*t && line < loc.line) { if (*t == '\n') line++; t++; }
    if (line != loc.line) return;
    const char *e = t;
    while (*e && *e != '\n') e++;
    fprintf(stderr, "    %.*s\n    ", (int)(e - t), t);
    for (int i = 1; i < loc.col && t + i - 1 < e; i++) fputc(t[i - 1] == '\t' ? '\t' : ' ', stderr);
    fprintf(stderr, "^\n");
}

static void vreport(Loc loc, const char *kind, const char *fmt, va_list ap) {
    if (loc.line > 0) fprintf(stderr, "%s:%d:%d: %s: ", src_path(loc.file), loc.line, loc.col, kind);
    else fprintf(stderr, "csafe: %s: ", kind);
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    show_source(loc);
}

void error_at(Loc loc, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vreport(loc, "error", fmt, ap);
    va_end(ap);
    if (++error_count >= 20) { fprintf(stderr, "csafe: too many errors, giving up\n"); exit(1); }
}

void warn_at(Loc loc, const char *fmt, ...) {
    warning_count++;
    if (quiet_warnings) return;
    va_list ap;
    va_start(ap, fmt);
    vreport(loc, "warning", fmt, ap);
    va_end(ap);
}

void note(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "  ");
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
}

void fatal(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "csafe: ");
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
    exit(2);
}
