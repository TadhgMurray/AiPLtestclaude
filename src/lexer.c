#include "lexer.h"

static const char *kw_names[] = {
    "as", "assert", "bool", "break", "byte", "case", "char", "check", "class", "continue",
    "datatype", "decreases", "else", "ensures", "exists", "false", "fixed", "float", "for",
    "forall", "if", "import", "in", "int", "interface", "invariant", "is", "lock", "map", "none",
    "override", "parallel", "private", "ptr", "reduce", "ref", "requires", "return", "set",
    "spawn", "stream", "strict", "string", "struct", "super", "tail", "this", "true", "try", "using", "var",
    "void", "weak", "where", "while", "yield",
    "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64",
};
#define NKW ((int)(sizeof kw_names / sizeof kw_names[0]))

static const char *punct_names[] = {
    "(", ")", "{", "}", "[", "]", ",", ";", ".", "..", ":", "?", "??", "=>",
    "+", "-", "*", "/", "%", "+%", "-%", "*%",
    "&", "|", "^", "~", "<<", ">>", "&&", "||", "!",
    "==", "!=", "<", "<=", ">", ">=",
    "=", "+=", "-=", "*=", "/=", "%=", "+%=", "-%=", "*%=", "&=", "|=", "^=", "<<=", ">>=",
    "++", "--",
};

const char *tok_name(Tok t) {
    switch (t) {
    case T_EOF: return "end of file";
    case T_IDENT: return "a name";
    case T_TYPENAME: return "a capitalized name";
    case T_INT: return "a whole number";
    case T_FLOAT: return "a decimal number";
    case T_CHAR: return "a character";
    case T_STRING: return "text";
    default: break;
    }
    if (t >= K_AS && t <= K_F64) return kw_names[t - K_AS];
    if (t >= T_LPAREN && t < T_COUNT) return punct_names[t - T_LPAREN];
    return "?";
}

typedef struct {
    int file;
    const char *p, *end;
    int line, col;
    VEC(Token) toks;
    SB doc;               // `///` lines read since the last token
    int doc_line;         // the line of the last of them
} Lexer;

static Loc here(Lexer *lx) { return (Loc){ lx->file, lx->line, lx->col }; }

static void adv(Lexer *lx, int n) {
    for (int i = 0; i < n && lx->p < lx->end; i++) {
        if (*lx->p == '\n') { lx->line++; lx->col = 1; }
        else if (((unsigned char)*lx->p & 0xC0) != 0x80) lx->col++;   // count characters, not bytes
        lx->p++;
    }
}

int lex_errors = 0;

static void lex_error(Loc loc, const char *msg) {
    error_at(loc, "%s", msg);
    lex_errors++;
}

static bool is_ident_start(int c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'; }
static bool is_ident_char(int c) { return is_ident_start(c) || (c >= '0' && c <= '9'); }
static bool is_digit(int c) { return c >= '0' && c <= '9'; }

int64_t decode_char(const char *s, const char *end, int *advance, bool *is_byte) {
    if (is_byte) *is_byte = false;
    if (*s == '\\') {
        if (s + 1 >= end) return -1;
        *advance = 2;
        switch (s[1]) {
        case 'n': return '\n';
        case 't': return '\t';
        case 'r': return '\r';
        case '0': return 0;
        case '\\': return '\\';
        case '"': return '"';
        case '\'': return '\'';
        case '{': return '{';
        case '}': return '}';
        case 'x': {
            if (s + 4 > end) return -1;
            int v = 0;
            for (int i = 2; i < 4; i++) {
                int c = s[i], d;
                if (c >= '0' && c <= '9') d = c - '0';
                else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
                else if (c >= 'A' && c <= 'F') d = c - 'A' + 10;
                else return -1;
                v = v * 16 + d;
            }
            *advance = 4;
            if (is_byte) *is_byte = true;
            return v;
        }
        case 'u': {
            if (s + 2 >= end || s[2] != '{') return -1;
            int64_t v = 0;
            int i = 3, nd = 0;
            for (; s + i < end && s[i] != '}'; i++, nd++) {
                int c = s[i], d;
                if (c >= '0' && c <= '9') d = c - '0';
                else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
                else if (c >= 'A' && c <= 'F') d = c - 'A' + 10;
                else return -1;
                v = v * 16 + d;
                if (v > 0x10FFFF) return -1;
            }
            if (s + i >= end || nd == 0) return -1;
            *advance = i + 1;
            return v;
        }
        default: return -1;
        }
    }
    unsigned char c = (unsigned char)*s;
    if (c < 0x80) { *advance = 1; return c; }
    int n = (c >= 0xF0) ? 4 : (c >= 0xE0) ? 3 : (c >= 0xC0) ? 2 : 0;
    if (n == 0 || s + n > end) return -1;
    int64_t v = c & (0xFF >> (n + 1));
    for (int i = 1; i < n; i++) {
        if (((unsigned char)s[i] & 0xC0) != 0x80) return -1;
        v = (v << 6) | ((unsigned char)s[i] & 0x3F);
    }
    *advance = n;
    return v;
}

// Skip over a text literal starting at the opening quote; returns pointer just
// past the closing quote. Handles {expressions} that themselves contain text.
// NULL if the text is not closed; then `*brace` is the outermost `{` of it that has
// no `}` on its line, or stays NULL when the text itself is what is not closed.
static const char *skip_string(Lexer *lx, const char *s, const char **brace);

static const char *skip_interp(Lexer *lx, const char *s) {
    // s points just after '{'
    int depth = 1;
    while (s < lx->end) {
        char c = *s;
        if (c == '\n') return NULL;
        if (c == '"') { const char *b = NULL; s = skip_string(lx, s, &b); if (!s) return NULL; continue; }
        if (c == '\'') {
            s++;
            while (s < lx->end && *s != '\'' && *s != '\n') { if (*s == '\\') s++; s++; }
            if (s < lx->end) s++;
            continue;
        }
        if (c == '{') depth++;
        if (c == '}') { depth--; if (depth == 0) return s + 1; }
        s++;
    }
    return NULL;
}

static const char *skip_string(Lexer *lx, const char *s, const char **brace) {
    s++;   // opening quote
    while (s < lx->end) {
        char c = *s;
        if (c == '\n') break;
        if (c == '\\') { s += 2; continue; }
        if (c == '{') {
            const char *r = skip_interp(lx, s + 1);
            if (!r) { *brace = s; return NULL; }
            s = r;
            continue;
        }
        if (c == '"') return s + 1;
        s++;
    }
    return NULL;
}

// The place of `q`, a byte of the token that starts where the lexer is.
static Loc loc_of(Lexer *lx, const char *q) {
    Loc l = { lx->file, lx->line, lx->col };
    for (const char *r = lx->p; r < q; r++) {
        if (*r == '\n') { l.line++; l.col = 1; }
        else if (((unsigned char)*r & 0xC0) != 0x80) l.col++;
    }
    return l;
}

static void brace_error(Lexer *lx, const char *brace) {
    lex_error(loc_of(lx, brace), "`{` in text starts a value to put in it, and this one has no `}` on its line"
              "\nhelp: for a brace itself write `\\{` (and `\\}`), or use raw text, in which `{` and `\\` mean themselves: `r\"{...}\"`");
}

// A text literal at lx->p: `"..."`, `"""` on several lines `"""`, `r"..."` or `r"""` ... `"""`.
// Returns its end (just past the closing quotes) and sets *flags (TEXT_RAW, TEXT_LINES),
// *body and *body_len to the text between the quotes. NULL if it is not closed: that has been reported.
static const char *lex_text(Lexer *lx, int *flags, const char **body, int *body_len) {
    const char *s = lx->p;
    Loc loc = here(lx);
    bool raw = *s == 'r';
    if (raw) s++;
    bool lines = s + 2 < lx->end && s[1] == '"' && s[2] == '"';
    *flags = (raw ? TEXT_RAW : 0) | (lines ? TEXT_LINES : 0);
    if (!lines) {
        if (raw) {
            const char *q = s + 1;
            while (q < lx->end && *q != '"' && *q != '\n') q++;
            if (q >= lx->end || *q != '"') {
                lex_error(loc, "this text is not closed before the end of the line"
                          "\nhelp: raw text cannot hold a `\"`; raw text on several lines is written between `r\"\"\"` and `\"\"\"`");
                return NULL;
            }
            *body = s + 1;
            *body_len = (int)(q - s - 1);
            return q + 1;
        }
        const char *brace = NULL;
        const char *e = skip_string(lx, s, &brace);
        if (!e) {
            if (brace) brace_error(lx, brace);
            else lex_error(loc, "this text is not closed before the end of the line"
                           "\nhelp: the closing `\"` is missing; text on several lines is written between `\"\"\"` and `\"\"\"`");
            return NULL;
        }
        *body = s + 1;
        *body_len = (int)(e - s - 2);
        return e;
    }
    const char *q = s + 3;
    while (q < lx->end && (*q == ' ' || *q == '\t' || *q == '\r')) q++;
    bool one_line = q < lx->end && *q != '\n';      // `"""say "hi""""`: ends on its line, as it is
    if (one_line) { *flags = (raw ? TEXT_RAW : 0) | TEXT_TRIPLE; q = s + 3; }
    while (q < lx->end) {
        if (one_line && *q == '\n') {
            lex_error(loc, "this text is not closed before the end of the line"
                      "\nhelp: text that starts on the line of its `\"\"\"` ends on that line; text on several lines starts on the line after the `\"\"\"`");
            // reported: when a `"""` comes later, the text was meant to go on to it
            one_line = false;
            continue;
        }
        if (q + 2 < lx->end && q[0] == '"' && q[1] == '"' && q[2] == '"') {
            *body = s + 3;
            *body_len = (int)(q - s - 3);
            return q + 3;
        }
        if (!raw && *q == '\\') { q += 2; continue; }
        if (!raw && *q == '{') {
            const char *r = skip_interp(lx, q + 1);
            if (!r) {                // reported; the text goes on after the line
                brace_error(lx, q);
                if (one_line) return NULL;
                while (q < lx->end && *q != '\n') q++;
                continue;
            }
            q = r;
            continue;
        }
        q++;
    }
    lex_error(loc, "this text is never closed: the `\"\"\"` that ends it is missing");
    return NULL;
}

static void push(Lexer *lx, Tok kind, Loc loc, const char *text, int len) {
    Token t = { kind, loc, text, len, 0, 0, NULL };
    // `///` lines belong to the token on the line after them
    if (lx->doc.len && loc.line == lx->doc_line + 1) t.doc = xstrndup(lx->doc.data, lx->doc.len);
    lx->doc.len = 0;
    vec_push(lx->toks, t);
}

// After a mistake in a number, the rest of the word goes with it.
static void skip_word(Lexer *lx, const char *s, const char *q) {
    while (q < lx->end && is_ident_char(*q)) q++;
    adv(lx, (int)(q - s));
}

static void lex_number(Lexer *lx) {
    Loc loc = here(lx);
    const char *s = lx->p;
    uint64_t v = 0;
    bool overflow = false;
    if (s[0] == '0' && s + 1 < lx->end && (s[1] == 'x' || s[1] == 'X' || s[1] == 'b' || s[1] == 'B')) {
        int base = (s[1] == 'x' || s[1] == 'X') ? 16 : 2;
        const char *q = s + 2;
        int nd = 0;
        for (; q < lx->end; q++) {
            int c = *q, d;
            if (c == '_') continue;
            if (c >= '0' && c <= '9') d = c - '0';
            else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
            else if (c >= 'A' && c <= 'F') d = c - 'A' + 10;
            else break;
            if (d >= base) {
                if (is_ident_char(c)) { lex_error(loc, "this digit does not belong in the number"); skip_word(lx, s, q); return; }
                break;
            }
            if (v > (UINT64_MAX - (uint64_t)d) / (uint64_t)base) overflow = true;
            v = v * (uint64_t)base + (uint64_t)d;
            nd++;
        }
        if (nd == 0) { lex_error(loc, "a number needs digits after its prefix"); skip_word(lx, s, q); return; }
        if (overflow) lex_error(loc, "this number is too large");
        push(lx, T_INT, loc, s, (int)(q - s));
        lx->toks.data[lx->toks.len - 1].ival = v;
        adv(lx, (int)(q - s));
        return;
    }
    const char *q = s;
    while (q < lx->end && (is_digit(*q) || *q == '_')) q++;
    bool is_float = false;
    if (q + 1 < lx->end && *q == '.' && is_digit(q[1])) {
        is_float = true;
        q++;
        while (q < lx->end && (is_digit(*q) || *q == '_')) q++;
    }
    if (q < lx->end && (*q == 'e' || *q == 'E')) {
        const char *r = q + 1;
        if (r < lx->end && (*r == '+' || *r == '-')) r++;
        if (r < lx->end && is_digit(*r)) {
            is_float = true;
            while (r < lx->end && is_digit(*r)) r++;
            q = r;
        }
    }
    if (q < lx->end && is_ident_start(*q)) { lex_error(loc, "a name cannot start with a digit"); skip_word(lx, s, q); return; }
    char buf[512];
    int n = 0;
    for (const char *r = s; r < q && n < 510; r++) if (*r != '_') buf[n++] = *r;
    buf[n] = 0;
    if (is_float) {
        push(lx, T_FLOAT, loc, s, (int)(q - s));
        lx->toks.data[lx->toks.len - 1].fval = strtod(buf, NULL);
    } else {
        for (int i = 0; i < n; i++) {
            uint64_t d = (uint64_t)(buf[i] - '0');
            if (v > (UINT64_MAX - d) / 10) overflow = true;
            v = v * 10 + d;
        }
        if (overflow) lex_error(loc, "this number is too large");
        push(lx, T_INT, loc, s, (int)(q - s));
        lx->toks.data[lx->toks.len - 1].ival = v;
    }
    adv(lx, (int)(q - s));
}

TokenList lex(int file, const char *text, size_t len, int line, int col) {
    Lexer L = { file, text, text + len, line, col, {0}, {0}, 0 };
    Lexer *lx = &L;
    for (;;) {
        // skip blanks and comments
        for (;;) {
            if (lx->p >= lx->end) break;
            char c = *lx->p;
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') { adv(lx, 1); continue; }
            if (c == '/' && lx->p + 1 < lx->end && lx->p[1] == '/') {
                const char *start = lx->p;
                int line = lx->line;
                while (lx->p < lx->end && *lx->p != '\n') adv(lx, 1);
                // a doc comment: `///`, but not `////`
                if (lx->p - start >= 3 && start[2] == '/' && (lx->p - start == 3 || start[3] != '/')) {
                    if (lx->doc.len && line != lx->doc_line + 1) lx->doc.len = 0;
                    const char *t = start + 3, *e = lx->p;
                    if (t < e && *t == ' ') t++;
                    while (e > t && (e[-1] == ' ' || e[-1] == '\t' || e[-1] == '\r')) e--;
                    sb_putn(&lx->doc, t, (size_t)(e - t));
                    sb_putc(&lx->doc, '\n');
                    lx->doc_line = line;
                } else lx->doc.len = 0;
                continue;
            }
            if (c == '/' && lx->p + 1 < lx->end && lx->p[1] == '*') {
                Loc start = here(lx);
                int depth = 1;
                adv(lx, 2);
                while (depth > 0) {
                    if (lx->p + 1 >= lx->end) { lex_error(start, "this comment is never closed"); lx->p = lx->end; break; }
                    if (lx->p[0] == '/' && lx->p[1] == '*') { depth++; adv(lx, 2); }
                    else if (lx->p[0] == '*' && lx->p[1] == '/') { depth--; adv(lx, 2); }
                    else adv(lx, 1);
                }
                continue;
            }
            break;
        }
        Loc loc = here(lx);
        if (lx->p >= lx->end) { push(lx, T_EOF, loc, "", 0); break; }
        const char *s = lx->p;
        int c = (unsigned char)*s;
        if (c == '"' || (c == 'r' && s + 1 < lx->end && s[1] == '"')) {
            int flags = 0, blen = 0;
            const char *body = NULL;
            const char *e = lex_text(lx, &flags, &body, &blen);
            if (!e) {                // not closed: the rest of the line goes with it, or the rest of the file
                if (flags & TEXT_LINES) { while (lx->p < lx->end) adv(lx, 1); continue; }
                while (lx->p < lx->end && *lx->p != '\n') adv(lx, 1);
                continue;
            }
            push(lx, T_STRING, loc, body, blen);
            lx->toks.data[lx->toks.len - 1].ival = (uint64_t)flags;
            adv(lx, (int)(e - s));
            continue;
        }
        if (is_ident_start(c)) {
            const char *q = s;
            while (q < lx->end && is_ident_char(*q)) q++;
            int n = (int)(q - s);
            const char *name = intern_n(s, (size_t)n);
            Tok kind = (c >= 'A' && c <= 'Z') ? T_TYPENAME : T_IDENT;
            if (kind == T_IDENT) {
                for (int i = 0; i < NKW; i++)
                    if (strcmp(kw_names[i], name) == 0) { kind = (Tok)(K_AS + i); break; }
            }
            push(lx, kind, loc, name, n);
            adv(lx, n);
            continue;
        }
        if (is_digit(c)) { lex_number(lx); continue; }
        if (c == '\'') {
            int a = 0;
            bool is_byte = false;
            int64_t v = 0;
            const char *bad = NULL;
            if (s + 1 >= lx->end || s[1] == '\'' || s[1] == '\n') bad = "an empty character";
            else if ((v = decode_char(s + 1, lx->end, &a, &is_byte)) < 0) bad = "this character or escape is not valid";
            else if (s + 1 + a >= lx->end || s[1 + a] != '\'') bad = "a character holds exactly one character, between single quotes";
            if (bad) {               // the quotes after it on this line cannot be paired: the rest of the line goes with it
                lex_error(loc, bad);
                while (lx->p < lx->end && *lx->p != '\n') adv(lx, 1);
                continue;
            }
            push(lx, T_CHAR, loc, s, a + 2);
            lx->toks.data[lx->toks.len - 1].ival = (uint64_t)v;
            adv(lx, a + 2);
            continue;
        }
        // punctuation: longest match first
        Tok best = T_EOF;
        int bestlen = 0;
        for (int t = T_LPAREN; t < T_COUNT; t++) {
            const char *pn = punct_names[t - T_LPAREN];
            int n = (int)strlen(pn);
            if (n > bestlen && s + n <= lx->end && memcmp(s, pn, (size_t)n) == 0) { best = (Tok)t; bestlen = n; }
        }
        if (bestlen == 0) {
            char msg[80];
            if (c >= 32 && c < 127) snprintf(msg, sizeof msg, "the character '%c' is not part of the language", c);
            else snprintf(msg, sizeof msg, "this character is not part of the language outside text and comments");
            lex_error(loc, msg);
            // one message for a run of the same character, or of characters outside ASCII
            int n = 1;
            if (c >= 0x80) while (s + n < lx->end && (unsigned char)s[n] >= 0x80) n++;
            else while (s + n < lx->end && s[n] == (char)c) n++;
            adv(lx, n);
            continue;
        }
        push(lx, best, loc, s, bestlen);
        adv(lx, bestlen);
    }
    return (TokenList){ L.toks.data, L.toks.len };
}
