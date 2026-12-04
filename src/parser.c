// Recursive-descent parser for CSafe. See SPEC.md section 18 for the grammar.
#include "ast.h"
#include <setjmp.h>

typedef struct {
    Token *toks;
    int ntoks;
    int pos;
    int spec;                 // > 0 while trying something that may not parse
    jmp_buf *spec_jmp;
    bool no_struct_lit;       // inside `requires x {` and similar, `Name {` is not a literal
    Module *mod;
    // Going on after a syntax error (see `guarded`).
    jmp_buf *rec;             // the statement, arm, member or declaration being read: where an error goes on from
    jmp_buf *member_rec;      // the member of a type being read, if any
    jmp_buf *top_rec;         // the declaration of the file being read
    int quiet;                // 1 or 2: a member or a declaration could not be read, so an error in the
                              // ones after it is not reported, until a function or a type is read whole
    int resume;               // for a jump that says where to go on: the token
    int item_start;           // the first token of the member or declaration being read
    bool eof_err;             // an error at the end of the file was reported already
    FuncDecl *cur_fn;         // the function whose body is being read
    int masked;               // 1 + the position of a `|` that ends an arm's value, hidden as the end of the file
    int mask_spec;            // `spec` when it was hidden
    int sig_start;            // the first token of the type that starts the member or declaration being read
} Parser;

// Gives the hidden `|` back when an error leaves the arm whose value it ends.
static void unmask(Parser *p) {
    if (p->masked && p->spec <= p->mask_spec) { p->toks[p->masked - 1].kind = T_PIPE; p->masked = 0; }
}

typedef void ItemFn(Parser *p, void *arg);

static Expr *parse_expr(Parser *p);
static Stmt *parse_stmt(Parser *p);
static Stmt *parse_block(Parser *p);
static TypeExpr *parse_type(Parser *p);
static bool at_array_size(Parser *p);
static Pat *parse_pattern(Parser *p);
static Expr *parse_unary(Parser *p);
typedef VEC(Arm) ArmVec;
static void value_arm_item(Parser *p, void *arg);

static Token *cur(Parser *p) { return &p->toks[p->pos < p->ntoks ? p->pos : p->ntoks - 1]; }
static Token *peekn(Parser *p, int n) { int i = p->pos + n; return &p->toks[i < p->ntoks ? i : p->ntoks - 1]; }
static bool at(Parser *p, Tok k) { return cur(p)->kind == k; }
static Loc loc_here(Parser *p) { return cur(p)->loc; }

// A mistake that is a habit from another language gets an extra line saying what to
// write here. Looks at the token the parser stopped at and the ones just before it.
// `lost`: the message is that something else was expected here, or that a word is not a
// type; only then can the word have been meant as a reserved word.
static const char *habit_help(Parser *p, bool lost) {
    static const char *const words[][2] = {
        { "new", "there is no `new`: a value is created with `Name{field: value}` or `Name(arguments)`" },
        { "let", "a variable starts with its type, as in `int x = 5;`, or with `var` to take the type from the value" },
        { "auto", "write `var` to take the type from the value, as in `var x = 5;`" },
        { "const", "a variable that never changes is declared `fixed`, as in `fixed int x = 5;`" },
        { "final", "a variable that never changes is declared `fixed`, as in `fixed int x = 5;`" },
        { "def", "a function starts with its name, as in `twice(x) { return x * 2; }`, or with the type it returns" },
        { "fn", "a function starts with its name, as in `twice(x) { return x * 2; }`, or with the type it returns" },
        { "func", "a function starts with its name, as in `twice(x) { return x * 2; }`, or with the type it returns" },
        { "function", "a function starts with its name, as in `twice(x) { return x * 2; }`, or with the type it returns" },
        { "and", "`and` is written `&&`" }, { "or", "`or` is written `||`" }, { "not", "`not` is written `!`" },
        { "elif", "write `else if`" }, { "elsif", "write `else if`" }, { "elseif", "write `else if`" },
        { "enum", "write `datatype`, as in `datatype Shape { Circle(float r), Rect(float w, float h) }`" },
        { "switch", "choosing between cases is written `case (value) { | pattern => ... }`" },
        { "match", "choosing between cases is written `case (value) { | pattern => ... }`" },
        { "foreach", "going through a list is written `for x in xs { ... }`" },
        { "yield", "a generator hands back a value with `give`, as in `give x;` and `give from xs;`" },
        { "stream", "a generator returns a `seq[T]`, as in `seq[int] count(int n)`" },
    };
    static const char *const types[] = {
        "int", "float", "bool", "string", "char", "byte", "void", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", NULL };
    Token *t = cur(p);
    Token *prev = p->pos > 0 ? &p->toks[p->pos - 1] : NULL;
    const char *word = NULL;
    int at_word = (int)(t - p->toks);     // where `word` is among the tokens
    if (t->kind == T_IDENT)
        for (size_t i = 0; i < sizeof words / sizeof words[0]; i++)
            if (strcmp(words[i][0], t->text) == 0) word = t->text;
    if (word) {}
    else if (prev && prev->kind == T_IDENT) { word = prev->text; at_word = p->pos - 1; }
    else if (prev && prev->kind == T_RPAREN) {
        // `name ( ... )` just before: the word may be something like `elif` or `switch`
        int depth = 0, i = p->pos - 1;
        for (; i >= 0; i--) {
            if (p->toks[i].kind == T_RPAREN) depth++;
            else if (p->toks[i].kind == T_LPAREN && --depth == 0) break;
        }
        if (i > 0 && p->toks[i - 1].kind == T_IDENT) { word = p->toks[i - 1].text; at_word = i - 1; }
    }
    if (word)
        for (size_t i = 0; i < sizeof words / sizeof words[0]; i++)
            if (strcmp(words[i][0], word) == 0) return xfmt("\nhelp: %s", words[i][1]);
    if (!word && t->kind == T_IDENT) word = t->text;
    if (word && lost) {
        // a reserved word with a slip in it, where a statement or declaration starts: `retunr 7;`, `clas C {`
        Token *before = at_word > 0 ? &p->toks[at_word - 1] : NULL;
        if (!before || before->kind == T_SEMI || before->kind == T_LBRACE || before->kind == T_RBRACE || before->loc.line < p->toks[at_word].loc.line) {
            near_start(word);                                   // a type first: `itn x` is `int x`, not `in x`
            for (int i = 0; types[i]; i++) near_try(types[i]);
            const char *h = near_help();
            if (h[0]) return h;
            near_start(word);
            for (int k = K_AS; k <= K_F64; k++) near_try(tok_name((Tok)k));
            h = near_help();
            if (h[0]) return h;
        }
    }
    if (t->kind == T_INC || t->kind == T_DEC)
        return xfmt("\nhelp: `%s` is a statement of its own and gives no value; write it on a line of its own", tok_name(t->kind));
    if (t->kind == T_RPAREN) {
        // `for (x in xs)`
        int depth = 1, i = p->pos - 1;
        for (; i >= 0; i--) {
            if (p->toks[i].kind == T_RPAREN) depth++;
            else if (p->toks[i].kind == T_LPAREN && --depth == 0) break;
        }
        if (i > 0 && p->toks[i - 1].kind == K_FOR && i + 2 < p->pos && p->toks[i + 2].kind == K_IN)
            return "\nhelp: going through a list is written without parentheses: `for x in xs { ... }`";
    }
    if (t->kind == T_IDENT && ((prev && prev->kind == T_IDENT) || peekn(p, 1)->kind == T_IDENT)) {
        // two names in a row: the first was probably meant as a type
        if (!(prev && prev->kind == T_IDENT)) prev = t;
        near_start(prev->text);
        for (int i = 0; types[i]; i++) near_try(types[i]);
        const char *h = near_help();
        if (h[0]) return h;
        return xfmt("\nhelp: if `%s` is meant as a type: a type is built in, like `int`, or its name starts with a capital letter", prev->text);
    }
    return "";
}

static Loc said = { -1, 0, 0 };       // the last syntax error that was reported

// Reports a syntax error, unless it follows from one that was reported already: a second
// error on the same line or at the end of the file, or an error in the member or
// declaration after one that could not be read.
static void vsay(Parser *p, Loc loc, const char *fmt, va_list ap) {
    bool at_end = cur(p)->kind == T_EOF;
    bool follows = (at_end && p->eof_err) || (loc.file == said.file && loc.line == said.line) ||
                   (p->quiet == 2 && p->rec == p->top_rec) || (p->quiet == 1 && p->rec == p->member_rec);
    if (at_end) p->eof_err = true;
    if (follows) return;
    said = loc;
    char buf[512];
    vsnprintf(buf, sizeof buf, fmt, ap);
    bool lost = strncmp(buf, "expected ", 9) == 0 || strstr(buf, " is not a type") != NULL;
    error_at(loc, "%s%s", buf, strchr(buf, '\n') ? "" : habit_help(p, lost));
}

// Gives up on what is being read. While trying something out, that is all; otherwise the
// parser goes on with the next statement, member or declaration (see `guarded`).
static _Noreturn void pfail(Parser *p) {
    unmask(p);
    if (p->spec > 0) longjmp(*p->spec_jmp, 1);
    if (p->rec) longjmp(*p->rec, 1);
    exit(1);
}

static _Noreturn void perr(Parser *p, Loc loc, const char *fmt, ...) {
    unmask(p);
    if (p->spec > 0) longjmp(*p->spec_jmp, 1);
    va_list ap;
    va_start(ap, fmt);
    vsay(p, loc, fmt, ap);
    va_end(ap);
    pfail(p);
}

// A syntax error the parser can read past as if it were not there.
static void psoft(Parser *p, Loc loc, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsay(p, loc, fmt, ap);
    va_end(ap);
}

// How a token is named after "but found": a word or a sign as it is written, a number or
// a character as it is written, and otherwise what it is.
static const char *found_text(Token *t) {
    switch (t->kind) {
    case T_EOF: return "the end of the file";
    case T_STRING: return "a text";
    case T_INT: case T_FLOAT: case T_CHAR: return xfmt("`%.*s`", t->len, t->text);
    case T_IDENT: case T_TYPENAME: return xfmt("`%s`", t->text);
    default: return xfmt("`%s`", tok_name(t->kind));
    }
}

// A reserved word where a name was expected (3.4): what to add after "but found `word`".
#define RESERVED_NAME ", which is a reserved word\nhelp: a reserved word cannot be used as a name; choose another name"
static bool is_reserved(Token *t) { return t->kind >= K_AS && t->kind <= K_F64; }

// Whether a reserved word where an expression should be is used as a name: what follows
// it is what follows a value (`print(ptr);`, `set + 1`), and it does not start a statement.
static bool reserved_as_name(Token *t) {
    if (!is_reserved(t)) return false;
    Tok k = t->kind, n = t[1].kind;
    if (k == K_IF || k == K_ELSE || k == K_WHILE || k == K_FOR || k == K_RETURN || k == K_CASE || k == K_CHECK ||
        k == K_ASSERT || k == K_LOCK || k == K_GIVE || k == K_IN || k == K_AS) return false;
    return n == T_RPAREN || n == T_COMMA || n == T_SEMI || n == T_RBRACKET || n == T_RBRACE || n == T_DOT || n == T_LBRACKET ||
           n == T_LPAREN || n == T_PLUS || n == T_MINUS || n == T_STAR || n == T_SLASH || n == T_PERCENT ||
           n == T_EQ || n == T_NE || n == T_LT || n == T_LE || n == T_GT || n == T_GE || n == T_ASSIGN;
}

static bool accept(Parser *p, Tok k) {
    if (at(p, k)) { p->pos++; return true; }
    return false;
}

static Token *expect(Parser *p, Tok k, const char *where) {
    if (!at(p, k)) {
        Token *t = cur(p);
        if (k == T_SEMI && p->pos > 0) {
            // report a missing semicolon at the end of the previous token
            Token *prev = &p->toks[p->pos - 1];
            Loc l = prev->loc;
            l.col += prev->len > 0 ? prev->len : 1;
            if (prev->kind == T_STRING) {                  // after the closing quotes, which may be on a later line
                int flags = (int)prev->ival;
                int quotes = flags & (TEXT_LINES | TEXT_TRIPLE) ? 3 : 1;
                l = prev->loc;
                l.col += (flags & TEXT_RAW ? 1 : 0) + quotes;
                for (int i = 0; i < prev->len; i++) {
                    if (prev->text[i] == '\n') { l.line++; l.col = 1; }
                    else if (((unsigned char)prev->text[i] & 0xC0) != 0x80) l.col++;
                }
                l.col += quotes;
            }
            if (p->spec == 0 && p->rec && (t->kind == T_EOF || t->loc.line > prev->loc.line ||
                                           (t->kind == T_RBRACE && (t[1].kind == T_EOF || t[1].loc.line > t->loc.line)))) {
                // what comes next starts on a new line, or is a `}` that ends its line: read on as if the `;` were there
                psoft(p, l, "expected `;` %s", where);
                return prev;
            }
            perr(p, l, "expected `;` %s", where);
        }
        const char *found = found_text(t);
        bool kw = t->kind >= K_AS && t->kind <= K_F64;
        if (k < K_AS) perr(p, t->loc, "expected %s %s, but found %s%s", tok_name(k), where, found, !kw ? "" : k == T_IDENT ? RESERVED_NAME : ", which is a reserved word");
        if (k == T_RPAREN && t->kind == T_ASSIGN)
            perr(p, t->loc, "expected `)` %s, but found `=`\nhelp: `=` gives a variable a value and is a statement of its own; to compare two values, write `==`", where);
        perr(p, t->loc, "expected `%s` %s, but found %s", tok_name(k), where, found);
    }
    return &p->toks[p->pos++];
}

// Whether the `{` at token `j` holds a value (`Point{x: 1}`, `Pair[int, string]{...}`, `{"a": 1}`),
// not statements or arms.
static bool value_brace(Parser *p, int j) {
    Tok k = p->toks[j - 1].kind;
    if (k == T_RBRACKET) {          // `Name[types]{`
        int depth = 0, i = j - 1;
        for (; i > 0; i--) {
            if (p->toks[i].kind == T_RBRACKET) depth++;
            else if (p->toks[i].kind == T_LBRACKET && --depth == 0) break;
        }
        return i > 0 && p->toks[i - 1].kind == T_TYPENAME;
    }
    return k == T_TYPENAME || k == T_ASSIGN || k == T_LPAREN || k == T_COMMA || k == T_LBRACKET || k == T_COLON || k == K_RETURN;
}

// After a syntax error in the statement, arm, member or declaration that starts at token
// `start`: moves on to where the next one starts. The error was noticed at `p->pos`.
//   - after a `;` outside every bracket the item opened, or one that ends its line. Inside a
//     `{` the item opened before the error, only a `;` that ends its line counts, and only
//     if that `{` holds a value: then its `}` is what is missing;
//   - after the `}` that closes the last `{` the item opened, if that ends its line and no
//     `else` follows; a `{ ... }` that starts after the error is stepped over whole. A `{`
//     in the middle of a line that ends with `;` and does not close it is taken for a slip;
//   - before a `}` that closes what the item is in (at `level` 2 nothing is around it: after).
//     Such a `}` starts or ends its line, or is on the line of its `{`; any other is taken
//     for a slip in the item and stepped over;
//   - at the end of the file.
static void skip_item(Parser *p, int start, int level) {
    int open = 0;        // `{` of the item before the error that are not closed yet
    int inner = 0;       // `{` after the error that are not closed yet
    int parens = 0;      // `(` and `[` that are not closed yet
    int i = start;
    int around = 0;      // the line of the `{` the item is in
    for (int j = start - 1, depth = 0; j >= 0; j--) {
        if (p->toks[j].kind == T_RBRACE) depth++;
        else if (p->toks[j].kind == T_LBRACE && depth-- == 0) { around = p->toks[j].loc.line; break; }
    }
    bool value = false;  // the last `{` the item opened before the error holds a value
    for (int j = p->pos - 1, depth = 0; j > start && j < p->ntoks; j--) {
        if (p->toks[j].kind == T_RBRACE) depth++;
        else if (p->toks[j].kind == T_LBRACE && depth-- == 0) { value = value_brace(p, j); break; }
    }
    for (;; i++) {
        Token *t = &p->toks[i];
        if (t->kind == T_EOF) break;
        Token *next = t + 1;
        bool past = i >= p->pos;                 // at the error or after it
        bool done = i + 1 >= p->pos;             // the next item cannot start before the error
        bool line_end = next->kind == T_EOF || next->kind == T_RBRACE || next->loc.line > t->loc.line;
        if (t->kind == T_LPAREN || t->kind == T_LBRACKET) parens++;
        else if (t->kind == T_RPAREN || t->kind == T_RBRACKET) parens--;
        else if (t->kind == T_LBRACE) {
            if (!past) open++;
            else {
                int j = i, net = 0;
                for (; p->toks[j].kind != T_EOF && p->toks[j].loc.line == t->loc.line; j++)
                    net += p->toks[j].kind == T_LBRACE ? 1 : p->toks[j].kind == T_RBRACE ? -1 : 0;
                if (net <= 0 || p->toks[j - 1].kind != T_SEMI) inner++;
            }
        }
        else if (t->kind == T_RBRACE) {
            if (inner > 0) inner--;
            else if (open > 0) open--;
            else if (!past) continue;
            else if (level == 2) { i++; break; }
            else if (t->loc.line == around || i == 0 || t[-1].loc.line < t->loc.line || next->kind == T_EOF || next->loc.line > t->loc.line) break;
            else continue;
            if (inner == 0 && open == 0 && done && line_end && next->kind != K_ELSE) { i++; break; }
        } else if (t->kind == T_SEMI && inner == 0 && done && (open == 0 ? line_end || parens <= 0 : value && line_end)) { i++; break; }
    }
    p->pos = i;
}

// Reads one statement, arm, member or declaration with `item`. After a syntax error in it
// the parser goes on with the next one, so that one run reports more than one mistake.
// level: 0 a statement or an arm, 1 a member of a type, 2 a declaration of the file.
static void guarded(Parser *p, int level, ItemFn *item, void *arg) {
    if (p->spec > 0) { item(p, arg); return; }     // while trying something out, an error ends the try
    jmp_buf jb;
    jmp_buf *rec = p->rec, *member_rec = p->member_rec, *top_rec = p->top_rec;
    int start = p->pos, item_start = p->item_start;
    bool nsl = p->no_struct_lit;
    p->rec = &jb;
    if (level == 1) p->member_rec = &jb;
    if (level == 2) p->top_rec = &jb;
    if (level) p->item_start = start;
    switch (setjmp(jb)) {
    case 0:
        item(p, arg);
        break;
    case 2:                  // a declaration was found where it cannot be: go on from it
        p->no_struct_lit = nsl;
        p->cur_fn = NULL;
        p->pos = p->resume;
        break;
    default:
        p->no_struct_lit = nsl;
        if (level) { p->cur_fn = NULL; p->quiet = level; }
        skip_item(p, start, level);
        break;
    }
    p->rec = rec;
    p->member_rec = member_rec;
    p->top_rec = top_rec;
    p->item_start = item_start;
}

static bool is_type_keyword(Tok k) { return k == K_STRUCT || k == K_CLASS || k == K_DATATYPE; }

static bool is_ident(Parser *p, const char *word) {
    return at(p, T_IDENT) && strcmp(cur(p)->text, word) == 0;
}

const char *source_between(Loc a, Loc b);       // tools.c

// The tokens from `i` up to `j` (not included) as they are written in the source, on one line.
static const char *tok_text(Parser *p, int i, int j) {
    return i < j && j < p->ntoks ? source_between(p->toks[i].loc, p->toks[j].loc) : "";
}

// `stream[T] name`: the earlier spelling of `seq[T]`, declaring something. (`stream` is a name
// like any other now, so `stream[i] = x;` is not this.)
static bool at_old_stream(Parser *p) {
    if (!is_ident(p, "stream") || peekn(p, 1)->kind != T_LBRACKET) return false;
    int depth = 0;
    for (int i = p->pos + 1; i + 1 < p->ntoks; i++) {
        Tok k = p->toks[i].kind;
        if (k == T_LBRACKET) depth++;
        else if (k == T_RBRACKET && --depth == 0) return p->toks[i + 1].kind == T_IDENT || p->toks[i + 1].kind == T_QUESTION;
        else if (k == T_SEMI || k == T_LBRACE || k == T_RBRACE || k == T_ASSIGN || k == T_EOF) return false;
    }
    return false;
}

// ---------------------------------------------------------------- types

static TypeExpr *mk_te(TEKind k, Loc loc) {
    TypeExpr *t = xalloc(sizeof *t);
    t->kind = k;
    t->loc = loc;
    return t;
}

static void parse_type_args(Parser *p, TypeExpr ***out, int *n) {
    VEC(TypeExpr *) v = {0};
    expect(p, T_LBRACKET, "to start the type list");
    do {
        TypeExpr *t = parse_type(p);
        if (t->is_or && !t->in_parens && !t->or_misplaced) t->or_misplaced = 'a';      // `map[string, (int or string)]`
        vec_push(v, t);
    } while (accept(p, T_COMMA));
    expect(p, T_RBRACKET, "to close the type list");
    *out = v.data;
    *n = v.len;
}

static bool is_basic_type_tok(Tok k) {
    return k == K_INT || k == K_FLOAT || k == K_BOOL || k == K_BYTE || k == K_CHAR || k == K_STRING ||
           k == K_VOID || (k >= K_I8 && k <= K_F64);
}

static bool one_capital(const char *s) { return s[0] >= 'A' && s[0] <= 'Z' && !s[1]; }

// ---- the earlier way of writing type lists, between `<` and `>`
//
// It is recognized, so that it gets a message of its own that shows what to write now, and
// stepped over, so that the rest of the line is read as it was meant.

// Whether a list of types between `<` and `>` starts at token `i`: the token after its `>`,
// or -1. With `bounds`, each may be followed by `: Name` (a list of placeholders).
static int old_list_end(Parser *p, int i, bool bounds) {
    if (i >= p->ntoks || p->toks[i].kind != T_LT) return -1;
    int depth = 1, round = 0, square = 0;
    bool any = false;
    for (i++; i < p->ntoks; i++) {
        Tok k = p->toks[i].kind;
        if (k == T_GT || k == T_SHR) {
            depth -= k == T_GT ? 1 : 2;
            if (depth < 0 || round || square) return -1;
            if (depth == 0) return any ? i + 1 : -1;
        }
        else if (k == T_LT) depth++;
        else if (k == T_TYPENAME || is_basic_type_tok(k) || k == K_MAP || k == K_SET || k == K_SEQ || k == K_PTR) any = true;
        else if (k == T_IDENT && i + 2 < p->ntoks && p->toks[i + 1].kind == T_DOT && p->toks[i + 2].kind == T_TYPENAME) i++;
        else if (k == T_LPAREN) round++;
        else if (k == T_RPAREN) { if (--round < 0) return -1; }
        else if (k == T_LBRACKET) square++;
        else if (k == T_RBRACKET) { if (--square < 0) return -1; }
        else if (k == T_COMMA || k == T_QUESTION || k == T_ARROW) {}
        else if (k == T_COLON && bounds && p->toks[i + 1].kind == T_TYPENAME) {}
        else return -1;
    }
    return -1;
}

// The tokens from `from` up to `end` as they are written now, with `[` for `<` and `]` for
// `>`, and spaced as source text is.
static void new_form_into(SB *b, Parser *p, int from, int end) {
    for (int i = from; i < end; i++) {
        Token *t = &p->toks[i];
        Tok k = t->kind, prev = i > from ? p->toks[i - 1].kind : T_EOF;
        bool word = k == T_IDENT || k == T_TYPENAME || k == T_INT || k == T_FLOAT || k == T_CHAR || k == T_STRING || (k >= K_AS && k <= K_F64);
        bool after_word = prev == T_IDENT || prev == T_TYPENAME || prev == T_INT || prev == T_FLOAT || prev == T_CHAR || prev == T_STRING || (prev >= K_AS && prev <= K_F64);
        if (prev == T_COMMA || prev == T_COLON || prev == T_ARROW || prev == T_ASSIGN || k == T_ARROW || k == T_ASSIGN ||
            (word && (after_word || prev == T_RPAREN || prev == T_RBRACKET || prev == T_QUESTION || prev == T_GT || prev == T_SHR)))
            sb_putc(b, ' ');
        switch (k) {
        case T_LT: sb_putc(b, '['); break;
        case T_GT: sb_putc(b, ']'); break;
        case T_SHR: sb_puts(b, "]]"); break;
        case T_IDENT: case T_TYPENAME: sb_puts(b, t->text); break;
        case T_INT: case T_FLOAT: case T_CHAR: sb_putn(b, t->text, (size_t)t->len); break;
        case T_STRING: sb_printf(b, "\"%.*s\"", t->len, t->text); break;
        default: sb_puts(b, tok_name(k)); break;
        }
    }
}

static const char *new_form(Parser *p, int from, int end) {
    SB b = {0};
    new_form_into(&b, p, from, end);
    return sb_str(&b);
}

// At a `<` after the name of a type (the token before): if a list in the earlier form starts
// here, says what to write instead and steps over it. `decl`: the name is being declared,
// and the list holds its placeholders.
static bool old_generics(Parser *p, bool decl) {
    int lt = p->pos, end = old_list_end(p, lt, decl);
    if (end < 0) return false;
    Token *name = &p->toks[lt - 1];
    int comma = -1, commas = 0, depth = 0;
    for (int i = lt + 1; i < end - 1; i++) {
        Tok k = p->toks[i].kind;
        if (k == T_LT || k == T_LPAREN || k == T_LBRACKET) depth++;
        else if (k == T_GT || k == T_RPAREN || k == T_RBRACKET) depth--;
        else if (k == T_SHR) depth -= 2;
        else if (k == T_COMMA && depth == 0) { comma = i; commas++; }
    }
    if (!decl && name->kind == T_TYPENAME && strcmp(name->text, "Result") == 0 && commas == 1) {
        // `Result<int, string>`, as Rust writes it (the last `>` may be half of a `>>`)
        const char *second = new_form(p, comma + 1, end);
        psoft(p, name->loc, "a value or an error is written `T or E`\nhelp: write `%s or %.*s`", new_form(p, lt + 1, comma), (int)strlen(second) - 1, second);
    } else if (decl && !p->mod->is_lib)
        psoft(p, p->toks[lt].loc, "a type of a program has no type placeholders\nhelp: leave out `%s` and write the types of what it holds", tok_text(p, lt, end));
    else if (decl)
        psoft(p, p->toks[lt].loc, "the type placeholders of `%s` are listed between `[` and `]`, not `<` and `>`\nhelp: write `%s`", name->text, new_form(p, lt - 1, end));
    else if (name->kind == T_IDENT && !p->mod->is_lib && end < p->ntoks && p->toks[end].kind == T_LPAREN)
        psoft(p, p->toks[lt].loc, "a call does not write types: they are worked out from the arguments\nhelp: write `%s(...)`", name->text);
    else
        psoft(p, p->toks[lt].loc, "type arguments are written between `[` and `]`, not `<` and `>`\nhelp: write `%s`", new_form(p, lt - 1, end));
    p->pos = end;
    return true;
}

// Whether the tokens from `from` up to `end` name one of `names`.
static bool names_any(Parser *p, int from, int end, const char **names, int n) {
    for (int i = from; i < end; i++)
        for (int k = 0; k < n; k++)
            if (p->toks[i].kind == T_TYPENAME && p->toks[i].text == names[k]) return true;
    return false;
}

// A function of a program declared in the earlier form, `T first<T>(T[] xs)`: says how it is
// written now, with every type that names a placeholder left out, as in `first(xs)`. The
// return type ends at the name (token `lt - 1`); the parameters are between `end` and `rp`.
static void program_signature(Parser *p, Loc loc, int start, int lt, int end, int rp, const void *list) {
    const VEC(const char *) *names = list;
    const char **nm = (const char **)names->data;
    int n = names->len;
    SB sig = {0};
    if (!names_any(p, start, lt - 1, nm, n)) { new_form_into(&sig, p, start, lt - 1); sb_putc(&sig, ' '); }
    sb_printf(&sig, "%s(", p->toks[lt - 1].text);
    int from = end + 1;
    for (int i = from, depth = 0; i <= rp; i++) {
        Tok k = p->toks[i].kind;
        if (k == T_LPAREN || k == T_LBRACKET || k == T_LT) depth++;
        else if ((k == T_RPAREN || k == T_RBRACKET || k == T_GT) && i < rp) depth--;
        else if (k == T_SHR) depth -= 2;
        if (i < rp && !(k == T_COMMA && depth == 0)) continue;
        if (i > from) {
            if (from > end + 1) sb_puts(&sig, ", ");
            int eq = -1;
            for (int j = from; j < i; j++) if (p->toks[j].kind == T_ASSIGN) { eq = j; break; }
            int type_end = eq >= 0 ? eq - 1 : i - 1;        // the parameter's name
            if (names_any(p, from, type_end, nm, n)) new_form_into(&sig, p, type_end, i);
            else new_form_into(&sig, p, from, i);
        }
        from = i + 1;
    }
    sb_putc(&sig, ')');
    psoft(p, loc, "a function of a program has no type placeholders\n"
          "help: write `%s`: leave out the types written with them, and each call works them out", sb_str(&sig));
}

// A function declared in the earlier form, `T largest<T: Ordered>(T[] xs)`, with its list at
// token `lt`: says how the whole signature is written now. The list is left out where
// that changes nothing: every placeholder is one capital letter, and they are first written in
// the signature in the order of the list (the order type arguments at a call are given in).
// The signature starts at `p->sig_start`.
static void old_function_list(Parser *p, int lt) {
    int end = old_list_end(p, lt, true), start = p->sig_start;
    VEC(const char *) names = {0}, seen = {0};
    SB bounds = {0};
    bool implied = true;
    for (int i = lt + 1; i < end - 1; i++) {
        Token *t = &p->toks[i];
        if (t->kind != T_TYPENAME) continue;
        if (p->toks[i - 1].kind == T_COLON) { sb_printf(&bounds, "%s%s: %s", bounds.len ? ", " : "", p->toks[i - 2].text, t->text); continue; }
        vec_push(names, t->text);
        if (!one_capital(t->text)) implied = false;
    }
    int rp = end;                   // the `)` that closes the parameters
    for (int depth = 0; rp < p->ntoks; rp++) {
        Tok k = p->toks[rp].kind;
        if (k == T_LPAREN) depth++;
        else if (k == T_RPAREN && --depth == 0) break;
        else if (k == T_LBRACE || k == T_SEMI || k == T_EOF) { rp = p->ntoks; break; }
    }
    Loc loc = p->toks[lt].loc;
    if (!p->mod->is_lib) {
        if (p->member_rec || rp >= p->ntoks || start < 0 || start >= lt) {
            psoft(p, loc, "a %s of a program has no type placeholders\nhelp: write the types it is used with in place of `%s`",
                  p->member_rec ? "method" : "function", names.len ? names.data[0] : "T");
            return;
        }
        program_signature(p, loc, start, lt, end, rp, &names);
        return;
    }
    if (rp >= p->ntoks || start < 0 || start >= lt) {       // not a whole signature: say it about the list alone
        psoft(p, loc, "the type placeholders of `%s` are listed between `[` and `]`, not `<` and `>`\nhelp: write `%s`", p->toks[lt - 1].text, new_form(p, lt - 1, end));
        return;
    }
    for (int i = start; implied && i < rp; i++) {
        if (i == lt) i = end;
        Token *t = &p->toks[i];
        if (t->kind != T_TYPENAME) continue;
        bool listed = false, known = false;
        for (int k = 0; k < names.len; k++) if (names.data[k] == t->text) listed = true;
        for (int k = 0; k < seen.len; k++) if (seen.data[k] == t->text) known = true;
        if (listed && !known) vec_push(seen, t->text);
    }
    if (seen.len != names.len) implied = false;
    for (int k = 0; implied && k < names.len; k++) if (seen.data[k] != names.data[k]) implied = false;
    SB sig = {0};
    if (implied) {
        new_form_into(&sig, p, start, lt);
        new_form_into(&sig, p, end, rp + 1);
        if (bounds.len) sb_printf(&sig, " where %s", sb_str(&bounds));
        psoft(p, loc, "the type placeholders of a function are not listed between `<` and `>`\n"
              "help: write `%s`: a type named by one capital letter is a placeholder without being listed", sb_str(&sig));
    } else {
        new_form_into(&sig, p, start, rp + 1);
        psoft(p, loc, "the type placeholders of `%s` are listed between `[` and `]`, not `<` and `>`\nhelp: write `%s`", p->toks[lt - 1].text, sb_str(&sig));
    }
}

// Before the type that starts a member or a declaration is read: if it turns out to be a
// function in the earlier form, that is said first, about the whole signature, and not
// about the pieces of it one by one.
static void old_function_ahead(Parser *p) {
    p->sig_start = p->pos;
    for (int i = p->pos; i + 1 < p->ntoks && i < p->pos + 64; i++) {
        Tok k = p->toks[i].kind;
        if (k == T_IDENT && p->toks[i + 1].kind == T_DOT) { i++; continue; }      // `module.Type`
        if (k == T_IDENT) {
            int end = old_list_end(p, i + 1, true);
            if (end > 0 && p->toks[end].kind == T_LPAREN) old_function_list(p, i + 1);
            return;
        }
        if (k == T_LBRACE || k == T_RBRACE || k == T_SEMI || k == T_ASSIGN || k == T_EOF) return;
    }
}

// At the `<` after the name of a function being declared: steps over a list in the earlier form.
static void old_function_skip(Parser *p) {
    int end = old_list_end(p, p->pos, true);
    if (end < 0) return;
    old_function_list(p, p->pos);       // said already, unless the name is on a later line than its type
    p->pos = end;
}

static TypeExpr *parse_type_primary(Parser *p) {
    Token *t = cur(p);
    Loc loc = t->loc;
    if (is_basic_type_tok(t->kind)) {
        p->pos++;
        TypeExpr *te = mk_te(TE_NAME, loc);
        te->tok = t->kind;
        return te;
    }
    bool old_stream = is_ident(p, "stream") && peekn(p, 1)->kind == T_LBRACKET;    // `stream[T]`, now `seq[T]`
    if (t->kind == K_MAP || t->kind == K_SET || t->kind == K_SEQ || t->kind == K_PTR || old_stream) {
        int start = p->pos;
        p->pos++;
        TypeExpr *te = mk_te(TE_NAME, loc);
        te->tok = old_stream ? K_SEQ : t->kind;
        if (at(p, T_LT) && old_generics(p, false)) return te;
        parse_type_args(p, &te->args, &te->nargs);
        if (old_stream) {
            // only where it is a type: while trying whether a type is here, one that declares something
            if (p->spec > 0 && !at(p, T_IDENT) && !at(p, T_QUESTION)) pfail(p);
            psoft(p, loc, "the values of a generator are a `seq[T]`, not a `stream[T]`\nhelp: write `seq%s`", tok_text(p, start + 1, p->pos));
        }
        int want = te->tok == K_MAP ? 2 : 1;
        if (te->nargs != want) perr(p, loc, "`%s` takes %d type%s between `[` and `]`", tok_name((Tok)te->tok), want, want == 1 ? "" : "s");
        return te;
    }
    if (t->kind == T_TYPENAME || (t->kind == T_IDENT && peekn(p, 1)->kind == T_DOT && peekn(p, 2)->kind == T_TYPENAME)) {
        TypeExpr *te = mk_te(TE_NAME, loc);
        if (t->kind == T_IDENT) { te->qual = t->text; p->pos += 2; }
        te->name = cur(p)->text;
        p->pos++;
        // `Tree[T]` has a type argument; `Tree[]` is a list of trees; `Tree[3]` is an array of three
        if (at(p, T_LBRACKET) && peekn(p, 1)->kind != T_RBRACKET && !at_array_size(p)) parse_type_args(p, &te->args, &te->nargs);
        else if (at(p, T_LT)) old_generics(p, false);
        return te;
    }
    if (t->kind == T_LPAREN) {
        p->pos++;
        // "(" ")" "=>" ... is only valid as the parameter list of a function type one level in
        VEC(TypeExpr *) parts = {0};
        TypeExpr *first = NULL;
        bool first_was_list = false;
        if (at(p, T_LPAREN)) {
            // a nested list: either parameters of a function type, or a tuple type
            int save = p->pos;
            p->pos++;
            VEC(TypeExpr *) inner = {0};
            if (!at(p, T_RPAREN)) { do { vec_push(inner, parse_type(p)); } while (accept(p, T_COMMA)); }
            expect(p, T_RPAREN, "to close the type list");
            if (at(p, T_ARROW)) {
                p->pos++;
                TypeExpr *fn = mk_te(TE_FUNC, loc);
                fn->args = inner.data;
                fn->nargs = inner.len;
                fn->ret = parse_type(p);
                expect(p, T_RPAREN, "to close the function type");
                return fn;
            }
            p->pos = save;
            first = parse_type(p);
            first_was_list = true;
        } else {
            first = parse_type(p);
        }
        (void)first_was_list;
        if (at(p, T_ARROW)) {
            p->pos++;
            TypeExpr *fn = mk_te(TE_FUNC, loc);
            fn->args = xalloc(sizeof(TypeExpr *));
            fn->args[0] = first;
            fn->nargs = 1;
            fn->ret = parse_type(p);          // the result reaches to the `)`: `(string => int or string)`
            expect(p, T_RPAREN, "to close the function type");
            if (first->is_or && !first->in_parens) fn->or_misplaced = 'p';          // `((int or string) => bool)`
            return fn;
        }
        vec_push(parts, first);
        while (accept(p, T_COMMA)) vec_push(parts, parse_type(p));
        expect(p, T_RPAREN, "to close the type");
        if (parts.len == 1) { first->in_parens = true; return first; }
        TypeExpr *tu = mk_te(TE_TUPLE, loc);
        tu->args = parts.data;
        tu->nargs = parts.len;
        return tu;
    }
    perr(p, loc, "expected a type, but found %s", found_text(t));
}

// `[` whole number `]`, `[` name `]` or `[` `-` whole number `]`: the length of an array, not type arguments.
static bool at_array_size(Parser *p) {
    if (!at(p, T_LBRACKET)) return false;
    Tok k = peekn(p, 1)->kind;
    if ((k == T_INT || k == T_IDENT) && peekn(p, 2)->kind == T_RBRACKET) return true;
    return k == T_MINUS && peekn(p, 2)->kind == T_INT && peekn(p, 3)->kind == T_RBRACKET;
}

// Whether an `or` between two types is here: the word `or`, and after it something a type can
// start with. Elsewhere `or` is a name like any other.
static bool at_or(Parser *p) {
    if (!is_ident(p, "or")) return false;
    Token *n = peekn(p, 1);
    return is_basic_type_tok(n->kind) || n->kind == K_MAP || n->kind == K_SET || n->kind == K_SEQ || n->kind == K_PTR ||
           n->kind == T_TYPENAME || n->kind == T_LPAREN ||
           (n->kind == T_IDENT && peekn(p, 2)->kind == T_DOT && peekn(p, 3)->kind == T_TYPENAME);
}

static TypeExpr *parse_one_type(Parser *p);

// A type: one type, or two joined by `or` (SPEC 5.7). `[]`, `[N]` and `?` bind tighter, so
// `int[] or string` is a list or an error. A third `or` is read, so that the message about
// it can show the whole type, and marked.
static TypeExpr *parse_type(Parser *p) {
    TypeExpr *t = parse_one_type(p);
    while (at_or(p)) {
        TypeExpr *o = mk_te(TE_NAME, t->loc);
        if (t->is_or && !t->in_parens) { o->or_misplaced = 'o'; o->loc = loc_here(p); }
        p->pos++;
        o->is_or = true;
        o->name = intern("Result");
        o->args = xalloc(2 * sizeof(TypeExpr *));
        o->args[0] = t;
        o->args[1] = parse_one_type(p);
        o->nargs = 2;
        t = o;
    }
    return t;
}

// One type with its suffixes, without an `or` that is not in parentheses.
static TypeExpr *parse_one_type(Parser *p) {
    TypeExpr *t = parse_type_primary(p);
    for (;;) {
        if (at(p, T_LBRACKET) && (peekn(p, 1)->kind == T_RBRACKET || at_array_size(p))) {
            // A run of `[]` and `[N]` is read in the order of the indexes, as in C: `float[4][3]` is
            // 4 rows of 3, so the suffix written last belongs to the innermost type.
            VEC(TypeExpr *) dims = {0};
            while (at(p, T_LBRACKET) && (peekn(p, 1)->kind == T_RBRACKET || at_array_size(p))) {
                Loc loc = loc_here(p);
                p->pos++;
                TypeExpr *d;
                if (at(p, T_RBRACKET)) d = mk_te(TE_LIST, loc);
                else {
                    d = mk_te(TE_ARRAY, loc);
                    d->size_loc = loc_here(p);
                    bool neg = accept(p, T_MINUS);
                    if (at(p, T_IDENT)) d->size_name = cur(p)->text;
                    else d->size = neg ? -(int64_t)cur(p)->ival : (int64_t)cur(p)->ival;
                    if (at(p, T_INT) && cur(p)->ival > (uint64_t)INT64_MAX) d->size = INT64_MAX;
                    p->pos++;
                }
                p->pos++;
                vec_push(dims, d);
            }
            for (int i = dims.len - 1; i >= 0; i--) { dims.data[i]->elem = t; t = dims.data[i]; }
        } else if (at(p, T_QUESTION)) {
            Loc loc = loc_here(p);
            p->pos++;
            TypeExpr *o = mk_te(TE_OPT, loc);
            o->elem = t;
            t = o;
        } else break;
    }
    return t;
}

static TypeExpr *try_type(Parser *p) {
    int save = p->pos;
    jmp_buf jb;
    jmp_buf *prev = p->spec_jmp;
    TypeExpr *volatile t = NULL;
    p->spec_jmp = &jb;
    p->spec++;
    if (setjmp(jb) == 0) t = parse_type(p);
    else t = NULL;
    p->spec--;
    p->spec_jmp = prev;
    if (!t) p->pos = save;
    return t;
}

// `[types]` followed by `(`; otherwise nothing is consumed.
static bool try_targs(Parser *p, TypeExpr ***out, int *n) {
    int save = p->pos;
    jmp_buf jb;
    jmp_buf *prev = p->spec_jmp;
    volatile bool ok = false;
    p->spec_jmp = &jb;
    p->spec++;
    if (setjmp(jb) == 0) { parse_type_args(p, out, n); ok = true; }
    p->spec--;
    p->spec_jmp = prev;
    if (ok && at(p, T_LPAREN)) return true;
    p->pos = save;
    *out = NULL;
    *n = 0;
    return false;
}

// A declaration starts with `type name` followed by `=` or `;`.
static TypeExpr *try_decl_start(Parser *p) {
    int save = p->pos;
    TypeExpr *t = try_type(p);
    if (t && at(p, T_IDENT) && (peekn(p, 1)->kind == T_ASSIGN || peekn(p, 1)->kind == T_SEMI)) return t;
    if (t && is_reserved(cur(p)) && (peekn(p, 1)->kind == T_ASSIGN || peekn(p, 1)->kind == T_SEMI))
        perr(p, loc_here(p), "`%s` is a reserved word, so it cannot be the name of a variable\nhelp: choose another name", tok_name(cur(p)->kind));
    if (t && at(p, T_TYPENAME) && (peekn(p, 1)->kind == T_ASSIGN || peekn(p, 1)->kind == T_SEMI))
        perr(p, loc_here(p), "the name `%s` must start with a lowercase letter; only types and datatype cases are capitalized", cur(p)->text);
    if (t && cur(p)->kind >= K_AS && cur(p)->kind <= K_F64 && (peekn(p, 1)->kind == T_ASSIGN || peekn(p, 1)->kind == T_SEMI))
        perr(p, loc_here(p), "expected a name for the variable, but found `%s`, which is a reserved word", tok_name(cur(p)->kind));
    p->pos = save;
    return NULL;
}

// ---------------------------------------------------------------- patterns

static Pat *mk_pat(PKind k, Loc loc) {
    Pat *q = xalloc(sizeof *q);
    q->kind = k;
    q->loc = loc;
    q->rest = -1;
    return q;
}

static void utf8_put(SB *b, int64_t cp) {
    if (cp < 0x80) sb_putc(b, (char)cp);
    else if (cp < 0x800) { sb_putc(b, (char)(0xC0 | (cp >> 6))); sb_putc(b, (char)(0x80 | (cp & 0x3F))); }
    else if (cp < 0x10000) {
        sb_putc(b, (char)(0xE0 | (cp >> 12)));
        sb_putc(b, (char)(0x80 | ((cp >> 6) & 0x3F)));
        sb_putc(b, (char)(0x80 | (cp & 0x3F)));
    } else {
        sb_putc(b, (char)(0xF0 | (cp >> 18)));
        sb_putc(b, (char)(0x80 | ((cp >> 12) & 0x3F)));
        sb_putc(b, (char)(0x80 | ((cp >> 6) & 0x3F)));
        sb_putc(b, (char)(0x80 | (cp & 0x3F)));
    }
}

// Decode a text literal that must not contain {expressions}.
static const char *plain_string(Parser *p, Token *t, int *len) {
    SB b = {0};
    const char *s = t->text, *end = t->text + t->len;
    while (s < end) {
        if (*s == '{') perr(p, t->loc, "`{...}` cannot be used in text here; write `\\{` for a brace");
        int a = 0;
        bool is_byte = false;
        int64_t c = decode_char(s, end, &a, &is_byte);
        if (c < 0) perr(p, t->loc, "this text contains an escape that is not valid");
        if (is_byte) sb_putc(&b, (char)c); else utf8_put(&b, c);
        s += a;
    }
    *len = (int)b.len;
    return xstrndup(b.data ? b.data : "", b.len);
}

static bool pat_number(Parser *p, int64_t *out, bool *is_char) {
    bool neg = false;
    if (at(p, T_CHAR)) { *out = (int64_t)cur(p)->ival; *is_char = true; p->pos++; return true; }
    if (at(p, T_MINUS) && peekn(p, 1)->kind == T_INT) { neg = true; p->pos++; }
    if (!at(p, T_INT)) return false;
    uint64_t v = cur(p)->ival;
    if (v > (uint64_t)INT64_MAX + (neg ? 1 : 0)) perr(p, loc_here(p), "this number is too large");
    *out = neg ? (int64_t)(0 - v) : (int64_t)v;
    *is_char = false;
    p->pos++;
    return true;
}

static Pat *parse_pattern_primary(Parser *p) {
    Token *t = cur(p);
    Loc loc = t->loc;
    switch (t->kind) {
    case T_IDENT:
        if (peekn(p, 1)->kind == T_DOT && peekn(p, 2)->kind == T_TYPENAME) {
            // module.Case(...) or module.Enum.Case(...)
            Pat *q = mk_pat(P_CASE, loc);
            q->qual = t->text;
            p->pos += 2;
            q->name = cur(p)->text;
            p->pos++;
            if (at(p, T_DOT) && peekn(p, 1)->kind == T_TYPENAME) {
                q->qual = intern(xfmt("%s.%s", t->text, q->name));
                q->name = peekn(p, 1)->text;
                p->pos += 2;
            }
            if (accept(p, T_LPAREN)) {
                VEC(Pat *) v = {0};
                if (!at(p, T_RPAREN)) { do { vec_push(v, parse_pattern(p)); } while (accept(p, T_COMMA)); }
                expect(p, T_RPAREN, "to close the pattern");
                q->subs = v.data;
                q->nsubs = v.len;
            }
            return q;
        }
        p->pos++;
        if (strcmp(t->text, "_") == 0) return mk_pat(P_WILD, loc);
        {
            Pat *q = mk_pat(P_BIND, loc);
            q->name = t->text;
            return q;
        }
    case T_INT: case T_MINUS: case T_CHAR: {
        int64_t v;
        bool is_char;
        int start = p->pos;
        if (!pat_number(p, &v, &is_char)) perr(p, loc, "expected a pattern");
        if (at(p, T_DOTDOT) || is_ident(p, "to")) {
            int sep = p->pos;
            p->pos++;
            int64_t hi;
            bool hc;
            if (!pat_number(p, &hi, &hc) || hc != is_char) perr(p, loc_here(p), "a range pattern needs a number or character of the same kind on both sides of `to`");
            if (p->toks[sep].kind == T_DOTDOT)
                psoft(p, p->toks[sep].loc, "a range is written `a to b`, not `a..b`\nhelp: write `%s to %s`", tok_text(p, start, sep), tok_text(p, sep + 1, p->pos));
            Pat *q = mk_pat(P_RANGE, loc);
            q->lo = v;
            q->hi = hi;
            q->is_char = is_char;
            return q;
        }
        Pat *q = mk_pat(is_char ? P_CHAR : P_INT, loc);
        q->lo = v;
        q->is_char = is_char;
        return q;
    }
    case T_STRING: {
        p->pos++;
        Pat *q = mk_pat(P_STR, loc);
        q->str = plain_string(p, t, &q->slen);
        return q;
    }
    case K_TRUE: case K_FALSE: {
        p->pos++;
        Pat *q = mk_pat(P_BOOL, loc);
        q->bval = t->kind == K_TRUE;
        return q;
    }
    case K_NONE:
        p->pos++;
        return mk_pat(P_NONE, loc);
    case T_TYPENAME: {
        p->pos++;
        const char *name = t->text, *qual = NULL;
        if (at(p, T_DOT) && peekn(p, 1)->kind == T_TYPENAME) {
            qual = name;
            p->pos++;
            name = cur(p)->text;
            p->pos++;
        }
        if (at(p, T_LBRACE)) {
            p->pos++;
            Pat *q = mk_pat(P_STRUCT, loc);
            q->name = name;
            q->qual = qual;
            VEC(Pat *) subs = {0};
            VEC(const char *) fields = {0};
            while (!at(p, T_RBRACE)) {
                Token *f = expect(p, T_IDENT, "as a field name in the pattern");
                Pat *sub;
                if (accept(p, T_COLON)) sub = parse_pattern(p);
                else { sub = mk_pat(P_BIND, f->loc); sub->name = f->text; }
                vec_push(fields, f->text);
                vec_push(subs, sub);
                if (!accept(p, T_COMMA)) break;
            }
            expect(p, T_RBRACE, "to close the pattern");
            q->subs = subs.data;
            q->nsubs = subs.len;
            q->fields = fields.data;
            return q;
        }
        if (at(p, T_IDENT) && !qual) {
            Pat *q = mk_pat(P_CLASS, loc);
            q->name = name;
            q->str = cur(p)->text;      // the variable that receives the instance
            p->pos++;
            return q;
        }
        Pat *q = mk_pat(P_CASE, loc);
        q->name = name;
        q->qual = qual;
        if (accept(p, T_LPAREN)) {
            VEC(Pat *) v = {0};
            if (!at(p, T_RPAREN)) { do { vec_push(v, parse_pattern(p)); } while (accept(p, T_COMMA)); }
            expect(p, T_RPAREN, "to close the pattern");
            q->subs = v.data;
            q->nsubs = v.len;
            q->bval = true;             // written with parentheses
        }
        return q;
    }
    case T_LPAREN: {
        p->pos++;
        VEC(Pat *) v = {0};
        do { vec_push(v, parse_pattern(p)); } while (accept(p, T_COMMA));
        expect(p, T_RPAREN, "to close the pattern");
        if (v.len == 1) return v.data[0];
        Pat *q = mk_pat(P_TUPLE, loc);
        q->subs = v.data;
        q->nsubs = v.len;
        return q;
    }
    case T_LBRACKET: {
        p->pos++;
        Pat *q = mk_pat(P_LIST, loc);
        VEC(Pat *) v = {0};
        while (!at(p, T_RBRACKET)) {
            if (at(p, T_DOTDOT)) {
                if (q->rest >= 0) perr(p, loc_here(p), "a list pattern can contain `..` only once");
                p->pos++;
                q->rest = v.len;
                if (at(p, T_IDENT)) {
                    if (strcmp(cur(p)->text, "_") != 0) q->rest_name = cur(p)->text;
                    p->pos++;
                }
            } else {
                vec_push(v, parse_pattern(p));
            }
            if (!accept(p, T_COMMA)) break;
        }
        expect(p, T_RBRACKET, "to close the list pattern");
        q->subs = v.data;
        q->nsubs = v.len;
        return q;
    }
    default:
        perr(p, loc, "expected a pattern, but found %s%s", found_text(t), is_reserved(t) ? RESERVED_NAME : "");
    }
}

static Pat *parse_pattern(Parser *p) {
    Pat *q = parse_pattern_primary(p);
    while (at(p, K_AS)) {
        Loc loc = loc_here(p);
        p->pos++;
        Token *n = expect(p, T_IDENT, "after `as`");
        Pat *a = mk_pat(P_AS, loc);
        a->inner = q;
        a->name = n->text;
        q = a;
    }
    return q;
}

// A parenthesized pattern directly followed by `in`; otherwise nothing is consumed.
static Pat *try_pattern_in(Parser *p) {
    int save = p->pos;
    jmp_buf jb;
    jmp_buf *prev = p->spec_jmp;
    Pat *volatile q = NULL;
    p->spec_jmp = &jb;
    p->spec++;
    if (setjmp(jb) == 0) q = parse_pattern(p);
    else q = NULL;
    p->spec--;
    p->spec_jmp = prev;
    if (q && at(p, K_IN)) return q;
    p->pos = save;
    return NULL;
}

static ForVars parse_forvars(Parser *p) {
    ForVars fv = {0};
    fv.loc = loc_here(p);
    if (at(p, T_IDENT) && peekn(p, 1)->kind == K_IN) {
        fv.v1 = cur(p)->text;
        p->pos++;
    } else if (at(p, T_IDENT) && peekn(p, 1)->kind == T_COMMA && peekn(p, 2)->kind == T_IDENT && peekn(p, 3)->kind == K_IN) {
        fv.v1 = cur(p)->text;
        fv.v2 = peekn(p, 2)->text;
        p->pos += 3;
    } else {
        fv.pat = parse_pattern(p);
    }
    return fv;
}

// ---------------------------------------------------------------- expressions

static Expr *mk_expr(EKind k, Loc loc) {
    Expr *e = xalloc(sizeof *e);
    e->kind = k;
    e->loc = loc;
    return e;
}

// Tells the message printer how far the expression `e` reaches: from the token `first` to
// the last one read. A message about `e` then marks all of it, not only the word at `e->loc`.
// Not for a lambda: its place is its first parameter, which gets messages of its own.
static Expr *spanned(Parser *p, Expr *e, int first) {
    if (p->spec == 0 && p->pos - first > 1 && e->kind != E_LAMBDA)
        span_note(e->loc, p->toks[first].loc, p->toks[p->pos - 1].loc);
    return e;
}

static Expr *mk_binary(int op, Expr *a, Expr *b, Loc loc) {
    Expr *e = mk_expr(E_BINARY, loc);
    e->op = op;
    e->a = a;
    e->b = b;
    return e;
}

static const char *skip_nested(const char *s, const char *end) {
    // s is just past '{'; returns pointer to the matching '}'
    int depth = 1;
    while (s < end) {
        char c = *s;
        if (c == '"') {
            s++;
            while (s < end && *s != '"') {
                if (*s == '\\') s++;
                else if (*s == '{') { s = skip_nested(s + 1, end); }
                s++;
            }
            s++;
            continue;
        }
        if (c == '\'') {
            s++;
            while (s < end && *s != '\'') { if (*s == '\\') s++; s++; }
            s++;
            continue;
        }
        if (c == '{') depth++;
        if (c == '}') { depth--; if (depth == 0) return s; }
        s++;
    }
    return end;
}

static bool blank_line(const char *s, const char *e) {
    for (; s < e; s++) if (*s != ' ' && *s != '\t' && *s != '\r') return false;
    return true;
}

// Text on several lines, as it is meant: the line of the opening `"""` and that of the
// closing one (when nothing else is on it) go, and so does the indentation that all lines
// share, the closing `"""` included. A line with only blanks becomes empty. `at` gives the
// place of each byte of `src`; *out and *out_at are the same for the result.
static int dedent(const char *src, int n, const Loc *at, char **out, Loc **out_at) {
    const char *end = src + n;
    const char *first = memchr(src, '\n', (size_t)n);
    first = first ? first + 1 : end;                  // the lexer saw only blanks before it
    const char *last = end;                           // the start of the line of the closing `"""`
    while (last > first && last[-1] != '\n') last--;
    bool own_line = blank_line(last, end);
    const char *pre = NULL;                           // the shared indentation
    int npre = 0;
    for (const char *l = first; l <= end; ) {
        const char *le = memchr(l, '\n', (size_t)(end - l));
        if (!le) le = end;
        if (!blank_line(l, le) || l == last) {
            int w = 0;
            while (l + w < le && (l[w] == ' ' || l[w] == '\t')) w++;
            if (!pre) { pre = l; npre = w; }
            else {
                int k = 0;
                while (k < npre && k < w && pre[k] == l[k]) k++;
                npre = k;
            }
        }
        if (le == end) break;
        l = le + 1;
    }
    char *o = xalloc((size_t)n + 1);
    Loc *oat = xalloc(sizeof(Loc) * ((size_t)n + 1));
    int on = 0;
    const char *stop = own_line ? (last > first ? last - 1 : first) : end;   // the line end before the closing line goes too
    for (const char *l = first; l < stop; ) {
        const char *le = memchr(l, '\n', (size_t)(stop - l));
        if (!le) le = stop;
        if (!blank_line(l, le)) {
            const char *q = l + npre;
            const char *qe = le;
            if (qe > q && qe[-1] == '\r') qe--;
            for (; q < qe; q++) { o[on] = *q; oat[on] = at[q - src]; on++; }
        }
        if (le >= stop) break;
        o[on] = '\n'; oat[on] = at[le - src]; on++;
        l = le + 1;
    }
    oat[on] = at[n];
    *out = o;
    *out_at = oat;
    return on;
}

static Expr *parse_string(Parser *p, Token *t) {
    Expr *e = mk_expr(E_STR, t->loc);
    VEC(StrPart) parts = {0};
    SB lit = {0};
    int flags = (int)t->ival;
    bool raw = flags & TEXT_RAW;
    // the text between the quotes, and the place of each of its bytes
    Loc *at = xalloc(sizeof(Loc) * ((size_t)t->len + 1));
    Loc l = t->loc;
    l.col += (raw ? 1 : 0) + ((flags & (TEXT_LINES | TEXT_TRIPLE)) ? 3 : 1);
    for (int i = 0; i < t->len; i++) {
        at[i] = l;
        if (t->text[i] == '\n') { l.line++; l.col = 1; }
        else if (((unsigned char)t->text[i] & 0xC0) != 0x80) l.col++;
    }
    at[t->len] = l;
    const char *text = t->text;
    int n = t->len;
    if (flags & TEXT_LINES) {
        char *o;
        n = dedent(t->text, t->len, at, &o, &at);
        text = o;
    }
    const char *s = text, *end = text + n;
    while (s < end) {
        if (*s == '{' && !raw) {
            const char *close = skip_nested(s + 1, end);
            if (close >= end) perr(p, at[s - text], "`{` in text has no matching `}`; write `\\{` for a brace");
            if (lit.len > 0) {
                StrPart sp = { false, xstrndup(lit.data, lit.len), (int)lit.len, NULL, NULL };
                vec_push(parts, sp);
                lit.len = 0;
            }
            int lex_before = lex_errors;
            Loc in = at[s + 1 - text];
            TokenList sub = lex(t->loc.file, s + 1, (size_t)(close - s - 1), in.line, in.col);
            if (lex_errors != lex_before) pfail(p);          // reported by the lexer
            Parser sp_ = { sub.data, sub.len, 0, p->spec, p->spec_jmp, false, p->mod, p->rec, p->member_rec, p->top_rec, p->quiet };
            if (sub.len <= 1) perr(p, at[s - text], "`{}` in text is empty; write `\\{` for a brace");
            StrPart part = { true, NULL, 0, NULL, NULL };
            part.e = parse_expr(&sp_);
            if (sp_.toks[sp_.pos].kind == T_COLON) {
                const char *f = sp_.toks[sp_.pos].text + 1;
                while (f < close && *f == ' ') f++;
                const char *fe = close;
                while (fe > f && fe[-1] == ' ') fe--;
                part.fmt = xstrndup(f, (size_t)(fe - f));
            } else if (sp_.toks[sp_.pos].kind != T_EOF) {
                perr(p, sp_.toks[sp_.pos].loc, "unexpected %s inside `{...}` in text"
                     "\nhelp: `{...}` in text holds a value to put in it; for a brace itself write `\\{` and `\\}`, or use raw text: `r\"...\"`",
                     found_text(&sp_.toks[sp_.pos]));
            }
            vec_push(parts, part);
            s = close + 1;
            continue;
        }
        if (raw && *s == '\\') { sb_putc(&lit, '\\'); s++; continue; }
        int a = 0;
        bool is_byte = false;
        int64_t c = decode_char(s, end, &a, &is_byte);
        if (c < 0) {
            if (*s == '\\') perr(p, at[s - text], "this text contains an escape that is not valid"
                                 "\nhelp: the escapes are \\n \\t \\r \\0 \\\\ \\\" \\' \\{ \\} \\xNN and \\u{NNNN}; in raw text, `r\"...\"`, `\\` means itself");
            perr(p, at[s - text], "this text contains bytes that are not UTF-8");
        }
        if (is_byte) sb_putc(&lit, (char)c); else utf8_put(&lit, c);
        s += a;
    }
    if (lit.len > 0 || parts.len == 0) {
        StrPart sp = { false, xstrndup(lit.data ? lit.data : "", lit.len), (int)lit.len, NULL, NULL };
        vec_push(parts, sp);
    }
    e->parts = parts.data;
    e->nparts = parts.len;
    return e;
}

static bool lambda_ahead(Parser *p) {
    if (at(p, T_IDENT) && peekn(p, 1)->kind == T_ARROW) return true;
    if (!at(p, T_LPAREN)) return false;
    int depth = 0;
    for (int i = p->pos; i < p->ntoks; i++) {
        Tok k = p->toks[i].kind;
        if (k == T_LPAREN) depth++;
        else if (k == T_RPAREN) { if (--depth == 0) return i + 1 < p->ntoks && p->toks[i + 1].kind == T_ARROW; }
        else if (k == T_SEMI || k == T_LBRACE || k == T_RBRACE || k == T_EOF) return false;
    }
    return false;
}

static Expr *parse_lambda(Parser *p) {
    Expr *e = mk_expr(E_LAMBDA, loc_here(p));
    VEC(Param) params = {0};
    if (at(p, T_IDENT)) {
        Param pa = { cur(p)->text, NULL, cur(p)->loc, false, NULL };
        vec_push(params, pa);
        p->pos++;
    } else {
        expect(p, T_LPAREN, "to start the lambda's parameters");
        while (!at(p, T_RPAREN)) {
            Param pa = {0};
            pa.loc = loc_here(p);
            if (at(p, T_IDENT) && (peekn(p, 1)->kind == T_COMMA || peekn(p, 1)->kind == T_RPAREN)) {
                pa.name = cur(p)->text;
                p->pos++;
            } else {
                pa.type = parse_type(p);
                Token *n = expect(p, T_IDENT, "as the parameter's name");
                pa.name = n->text;
                pa.loc = n->loc;
            }
            vec_push(params, pa);
            if (!accept(p, T_COMMA)) break;
        }
        expect(p, T_RPAREN, "to close the lambda's parameters");
    }
    expect(p, T_ARROW, "in the lambda");
    e->params = params.data;
    e->nparams = params.len;
    bool save = p->no_struct_lit;
    p->no_struct_lit = false;
    if (at(p, T_LBRACE)) e->body_block = parse_block(p);
    else { p->no_struct_lit = save; e->body_expr = parse_expr(p); }
    p->no_struct_lit = save;
    return e;
}

static void parse_args(Parser *p, Expr *call) {
    VEC(Expr *) args = {0};
    VEC(bool) refs = {0};
    bool save = p->no_struct_lit;
    p->no_struct_lit = false;
    while (!at(p, T_RPAREN)) {
        bool r = accept(p, K_REF);
        vec_push(refs, r);
        vec_push(args, parse_expr(p));
        if (!accept(p, T_COMMA)) break;
    }
    expect(p, T_RPAREN, "to close the argument list");
    p->no_struct_lit = save;
    call->items = args.data;
    call->nitems = args.len;
    call->refs = refs.data;
}

static void parse_comp_clauses(Parser *p, Expr *e) {
    VEC(CompClause) cs = {0};
    while (at(p, K_FOR)) {
        p->pos++;
        CompClause c = {0};
        c.vars = parse_forvars(p);
        expect(p, K_IN, "in the comprehension");
        // the loop source stops before `if`, `for` or the closing bracket; `?:` is not allowed unparenthesized
        c.iter = parse_expr(p);
        if (accept(p, K_IF)) c.cond = parse_expr(p);
        vec_push(cs, c);
    }
    e->comps = cs.data;
    e->ncomps = cs.len;
}

static Expr *parse_struct_lit(Parser *p, TypeExpr *te, Loc loc) {
    Expr *e = mk_expr(E_STRUCT_LIT, loc);
    e->texpr = te;
    VEC(Expr *) vals = {0};
    VEC(const char *) names = {0};
    expect(p, T_LBRACE, "to start the fields");
    bool save = p->no_struct_lit;
    p->no_struct_lit = false;
    while (!at(p, T_RBRACE)) {
        Token *n = expect(p, T_IDENT, "as a field name");
        expect(p, T_COLON, "after the field name");
        vec_push(names, n->text);
        vec_push(vals, parse_expr(p));
        if (!accept(p, T_COMMA)) break;
    }
    expect(p, T_RBRACE, "to close the fields");
    p->no_struct_lit = save;
    e->names = names.data;
    e->vals = vals.data;
    e->nitems = vals.len;
    return e;
}

// An expression, if one can be read here; otherwise nothing is consumed.
static Expr *try_expr(Parser *p) {
    int save = p->pos;
    bool nsl = p->no_struct_lit;
    jmp_buf jb;
    jmp_buf *prev = p->spec_jmp;
    Expr *volatile e = NULL;
    p->spec_jmp = &jb;
    p->spec++;
    p->no_struct_lit = false;
    if (setjmp(jb) == 0) e = parse_expr(p);
    else e = NULL;
    p->spec--;
    p->spec_jmp = prev;
    p->no_struct_lit = nsl;
    if (!e) p->pos = save;
    return e;
}

// After a name that is not capitalized, at `[` or `<`. `name[types](` gives the call its type
// arguments, as in `first[int](xs)`; anything else in the brackets is an index and is left
// for the caller. Where the brackets can be read both ways (`table[Red](x)`: `Red` may be a
// type or an enum case), the other reading is kept in `alt`, as an index with nothing to
// index yet, and the checker takes it when `name` turns out not to be a function.
static void call_targs(Parser *p, Expr *e) {
    if (at(p, T_LT)) {
        int end = old_list_end(p, p->pos, false);
        if (end > 0 && p->toks[end].kind == T_LPAREN) old_generics(p, false);
        return;
    }
    int open = p->pos;
    if (!try_targs(p, &e->targs, &e->ntargs)) return;
    int end = p->pos;
    p->pos = open + 1;
    Expr *x = try_expr(p);
    if (x && p->pos == end - 1) {
        e->alt = mk_expr(E_INDEX, p->toks[open].loc);
        e->alt->b = x;
    }
    p->pos = end;
}

// `float[3](xs)`: a type that ends in an array length, then `(`: the conversion of a list to an
// array, which tests the length. Nothing is consumed when this is not one.
static Expr *array_conversion(Parser *p) {
    int save = p->pos;
    Loc loc = loc_here(p);
    TypeExpr *te = try_type(p);
    if (!te || te->kind != TE_ARRAY || !at(p, T_LPAREN)) { p->pos = save; return NULL; }
    p->pos++;
    Expr *e = mk_expr(E_CONVCALL, loc);
    e->texpr = te;
    bool keep = p->no_struct_lit;
    p->no_struct_lit = false;
    e->a = parse_expr(p);
    expect(p, T_RPAREN, "to close the conversion");
    p->no_struct_lit = keep;
    return e;
}

static Expr *parse_primary(Parser *p) {
    Token *t = cur(p);
    Loc loc = t->loc;
    switch (t->kind) {
    case T_INT: { p->pos++; Expr *e = mk_expr(E_INT, loc); e->ival = t->ival; return e; }
    case T_FLOAT: { p->pos++; Expr *e = mk_expr(E_FLOAT, loc); e->fval = t->fval; return e; }
    case T_CHAR: { p->pos++; Expr *e = mk_expr(E_CHAR, loc); e->ival = t->ival; return e; }
    case T_STRING: p->pos++; return parse_string(p, t);
    case K_TRUE: case K_FALSE: { p->pos++; Expr *e = mk_expr(E_BOOL, loc); e->ival = t->kind == K_TRUE; return e; }
    case K_NONE: p->pos++; return mk_expr(E_NONE, loc);
    case K_THIS: p->pos++; return mk_expr(E_THIS, loc);
    case K_CASE: {
        // `case` that gives a value
        p->pos++;
        Expr *e = mk_expr(E_CASE, loc);
        bool save = p->no_struct_lit;
        p->no_struct_lit = false;
        expect(p, T_LPAREN, "after `case`");
        e->a = parse_expr(p);
        expect(p, T_RPAREN, "to close `case (...)`");
        expect(p, T_LBRACE, "to start the arms");
        if (!at(p, T_PIPE)) perr(p, loc_here(p), "each arm of a `case` starts with `|`");
        ArmVec arms = {0};
        while (at(p, T_PIPE)) guarded(p, 0, value_arm_item, &arms);
        e->arms = arms.data;
        e->narms = arms.len;
        expect(p, T_RBRACE, "to close the `case`");
        p->no_struct_lit = save;
        return e;
    }
    case K_SUPER: p->pos++; return mk_expr(E_SUPER, loc);
    case T_IDENT: {
        p->pos++;
        Expr *e = mk_expr(E_IDENT, loc);
        e->name = t->text;
        if (at(p, T_LBRACKET) || at(p, T_LT)) call_targs(p, e);
        return e;
    }
    case T_TYPENAME: {
        if (peekn(p, 1)->kind == T_LBRACKET) { Expr *conv = array_conversion(p); if (conv) return conv; }
        p->pos++;
        TypeExpr **targs = NULL;
        int ntargs = 0;
        // a capitalized name is never indexed: `[` with a type after it starts its type arguments
        if (at(p, T_LBRACKET) && peekn(p, 1)->kind != T_RBRACKET) parse_type_args(p, &targs, &ntargs);
        else if (at(p, T_LT)) {
            int end = old_list_end(p, p->pos, false);
            if (end > 0 && (p->toks[end].kind == T_LPAREN || p->toks[end].kind == T_LBRACE || p->toks[end].kind == T_DOT)) old_generics(p, false);
        }
        if (at(p, T_LBRACE) && !p->no_struct_lit) {
            TypeExpr *te = mk_te(TE_NAME, loc);
            te->name = t->text;
            te->args = targs;
            te->nargs = ntargs;
            return parse_struct_lit(p, te, loc);
        }
        Expr *e = mk_expr(E_TYPENAME, loc);
        e->name = t->text;
        e->targs = targs;
        e->ntargs = ntargs;
        return e;
    }
    case T_LPAREN: {
        p->pos++;
        bool save = p->no_struct_lit;
        p->no_struct_lit = false;
        Expr *first = parse_expr(p);
        if (at(p, T_COMMA)) {
            VEC(Expr *) v = {0};
            vec_push(v, first);
            while (accept(p, T_COMMA)) vec_push(v, parse_expr(p));
            expect(p, T_RPAREN, "to close the tuple");
            p->no_struct_lit = save;
            Expr *e = mk_expr(E_TUPLE, loc);
            e->items = v.data;
            e->nitems = v.len;
            return e;
        }
        expect(p, T_RPAREN, "to close the parenthesis");
        p->no_struct_lit = save;
        return first;
    }
    case T_LBRACKET: {
        p->pos++;
        bool save = p->no_struct_lit;
        p->no_struct_lit = false;
        Expr *e = mk_expr(E_LIST, loc);
        if (!at(p, T_RBRACKET)) {
            Expr *first = parse_expr(p);
            if (at(p, K_FOR)) {
                e->kind = E_COMP;
                e->brace_kind = 0;
                e->a = first;
                parse_comp_clauses(p, e);
            } else {
                VEC(Expr *) v = {0};
                vec_push(v, first);
                while (accept(p, T_COMMA)) {
                    if (at(p, T_RBRACKET)) break;
                    vec_push(v, parse_expr(p));
                }
                e->items = v.data;
                e->nitems = v.len;
            }
        }
        expect(p, T_RBRACKET, "to close the list");
        p->no_struct_lit = save;
        return e;
    }
    case T_LBRACE: {
        p->pos++;
        bool save = p->no_struct_lit;
        p->no_struct_lit = false;
        Expr *e = mk_expr(E_BRACES, loc);
        if (!at(p, T_RBRACE)) {
            Expr *k = parse_expr(p);
            if (accept(p, T_COLON)) {
                Expr *v = parse_expr(p);
                if (at(p, K_FOR)) {
                    e->kind = E_COMP;
                    e->brace_kind = 1;
                    e->a = k;
                    e->b = v;
                    parse_comp_clauses(p, e);
                } else {
                    VEC(Expr *) ks = {0}, vs = {0};
                    vec_push(ks, k);
                    vec_push(vs, v);
                    while (accept(p, T_COMMA)) {
                        if (at(p, T_RBRACE)) break;
                        vec_push(ks, parse_expr(p));
                        expect(p, T_COLON, "between a key and its value");
                        vec_push(vs, parse_expr(p));
                    }
                    e->brace_kind = 1;
                    e->items = ks.data;
                    e->vals = vs.data;
                    e->nitems = ks.len;
                }
            } else if (at(p, K_FOR)) {
                e->kind = E_COMP;
                e->brace_kind = 2;
                e->a = k;
                parse_comp_clauses(p, e);
            } else {
                VEC(Expr *) v = {0};
                vec_push(v, k);
                while (accept(p, T_COMMA)) {
                    if (at(p, T_RBRACE)) break;
                    vec_push(v, parse_expr(p));
                }
                e->brace_kind = 2;
                e->items = v.data;
                e->nitems = v.len;
            }
        }
        expect(p, T_RBRACE, "to close the braces");
        p->no_struct_lit = save;
        return e;
    }
    default:
        if (is_basic_type_tok(t->kind) && t->kind != K_VOID && peekn(p, 1)->kind == T_LBRACKET) { Expr *conv = array_conversion(p); if (conv) return conv; }
        if (is_basic_type_tok(t->kind) && t->kind != K_VOID && peekn(p, 1)->kind == T_LPAREN) {
            p->pos += 2;
            Expr *e = mk_expr(E_CONVCALL, loc);
            TypeExpr *te = mk_te(TE_NAME, loc);
            te->tok = t->kind;
            e->texpr = te;
            bool save = p->no_struct_lit;
            p->no_struct_lit = false;
            e->a = parse_expr(p);
            expect(p, T_RPAREN, "to close the conversion");
            p->no_struct_lit = save;
            return e;
        }
        if (t->kind == K_PARALLEL) {
            p->pos++;
            if (!at(p, T_LBRACKET)) perr(p, loc_here(p), "`parallel` in an expression must be followed by a list comprehension: `parallel [f(x) for x in xs]`");
            Expr *e = parse_primary(p);
            if (e->kind != E_COMP) perr(p, loc, "`parallel` in an expression must be followed by a list comprehension: `parallel [f(x) for x in xs]`");
            e->is_parallel = true;
            e->loc = loc;
            return e;
        }
        if (t->kind == K_FORALL || t->kind == K_EXISTS) {
            p->pos++;
            Expr *e = mk_expr(E_QUANT, loc);
            e->op = t->kind;
            expect(p, T_LPAREN, t->kind == K_FORALL ? "after `forall`" : "after `exists`");
            Token *name = cur(p);
            expect(p, T_IDENT, "as the name that goes through the range");
            e->name = name->text;
            expect(p, K_IN, "after the name");
            bool save = p->no_struct_lit;
            p->no_struct_lit = false;
            e->a = parse_expr(p);
            expect(p, T_RPAREN, "to close the range");
            p->no_struct_lit = save;
            e->b = parse_expr(p);
            return e;
        }
        perr(p, loc, "expected an expression, but found %s%s", found_text(t), reserved_as_name(t) ? RESERVED_NAME : "");
    }
}

// At `from` just after the `[` of an index: whether it starts `xs[from a]`, a slice to the end.
// As in `give from`, a name, a number, a text or `this` follows it; `xs[from]` and `xs[from + 1]`
// index with a variable named `from`, and so does `xs[from to b]`, a range that starts there.
static bool at_from_slice(Parser *p) {
    if (!is_ident(p, "from")) return false;
    Token *n = peekn(p, 1);
    if (n->kind == T_IDENT && strcmp(n->text, "to") == 0) return peekn(p, 2)->kind == T_RBRACKET;
    return n->kind == T_IDENT || n->kind == T_TYPENAME || n->kind == K_THIS || n->kind == T_INT || n->kind == T_STRING;
}

static Expr *parse_postfix(Parser *p) {
    int first = p->pos;
    Expr *e = spanned(p, parse_primary(p), first);
    for (;; spanned(p, e, first)) {
        Loc loc = loc_here(p);
        if (at(p, T_LPAREN)) {
            p->pos++;
            Expr *c = mk_expr(E_CALL, e->loc);
            c->a = e;
            parse_args(p, c);
            e = c;
        } else if (is_ident(p, "with") && peekn(p, 1)->kind == T_LBRACE) {
            // `p with { x = 3, y = 4 }`: a copy of the struct with these fields changed
            p->pos += 2;
            Expr *u = mk_expr(E_STRUCT_LIT, loc);
            u->a = e;
            VEC(Expr *) vals = {0};
            VEC(const char *) names = {0};
            bool save = p->no_struct_lit;
            p->no_struct_lit = false;
            while (!at(p, T_RBRACE)) {
                Token *n = expect(p, T_IDENT, "as the name of a field to change");
                if (at(p, T_COLON))
                    perr(p, loc_here(p), "a field is changed with `=` after `with`: `%s with { %s = ... }`\nhelp: `name: value` is how a new value names its fields: `Point{x: 1, y: 2}`", e->kind == E_IDENT ? e->name : "p", n->text);
                expect(p, T_ASSIGN, "after the name of the field");
                vec_push(names, n->text);
                vec_push(vals, parse_expr(p));
                if (!accept(p, T_COMMA)) break;
            }
            expect(p, T_RBRACE, "to close the fields to change");
            p->no_struct_lit = save;
            u->names = names.data;
            u->vals = vals.data;
            u->nitems = vals.len;
            e = u;
        } else if (at(p, T_LBRACKET)) {
            int open = p->pos;
            p->pos++;
            bool save = p->no_struct_lit;
            p->no_struct_lit = false;
            Expr *lo = NULL, *hi = NULL;
            bool is_slice = false;
            if (at(p, T_DOTDOT)) {
                // `xs[..b]`, the earlier spelling of `xs[0 to b]`
                int dots = p->pos;
                p->pos++;
                is_slice = true;
                if (!at(p, T_RBRACKET)) hi = parse_expr(p);
                const char *xs = tok_text(p, first, open);
                psoft(p, p->toks[dots].loc, "a slice from the start is written `xs[0 to b]`, not `xs[..b]`\nhelp: write `%s`",
                      hi ? xfmt("%s[0 to %s]", xs, tok_text(p, dots + 1, p->pos)) : xs);
            } else if (at_from_slice(p)) {
                // `xs[from a]`: from `a` to the end
                p->pos++;
                is_slice = true;
                lo = parse_expr(p);
                if (lo->kind == E_RANGE && !lo->op) perr(p, lo->loc, "`xs[from a]` goes from `a` to the end, so it has no range in it\nhelp: a slice with an end is written `xs[a to b]`");
            } else {
                Expr *x = parse_expr(p);
                if (x->kind == E_RANGE && !x->op) {      // op marks a parenthesized range
                    if (x->c) perr(p, x->c->loc, "a slice has no step: `step` goes with a range in `for`\nhelp: take every other element with a loop: `[xs[i] for i in a to b step 2]`");
                    if (!x->b) {
                        // `xs[a..]` (or `xs[a to]`): a slice to the end is `xs[from a]`
                        int sep = open + 1;
                        while (sep < p->pos && (p->toks[sep].loc.line != x->loc.line || p->toks[sep].loc.col != x->loc.col)) sep++;
                        psoft(p, x->loc, "a slice to the end is written `xs[from a]`%s\nhelp: write `%s[from %s]`", p->toks[sep].kind == T_DOTDOT ? ", not `xs[a..]`" : "",
                              tok_text(p, first, open), tok_text(p, open + 1, sep));
                    }
                    is_slice = true;
                    lo = x->a;
                    hi = x->b;
                } else lo = x;
            }
            expect(p, T_RBRACKET, "to close the index");
            p->no_struct_lit = save;
            Expr *ix = mk_expr(is_slice ? E_SLICE : E_INDEX, loc);
            ix->a = e;
            ix->b = lo;
            ix->c = hi;
            ix->open_lo = is_slice && !lo;
            ix->open_hi = is_slice && !hi;
            e = ix;
        } else if (at(p, T_DOT)) {
            p->pos++;
            Token *n = cur(p);
            if (n->kind == T_INT) {
                p->pos++;
                Expr *f = mk_expr(E_TUPLE_FIELD, loc);
                f->a = e;
                f->ival = n->ival;
                e = f;
            } else if (n->kind == T_FLOAT && memchr(n->text, '.', (size_t)n->len) && !memchr(n->text, 'e', (size_t)n->len) && !memchr(n->text, 'E', (size_t)n->len)) {
                // `t.0.1` reaches the lexer as `t` `.` `0.1`: it is two tuple parts
                p->pos++;
                const char *dot = memchr(n->text, '.', (size_t)n->len);
                Expr *f1 = mk_expr(E_TUPLE_FIELD, loc);
                f1->a = e;
                f1->ival = strtoull(xstrndup(n->text, (size_t)(dot - n->text)), NULL, 10);
                Expr *f2 = mk_expr(E_TUPLE_FIELD, loc);
                f2->a = f1;
                f2->ival = strtoull(xstrndup(dot + 1, (size_t)(n->len - (dot + 1 - n->text))), NULL, 10);
                e = f2;
            } else if (n->kind == T_IDENT || n->kind == T_TYPENAME || (n->kind >= K_AS && n->kind <= K_F64)) {
                p->pos++;
                Expr *f = mk_expr(E_FIELD, n->loc);
                f->a = e;
                f->name = n->kind == T_IDENT || n->kind == T_TYPENAME ? n->text : intern(tok_name(n->kind));
                if (n->kind == T_TYPENAME) {
                    f->op = 1;       // capitalized member: a type or an enum case
                    if (at(p, T_LBRACE) && !p->no_struct_lit && e->kind == E_IDENT) {
                        TypeExpr *te = mk_te(TE_NAME, e->loc);
                        te->name = n->text;
                        te->qual = e->name;
                        e = parse_struct_lit(p, te, e->loc);
                        continue;
                    }
                } else if (at(p, T_LBRACKET) || at(p, T_LT)) {
                    call_targs(p, f);
                }
                e = f;
            } else {
                perr(p, n->loc, "expected a name after `.`");
            }
        } else break;
    }
    return e;
}

static Expr *parse_unary(Parser *p) {
    Token *t = cur(p);
    int first = p->pos;
    if (t->kind == T_MINUS || t->kind == T_BANG || t->kind == T_TILDE) {
        p->pos++;
        Expr *e = mk_expr(E_UNARY, t->loc);
        e->op = t->kind;
        e->a = parse_unary(p);
        return spanned(p, e, first);
    }
    if (t->kind == K_TRY) {
        p->pos++;
        Expr *e = mk_expr(E_TRY, t->loc);
        e->a = parse_unary(p);
        return spanned(p, e, first);
    }
    if (t->kind == K_SPAWN) {
        // `spawn f(a, b)`: the call that follows runs on a thread of its own
        p->pos++;
        Expr *e = mk_expr(E_SPAWN, t->loc);
        e->a = parse_unary(p);
        return spanned(p, e, first);
    }
    return parse_postfix(p);
}

// Binary levels from loosest (index 0) to tightest, for the purely left-associative operators.
static const Tok bin_levels[6][5] = {
    { T_PIPE, 0 },
    { T_CARET, 0 },
    { T_AMP, 0 },
    { T_SHL, T_SHR, 0 },
    { T_PLUS, T_MINUS, T_PLUSW, T_MINUSW, 0 },
    { T_STAR, T_SLASH, T_PERCENT, T_STARW, 0 },
};

static Expr *parse_bin(Parser *p, int level) {
    if (level == 6) return parse_unary(p);
    int first = p->pos;
    Expr *l = parse_bin(p, level + 1);
    for (;;) {
        Tok k = cur(p)->kind;
        bool hit = false;
        for (int i = 0; i < 5 && bin_levels[level][i]; i++) if (bin_levels[level][i] == k) hit = true;
        if (!hit) break;
        Loc loc = loc_here(p);
        p->pos++;
        Expr *r = parse_bin(p, level + 1);
        l = spanned(p, mk_binary(k, l, r, loc), first);
    }
    return l;
}

// A range: `a to b`, and `a to b step s`, which only `for` goes through (SPEC 4.8). `to` and
// `step` are words only here, after the start of a range and after its end, where no name can
// be. The earlier spellings `a..b` and `a..b by s` are read, and said how they are written now.
static Expr *parse_range(Parser *p) {
    int first = p->pos;
    Expr *l = parse_bin(p, 0);
    bool dots = at(p, T_DOTDOT);
    if (!dots && !is_ident(p, "to")) return l;
    int sep = p->pos;
    Loc loc = loc_here(p);
    p->pos++;
    Expr *e = mk_expr(E_RANGE, loc);
    e->a = l;
    if (at(p, T_RBRACKET)) return spanned(p, e, first);     // `xs[a..]`: the slice says what to write
    e->b = parse_bin(p, 0);
    int step = -1;
    if (is_ident(p, "step") || is_ident(p, "by")) {
        step = p->pos;
        p->pos++;
        e->c = parse_bin(p, 0);
    }
    bool by = step >= 0 && strcmp(p->toks[step].text, "by") == 0;
    if (dots || by) {
        const char *now = xfmt("%s to %s", tok_text(p, first, sep), tok_text(p, sep + 1, step >= 0 ? step : p->pos));
        if (step >= 0) now = xfmt("%s step %s", now, tok_text(p, step + 1, p->pos));
        if (dots && by) psoft(p, loc, "a range with a step is written `a to b step s`, not `a..b by s`\nhelp: write `%s`", now);
        else if (dots) psoft(p, loc, "a range is written `a to b`, not `a..b`\nhelp: write `%s`", now);
        else psoft(p, p->toks[step].loc, "the step of a range comes after `step`, not `by`: `a to b step s`\nhelp: write `%s`", now);
    }
    return spanned(p, e, first);
}

static bool is_cmp_tok(Tok k) {
    return k == T_EQ || k == T_NE || k == T_LT || k == T_LE || k == T_GT || k == T_GE || k == K_IN;
}

static Expr *parse_compare(Parser *p) {
    int start = p->pos;
    Expr *first = parse_range(p);
    if (at(p, K_IS)) {
        // `value is pattern`
        Loc loc = loc_here(p);
        p->pos++;
        Expr *e = mk_expr(E_IS, loc);
        e->a = first;
        e->pat = parse_pattern(p);
        VEC(Pat *) alts = {0};
        vec_push(alts, e->pat);
        while (accept(p, T_PIPE)) vec_push(alts, parse_pattern(p));
        e->alts = alts.data;
        e->nalts = alts.len;
        if (is_cmp_tok(cur(p)->kind) || at(p, K_IS))
            perr(p, loc_here(p), "a pattern test cannot be compared further\nhelp: put the test in parentheses, as in `(x is P) == b`");
        return spanned(p, e, start);
    }
    if (!is_cmp_tok(cur(p)->kind)) return first;
    VEC(Expr *) operands = {0};
    VEC(int) ops = {0};
    Loc loc = loc_here(p);
    vec_push(operands, first);
    while (is_cmp_tok(cur(p)->kind)) {
        vec_push(ops, (int)cur(p)->kind);
        p->pos++;
        vec_push(operands, parse_range(p));
    }
    if (at(p, K_IS)) perr(p, loc_here(p), "`is` tests one value against a pattern\nhelp: put the comparison in parentheses, as in `(a < b) is true`");
    if (ops.len == 1) return spanned(p, mk_binary(ops.data[0], operands.data[0], operands.data[1], loc), start);
    Expr *e = mk_expr(E_CMPCHAIN, loc);
    e->items = operands.data;
    e->nitems = operands.len;
    e->ops = ops.data;
    return spanned(p, e, start);
}

static Expr *parse_and(Parser *p) {
    int first = p->pos;
    Expr *l = parse_compare(p);
    while (at(p, T_ANDAND)) { Loc loc = loc_here(p); p->pos++; l = spanned(p, mk_binary(T_ANDAND, l, parse_compare(p), loc), first); }
    return l;
}

static Expr *parse_or(Parser *p) {
    int first = p->pos;
    Expr *l = parse_and(p);
    while (at(p, T_OROR)) { Loc loc = loc_here(p); p->pos++; l = spanned(p, mk_binary(T_OROR, l, parse_and(p), loc), first); }
    return l;
}

static Expr *parse_fallback(Parser *p) {
    int first = p->pos;
    Expr *l = parse_or(p);
    while (at(p, T_QQ)) { Loc loc = loc_here(p); p->pos++; l = spanned(p, mk_binary(T_QQ, l, parse_or(p), loc), first); }
    return l;
}

static Expr *parse_expr(Parser *p) {
    if (lambda_ahead(p)) return parse_lambda(p);
    int first = p->pos;
    Expr *c = parse_fallback(p);
    if (at(p, T_QUESTION)) {
        Loc loc = loc_here(p);
        p->pos++;
        Expr *e = mk_expr(E_COND, loc);
        e->a = c;
        e->b = parse_expr(p);
        expect(p, T_COLON, "in the `? :` expression");
        e->c = parse_expr(p);
        return spanned(p, e, first);
    }
    return c;
}

// An expression where `Name {` is not read as a struct literal (before a `{` body).
static Expr *parse_head_expr(Parser *p) {
    bool save = p->no_struct_lit;
    p->no_struct_lit = true;
    Expr *e = parse_expr(p);
    p->no_struct_lit = save;
    return e;
}

// ---------------------------------------------------------------- statements

static Stmt *mk_stmt(SKind k, Loc loc) {
    Stmt *s = xalloc(sizeof *s);
    s->kind = k;
    s->loc = loc;
    return s;
}

static bool is_assign_op(Tok k) { return k >= T_ASSIGN && k <= T_SHREQ; }

static bool is_target(Expr *e) {
    if (e->kind == E_TUPLE) {                  // `(a, b) = ...`: each part is a target
        for (int i = 0; i < e->nitems; i++) if (!is_target(e->items[i])) return false;
        return true;
    }
    return e->kind == E_IDENT || e->kind == E_FIELD || e->kind == E_INDEX || e->kind == E_TUPLE_FIELD;
}

static Stmt *parse_vardecl(Parser *p, bool need_semi) {
    Loc loc = loc_here(p);
    Stmt *s = mk_stmt(S_VARDECL, loc);
    if (accept(p, K_VAR)) {
        s->is_var = true;
        if (at(p, T_IDENT) && peekn(p, 1)->kind == T_ASSIGN) {
            s->name = cur(p)->text;
            s->loc = cur(p)->loc;
            p->pos++;
        } else if (at(p, T_IDENT) && peekn(p, 1)->kind == T_SEMI) {
            perr(p, loc, "`var` works out the type from a value, so `%s` needs one; or write the type instead of `var`", cur(p)->text);
        } else s->pat = parse_pattern(p);
        expect(p, T_ASSIGN, "in the declaration");
        s->init = parse_expr(p);
    } else {
        if (accept(p, K_FIXED)) s->is_fixed = true;
        if (s->is_fixed && at(p, T_IDENT) && peekn(p, 1)->kind == T_ASSIGN) {
            s->is_var = true;
            s->name = cur(p)->text;
            s->loc = cur(p)->loc;
            p->pos++;
            expect(p, T_ASSIGN, "in the declaration");
            s->init = parse_expr(p);
        } else {
            TypeExpr *t = try_decl_start(p);
            if (t) {
                s->texpr = t;
                s->name = cur(p)->text;
                s->loc = cur(p)->loc;
                p->pos++;
                if (accept(p, T_ASSIGN)) s->init = parse_expr(p);
            } else if (s->is_fixed) {
                s->is_var = true;
                s->pat = parse_pattern(p);
                expect(p, T_ASSIGN, "in the declaration");
                s->init = parse_expr(p);
            } else {
                perr(p, loc, "expected a declaration");
            }
        }
    }
    if (need_semi) expect(p, T_SEMI, "after the declaration");
    return s;
}

// Declaration, assignment, `x++`, or an expression used as a statement.
static Stmt *parse_simple(Parser *p, bool need_semi) {
    Loc loc = loc_here(p);
    if (at(p, K_VAR) || at(p, K_FIXED)) return parse_vardecl(p, need_semi);
    {
        int save = p->pos;
        TypeExpr *t = try_decl_start(p);
        p->pos = save;
        if (t) return parse_vardecl(p, need_semi);
    }
    Expr *e = parse_expr(p);
    Stmt *s;
    // `word name = ...;` on one line: the word was meant as a type
    if (e->kind == E_IDENT && at(p, T_IDENT) && cur(p)->loc.line == e->loc.line &&
        (peekn(p, 1)->kind == T_ASSIGN || peekn(p, 1)->kind == T_SEMI))
        perr(p, e->loc, "`%s` is not a type", e->name);
    if (is_assign_op(cur(p)->kind) || at(p, T_COMMA)) {
        VEC(Expr *) targets = {0}, values = {0};
        vec_push(targets, e);
        while (accept(p, T_COMMA)) vec_push(targets, parse_expr(p));
        if (!is_assign_op(cur(p)->kind)) perr(p, loc_here(p), "expected `=` after the list of targets");
        s = mk_stmt(S_ASSIGN, loc_here(p));
        s->op = cur(p)->kind;
        p->pos++;
        do { vec_push(values, parse_expr(p)); } while (accept(p, T_COMMA));
        for (int i = 0; i < targets.len; i++) {
            Expr *t = targets.data[i];
            if (t->kind == E_THIS && p->cur_fn && p->cur_fn->owner && p->cur_fn->owner->kind == D_ENUM)
                perr(p, t->loc, "a method of a datatype cannot change `this`\nnote: a datatype has no fields to change, and `this` itself cannot be assigned\nhelp: return the new value, and assign it where the method is called: `x = x.%s(...);`", p->cur_fn->name);
            if (!is_target(t)) perr(p, t->loc, "this cannot be assigned to");
        }
        if (targets.len != values.len)
            perr(p, s->loc, "%d target%s on the left but %d value%s on the right", targets.len, targets.len == 1 ? "" : "s", values.len, values.len == 1 ? "" : "s");
        if (targets.len > 1 && s->op != T_ASSIGN) perr(p, s->loc, "only `=` can assign several targets at once");
        for (int i = 0; i < targets.len; i++)
            if (targets.data[i]->kind == E_TUPLE && (s->op != T_ASSIGN || targets.len > 1))
                perr(p, targets.data[i]->loc, s->op != T_ASSIGN ? "only `=` can assign to a tuple of targets" : "a tuple of targets is assigned on its own: `(a, b) = (b, a + b);`");
        s->targets = targets.data;
        s->ntargets = targets.len;
        s->values = values.data;
        s->nvalues = values.len;
    } else if (at(p, T_INC) || at(p, T_DEC)) {
        if (!is_target(e)) perr(p, e->loc, "this cannot be changed with `%s`", tok_name(cur(p)->kind));
        s = mk_stmt(S_INCDEC, loc_here(p));
        s->op = cur(p)->kind;
        p->pos++;
        s->targets = xalloc(sizeof(Expr *));
        s->targets[0] = e;
        s->ntargets = 1;
    } else {
        s = mk_stmt(S_EXPR, loc);
        s->expr = e;
    }
    if (need_semi) expect(p, T_SEMI, "at the end of the statement");
    return s;
}

static void parse_loop_clauses(Parser *p, Stmt *s) {
    VEC(Expr *) inv = {0};
    for (;;) {
        if (accept(p, K_INVARIANT)) vec_push(inv, parse_head_expr(p));
        else if (at(p, K_DECREASES)) {
            Loc loc = loc_here(p);
            p->pos++;
            if (s->decreases) perr(p, loc, "a loop can have only one `decreases`");
            s->decreases = parse_head_expr(p);
        } else break;
    }
    s->invariants = inv.data;
    s->ninvariants = inv.len;
}


static void arm_item(Parser *p, void *arg) {
    ArmVec *arms = arg;
    Arm a = {0};
    a.loc = loc_here(p);
    VEC(Pat *) pats = {0};
    while (accept(p, T_PIPE)) vec_push(pats, parse_pattern(p));
    a.pats = pats.data;
    a.npats = pats.len;
    if (accept(p, K_IF)) {
        expect(p, T_LPAREN, "after `if` in the arm");
        a.guard = parse_expr(p);
        expect(p, T_RPAREN, "to close the arm's condition");
    }
    expect(p, T_ARROW, "after the pattern");
    a.body = parse_stmt(p);
    if (a.body->kind == S_VARDECL) perr(p, a.body->loc, "a declaration cannot be the whole arm; put it in `{ }`");
    vec_push(*arms, a);
}

// An arm of a `case` that gives a value: `| pattern [if (cond)] => value;`, or a statement
// that leaves instead of giving one (`return`, `check`, a `{ }` block).
static void value_arm_item(Parser *p, void *arg) {
    ArmVec *arms = arg;
    Arm a = {0};
    a.loc = loc_here(p);
    VEC(Pat *) pats = {0};
    while (accept(p, T_PIPE)) vec_push(pats, parse_pattern(p));
    a.pats = pats.data;
    a.npats = pats.len;
    if (accept(p, K_IF)) {
        expect(p, T_LPAREN, "after `if` in the arm");
        a.guard = parse_expr(p);
        expect(p, T_RPAREN, "to close the arm's condition");
    }
    expect(p, T_ARROW, "after the pattern");
    Tok k = cur(p)->kind;
    if (k == T_LBRACE || k == K_RETURN || k == K_TAIL || k == K_BREAK || k == K_CONTINUE || k == K_CHECK || k == K_ASSERT || k == K_GIVE) {
        a.body = parse_stmt(p);
    } else {
        // a `|` that starts a line and is followed by `=>` starts the next arm: the `;` before it is missing
        int stop = -1;
        for (int i = p->pos, depth = 0; i < p->ntoks; i++) {
            Tok k = p->toks[i].kind;
            if (k == T_EOF || (depth == 0 && (k == T_SEMI || k == T_RBRACE))) break;
            if (k == T_LPAREN || k == T_LBRACKET || k == T_LBRACE) depth++;
            else if (k == T_RPAREN || k == T_RBRACKET || k == T_RBRACE) depth--;
            else if (k == T_PIPE && depth == 0 && i > p->pos && p->toks[i].loc.line > p->toks[i - 1].loc.line) {
                for (int j = i + 1, d2 = 0; j < p->ntoks; j++) {
                    Tok kj = p->toks[j].kind;
                    if (kj == T_EOF || (d2 == 0 && (kj == T_SEMI || kj == T_RBRACE))) break;
                    if (kj == T_LPAREN || kj == T_LBRACKET || kj == T_LBRACE) d2++;
                    else if (kj == T_RPAREN || kj == T_RBRACKET || kj == T_RBRACE) d2--;
                    else if (kj == T_ARROW && d2 == 0) { stop = i; break; }
                }
                if (stop >= 0) break;
            }
        }
        if (p->masked) stop = -1;       // (one at a time: an error inside gives it back)
        if (stop >= 0) { p->toks[stop].kind = T_EOF; p->masked = stop + 1; p->mask_spec = p->spec; }
        a.value = parse_expr(p);
        if (stop >= 0) { p->toks[stop].kind = T_PIPE; p->masked = 0; }
        if (!at(p, T_RBRACE)) {
            if (at(p, T_PIPE) && cur(p)->loc.line == p->toks[p->pos - 1].loc.line) perr(p, loc_here(p), "expected `;` after the arm's value\nnote: in a `case` that gives a value, each arm ends with `;`\nhelp: if `|` is meant as bitwise or, end the arm with `;` after it");
            expect(p, T_SEMI, "after the arm's value");
        }
    }
    vec_push(*arms, a);
}

static Arm *parse_arms(Parser *p, int *n) {
    ArmVec arms = {0};
    while (at(p, T_PIPE)) guarded(p, 0, arm_item, &arms);
    *n = arms.len;
    return arms.data;
}

// A function or a type where a statement should be. If it is indented further than the
// function it is in, it was meant to be there: a function is a nested function (true is
// returned), a type cannot be there. Otherwise the `}` of what is before it is missing: the
// parser says so and goes on from here with the members of the type or the declarations of
// the file, so that the rest is read as what it is.
static bool misplaced_decl(Parser *p) {
    FuncDecl *f = p->cur_fn;
    if (p->spec > 0 || !f || !p->top_rec) return false;
    int save = p->pos;
    Token *name = NULL;
    bool is_type = false, is_test = false, generic = false;
    while (at(p, K_PRIVATE) || at(p, K_STRICT) || at(p, K_OVERRIDE)) p->pos++;
    if (is_ident(p, "test") && peekn(p, 1)->kind == T_STRING) {
        is_test = true;
        name = peekn(p, 1);
    } else if (is_type_keyword(cur(p)->kind) && peekn(p, 1)->kind == T_TYPENAME) {
        is_type = true;
        name = peekn(p, 1);
    } else if ((at(p, T_TYPENAME) || is_basic_type_tok(cur(p)->kind) || at(p, K_MAP) || at(p, K_SET) || at(p, K_SEQ) || at(p, T_LPAREN) || at_old_stream(p)) &&
               try_type(p) && at(p, T_IDENT) && (peekn(p, 1)->kind == T_LPAREN ||
                   (peekn(p, 1)->kind == T_LBRACKET && peekn(p, 2)->kind == T_TYPENAME && (peekn(p, 3)->kind == T_RBRACKET || peekn(p, 3)->kind == T_COMMA || peekn(p, 3)->kind == T_COLON)))) {
        Token *fn_name = cur(p);
        // `type name[T](`: a function with type parameters
        if (peekn(p, 1)->kind == T_LBRACKET) {
            generic = true;
            p->pos++;
            while (!at(p, T_RBRACKET) && !at(p, T_EOF)) p->pos++;
        }
        // `type name (...)` and then a body or a contract: a function
        int depth = 0, i = p->pos + 1;
        for (; i < p->ntoks; i++) {
            Tok k = p->toks[i].kind;
            if (k == T_LPAREN) depth++;
            else if (k == T_RPAREN) { if (--depth == 0) break; }
            else if (k == T_SEMI || k == T_LBRACE || k == T_RBRACE || k == T_EOF) break;
        }
        Tok after = i + 1 < p->ntoks && p->toks[i].kind == T_RPAREN ? p->toks[i + 1].kind : T_EOF;
        if (after == T_LBRACE || after == K_WHERE || after == K_REQUIRES || after == K_ENSURES || after == K_DECREASES) name = fn_name;
    }
    p->pos = save;
    if (!name) return false;
    const char *what = is_type ? "type" : f->owner ? "method" : "function";
    const char *in = f->is_ctor ? "constructor of" : f->owner ? "method" : "function";
    const char *fname = f->is_test ? xfmt("\"%s\"", f->test_name) : xfmt("`%s`", f->name);
    if (f->is_test) in = "test";
    if (is_test) {
        // a test is not a function: it has no backticks around its name
        const char *tname = xfmt("\"%.*s\"", name->len, name->text);
        if (cur(p)->loc.col > p->toks[p->item_start].loc.col)
            perr(p, cur(p)->loc, "the test %s is inside the %s %s\nhelp: write it at the top level of the file, after the end of %s",
                 tname, in, fname, fname);
        psoft(p, cur(p)->loc, "the test %s starts inside the %s %s\nhelp: a `}` is missing above this line: %s is not closed yet",
              tname, in, fname, fname);
        note_at(f->loc, "%s starts here", fname);
        p->resume = save;
        longjmp(*p->top_rec, 2);
    }
    if (cur(p)->loc.col > p->toks[p->item_start].loc.col) {
        if (generic) perr(p, name->loc, "a function declared in a block cannot have type placeholders\nhelp: declare `%s` outside %s", name->text, fname);
        if (!is_type) return true;
        perr(p, name->loc, "the type `%s` is declared inside the %s %s\nhelp: declare it outside %s: a function cannot hold a type",
             name->text, in, fname, fname);
    }
    psoft(p, name->loc, "the %s `%s` starts inside the %s %s\nhelp: a `}` is missing above this line: %s is not closed yet",
          what, name->text, in, fname, fname);
    note_at(f->loc, "%s starts here", fname);
    p->resume = save;
    longjmp(*(!is_type && p->member_rec ? p->member_rec : p->top_rec), 2);
}

typedef VEC(Stmt *) StmtVec;

static void parse_func_tail(Parser *p, FuncDecl *f, bool sig_only);
static FuncDecl *new_func(Parser *p, const char *name, Loc loc, TypeExpr *ret, TypeDecl *owner);

// `name(...)` followed by a body or a contract: a function written without its return type.
static bool untyped_func_ahead(Parser *p) {
    if (cur(p)->kind != T_IDENT || peekn(p, 1)->kind != T_LPAREN) return false;
    // a habit from another language, such as `elif (x < 0) {`, has its own message
    static const char *const habits[] = { "elif", "elsif", "elseif", "switch", "match", "foreach", NULL };
    for (int h = 0; habits[h]; h++)
        if (strcmp(cur(p)->text, habits[h]) == 0) return false;
    int depth = 0, i = p->pos + 1;
    bool in_default = false;    // after `=` in `name = value`, up to the next `,`
    for (; i < p->ntoks - 1; i++) {
        Tok k = p->toks[i].kind;
        if (k == T_LPAREN) depth++;
        else if (k == T_RPAREN && --depth == 0) break;
        else if (depth == 1 && k == T_COMMA) in_default = false;
        else if (depth == 1 && k == T_ASSIGN) in_default = true;
        // a parameter list holds types and names; an operator says it is an expression
        else if (depth == 1 && !in_default && ((k >= T_PLUS && k <= T_GE) || k == T_DOT || k == T_DOTDOT ||
                 k == T_INT || k == T_FLOAT || k == T_STRING || k == T_CHAR)) return false;
    }
    if (i >= p->ntoks - 1) return false;
    Tok n = p->toks[i + 1].kind;
    return n == T_LBRACE || n == K_REQUIRES || n == K_ENSURES || n == K_DECREASES || n == K_WHERE;
}

// A function declared in a block: `int twice(int x) { return 2 * x; }`.
static Stmt *parse_nested_func(Parser *p) {
    Loc start = loc_here(p);
    if (at(p, K_PRIVATE) || at(p, K_STRICT) || at(p, K_OVERRIDE))
        perr(p, start, "a function declared in a block cannot be `%s`\nhelp: leave it out: only the block can call this function", tok_name(cur(p)->kind));
    TypeExpr *t = parse_type(p);
    Token *name = cur(p);
    p->pos++;
    FuncDecl *f = new_func(p, name->text, name->loc, t, NULL);
    f->start = start;
    FuncDecl *outer = p->cur_fn;
    int quiet = p->quiet;
    parse_func_tail(p, f, false);
    p->cur_fn = outer;
    p->quiet = quiet;
    Stmt *s = mk_stmt(S_FUNC, name->loc);
    s->fn = f;
    return s;
}

static void block_item(Parser *p, void *arg) {
    StmtVec *v = arg;
    if (untyped_func_ahead(p))
        perr(p, loc_here(p), "a function declared in a block writes its types, as in `int %s(int x) { ... }`\nnote: it is called through its value, so its types are needed where it is declared\nhelp: or declare `%s` outside the function, where the types can be left out", cur(p)->text, cur(p)->text);
    Stmt *s = misplaced_decl(p) ? parse_nested_func(p) : parse_stmt(p);
    vec_push(*v, s);
}

// `yield x;` and `yield from xs;`, the earlier spelling of `give`: `yield` followed by a value
// that a name cannot be followed by. (`yield` is a name like any other now.)
static bool at_old_yield(Parser *p) {
    if (!is_ident(p, "yield")) return false;
    Tok n = peekn(p, 1)->kind;
    return n == T_IDENT || n == T_TYPENAME || n == T_INT || n == T_FLOAT || n == T_STRING || n == T_CHAR ||
           n == K_THIS || n == K_NONE || n == K_TRUE || n == K_FALSE;
}

// Whether a statement starts here that cannot be a declaration of the file or a member of a type.
static bool at_stmt(Parser *p) {
    Tok k = cur(p)->kind, n = peekn(p, 1)->kind;
    if (at_old_yield(p)) return true;
    if (at_old_stream(p)) return false;
    if (k == K_IF || k == K_ELSE || k == K_WHILE || k == K_FOR || k == K_RETURN || k == K_CASE || k == K_BREAK || k == K_CONTINUE ||
        k == K_PARALLEL || k == K_ASSERT || k == K_CHECK || k == K_GIVE || k == K_LOCK || k == K_TAIL || k == K_SPAWN) return true;
    if (k == K_THIS && n == T_DOT) return true;
    if (k != T_IDENT) return false;
    if (n == T_DOT) return peekn(p, 2)->kind != T_TYPENAME;        // `module.Type name` starts a declaration
    if (is_assign_op(n) || n == T_LBRACKET || n == T_INC || n == T_DEC) return true;
    if (n != T_LPAREN) return false;
    // `name(...)` is a call, unless a body follows: then it is a function without its type
    int depth = 0, i = p->pos + 1;
    for (; i < p->ntoks - 1; i++) {
        if (p->toks[i].kind == T_LPAREN) depth++;
        else if (p->toks[i].kind == T_RPAREN && --depth == 0) break;
    }
    if (i >= p->ntoks - 1) return true;
    Tok after = p->toks[i + 1].kind;
    return after != T_LBRACE && after != K_REQUIRES && after != K_ENSURES && after != K_DECREASES && after != K_WHERE;
}

// Statements where a declaration or a member should be. Says so once and reads them as
// statements. With a function before them (`after`), that function has one `}` too many, so
// the `}` they end at is the one that was meant to close it: reading goes on after it.
static void stray_stmts(Parser *p, bool after) {
    psoft(p, loc_here(p), after ? "a statement must be inside a function\nhelp: if this belongs to the function above it, that function has one `}` too many"
                                : "a statement must be inside a function\nhelp: a program starts in `main`: write `void main() { ... }` and put the statements in it");
    StmtVec v = {0};
    for (;;) {
        bool local = at_stmt(p) || at(p, K_VAR) || at(p, K_FIXED) || at(p, T_LBRACE);
        if (!local) {
            int save = p->pos;
            local = try_decl_start(p) != NULL;
            p->pos = save;
        }
        if (!local) break;
        guarded(p, 0, block_item, &v);
    }
    if (after) accept(p, T_RBRACE);
}

static Stmt *parse_block(Parser *p) {
    Loc loc = loc_here(p);
    expect(p, T_LBRACE, "to start the block");
    Stmt *b = mk_stmt(S_BLOCK, loc);
    StmtVec v = {0};
    while (!at(p, T_RBRACE)) {
        if (at(p, T_EOF)) perr(p, loc, "this `{` is never closed");
        guarded(p, 0, block_item, &v);
    }
    b->end_loc = loc_here(p);
    p->pos++;
    b->stmts = v.data;
    b->nstmts = v.len;
    return b;
}

static Stmt *parse_stmt(Parser *p) {
    Token *t = cur(p);
    Loc loc = t->loc;
    if (is_ident(p, "test") && peekn(p, 1)->kind == T_STRING)
        perr(p, loc, "a test cannot be inside a function\nhelp: write `test \"...\" { ... }` at the top level of the file");
    if (at_old_yield(p)) {
        int end = p->pos + 1, depth = 0;
        for (; end < p->ntoks; end++) {
            Tok k = p->toks[end].kind;
            if (k == T_LPAREN || k == T_LBRACKET) depth++;
            else if (k == T_RPAREN || k == T_RBRACKET) depth--;
            else if ((k == T_SEMI && depth == 0) || k == T_LBRACE || k == T_RBRACE || k == T_EOF) break;
        }
        if (p->toks[end].kind == T_SEMI)
            psoft(p, loc, "a generator hands back a value with `give`, not `yield`\nhelp: write `give %s;`", tok_text(p, p->pos + 1, end));
        else psoft(p, loc, "a generator hands back a value with `give`, not `yield`");
        t->kind = K_GIVE;               // and it is read as what it was meant to be
    }
    switch (t->kind) {
    case T_LBRACE: return parse_block(p);
    case T_SEMI: perr(p, loc, "an empty statement; remove the extra `;`");
    case K_IF: {
        p->pos++;
        Stmt *s = mk_stmt(S_IF, loc);
        expect(p, T_LPAREN, "after `if`");
        s->cond = parse_expr(p);
        expect(p, T_RPAREN, "to close the condition");
        if (!at(p, T_LBRACE)) perr(p, loc_here(p), "the body of `if` must be in `{ }`");
        s->then_s = parse_block(p);
        if (accept(p, K_ELSE)) {
            if (at(p, K_IF)) s->else_s = parse_stmt(p);
            else {
                if (!at(p, T_LBRACE)) perr(p, loc_here(p), "the body of `else` must be in `{ }`");
                s->else_s = parse_block(p);
            }
        }
        return s;
    }
    case K_WHILE: {
        p->pos++;
        Stmt *s = mk_stmt(S_WHILE, loc);
        expect(p, T_LPAREN, "after `while`");
        s->cond = parse_expr(p);
        expect(p, T_RPAREN, "to close the condition");
        parse_loop_clauses(p, s);
        if (!at(p, T_LBRACE)) perr(p, loc_here(p), "the body of `while` must be in `{ }`");
        s->body = parse_block(p);
        return s;
    }
    case K_PARALLEL:
        if (peekn(p, 1)->kind == T_LBRACE) {
            p->pos++;
            Stmt *s = mk_stmt(S_PARALLEL, loc);
            s->body = parse_block(p);
            return s;
        }
        if (peekn(p, 1)->kind != K_FOR) {
            if (peekn(p, 1)->kind == T_LBRACKET) return parse_simple(p, true);
            perr(p, loc, "`parallel` must be followed by `for`, a block in `{ }`, or a list comprehension");
        }
        p->pos++;
        // fall through
    case K_FOR: {
        bool is_parallel = t->kind == K_PARALLEL;
        p->pos++;
        bool is_ref = accept(p, K_REF);
        Stmt *s = NULL;
        if (!is_ref && at(p, T_LPAREN)) {
            Pat *q = try_pattern_in(p);
            if (!q) {
                if (is_parallel) perr(p, loc, "`parallel for` needs the `for x in xs` form");
                // C's classic form
                p->pos++;
                s = mk_stmt(S_FORC, loc);
                if (!at(p, T_SEMI)) s->init_s = parse_simple(p, false);
                expect(p, T_SEMI, "after the first part of `for`");
                if (!at(p, T_SEMI)) s->cond = parse_expr(p);
                expect(p, T_SEMI, "after the condition of `for`");
                if (!at(p, T_RPAREN)) s->step_s = parse_simple(p, false);
                expect(p, T_RPAREN, "to close `for (...)`");
                parse_loop_clauses(p, s);
                if (!at(p, T_LBRACE)) perr(p, loc_here(p), "the body of `for` must be in `{ }`");
                s->body = parse_block(p);
                return s;
            }
            s = mk_stmt(S_FORIN, loc);
            s->fv.pat = q;
            s->fv.loc = q->loc;
        } else {
            s = mk_stmt(S_FORIN, loc);
            s->fv = parse_forvars(p);
        }
        s->is_ref = is_ref;
        expect(p, K_IN, "in the `for` loop");
        s->iter = parse_head_expr(p);
        s->is_parallel = is_parallel;
        if (at(p, K_REDUCE)) {
            if (!is_parallel) perr(p, loc_here(p), "`reduce` belongs to `parallel for`");
            p->pos++;
            expect(p, T_LPAREN, "after `reduce`");
            VEC(ReduceVar) rv = {0};
            do {
                ReduceVar r = {0};
                r.loc = loc_here(p);
                r.name = expect(p, T_IDENT, "as the variable to combine")->text;
                expect(p, T_COLON, "after the variable's name");
                Token *o = cur(p);
                if (o->kind == T_PLUS || o->kind == T_STAR || o->kind == T_ANDAND || o->kind == T_OROR) r.op = o->kind;
                else if (o->kind == T_IDENT && strcmp(o->text, "min") == 0) r.op = RD_MIN;
                else if (o->kind == T_IDENT && strcmp(o->text, "max") == 0) r.op = RD_MAX;
                else perr(p, o->loc, "`reduce` can combine with `+`, `*`, `min`, `max`, `&&` or `||`");
                p->pos++;
                vec_push(rv, r);
            } while (accept(p, T_COMMA));
            expect(p, T_RPAREN, "to close `reduce (...)`");
            s->reduces = rv.data;
            s->nreduces = rv.len;
        }
        parse_loop_clauses(p, s);
        if (!at(p, T_LBRACE)) perr(p, loc_here(p), "the body of `for` must be in `{ }`");
        s->body = parse_block(p);
        return s;
    }
    case K_CASE: {
        p->pos++;
        Stmt *s = mk_stmt(S_CASE, loc);
        expect(p, T_LPAREN, "after `case`");
        s->scrut = parse_expr(p);
        expect(p, T_RPAREN, "to close `case (...)`");
        expect(p, T_LBRACE, "to start the arms");
        if (!at(p, T_PIPE)) perr(p, loc_here(p), "each arm of a `case` starts with `|`");
        s->arms = parse_arms(p, &s->narms);
        expect(p, T_RBRACE, "to close the `case`");
        return s;
    }
    case K_TAIL: case K_RETURN: {
        Stmt *s = mk_stmt(S_RETURN, loc);
        if (accept(p, K_TAIL)) {
            s->is_tail = true;
            if (!at(p, K_RETURN)) perr(p, loc_here(p), "expected `return` after `tail`");
        }
        p->pos++;
        if (!at(p, T_SEMI)) s->expr = parse_expr(p);
        expect(p, T_SEMI, "after `return`");
        return s;
    }
    case K_BREAK: p->pos++; expect(p, T_SEMI, "after `break`"); return mk_stmt(S_BREAK, loc);
    case K_CONTINUE: p->pos++; expect(p, T_SEMI, "after `continue`"); return mk_stmt(S_CONTINUE, loc);
    case K_ASSERT: case K_CHECK: {
        p->pos++;
        Stmt *s = mk_stmt(t->kind == K_ASSERT ? S_ASSERT : S_CHECK, loc);
        expect(p, T_LPAREN, t->kind == K_ASSERT ? "after `assert`" : "after `check`");
        s->cond = parse_expr(p);
        expect(p, T_RPAREN, "to close the condition");
        if (!p->spec) span_note(loc, loc, p->toks[p->pos - 1].loc);     // a message about it marks the word and its condition
        if (t->kind == K_CHECK && accept(p, K_ELSE)) s->msg = parse_expr(p);
        expect(p, T_SEMI, "at the end of the statement");
        return s;
    }
    case K_GIVE: {
        p->pos++;
        Stmt *s = mk_stmt(S_YIELD, loc);
        Tok after = peekn(p, 1)->kind;
        if (is_ident(p, "from") && (after == T_IDENT || after == T_TYPENAME || after == K_THIS || after == T_INT || after == T_STRING)) {
            // `give from xs;` is `for x in xs { give x; }`, with a name no program can write. (`from`
            // followed by a name cannot be a variable called `from`, so that one is still `give from;`.)
            p->pos++;
            Stmt *f = mk_stmt(S_FORIN, loc);
            f->iter = parse_expr(p);
            f->fv.v1 = intern("give from");
            f->fv.loc = f->iter->loc;
            s->loc = f->iter->loc;
            s->expr = mk_expr(E_IDENT, f->iter->loc);
            s->expr->name = f->fv.v1;
            f->body = mk_stmt(S_BLOCK, loc);
            f->body->stmts = xalloc(sizeof(Stmt *));
            f->body->stmts[0] = s;
            f->body->nstmts = 1;
            f->body->end_loc = loc_here(p);
            expect(p, T_SEMI, "after `give from` and the values it hands on");
            return f;
        }
        s->expr = parse_expr(p);
        expect(p, T_SEMI, "after `give`");
        return s;
    }
    case K_LOCK: {
        p->pos++;
        Stmt *s = mk_stmt(S_LOCK, loc);
        expect(p, T_LPAREN, "after `lock`");
        s->expr = parse_expr(p);
        expect(p, T_RPAREN, "to close `lock (...)`");
        expect(p, K_AS, "after `lock (...)`: write `lock (m) as name { ... }`");
        s->name = expect(p, T_IDENT, "as the name for the locked value")->text;
        if (!at(p, T_LBRACE)) perr(p, loc_here(p), "the body of `lock` must be in `{ }`");
        s->body = parse_block(p);
        return s;
    }
    case K_USING: {
        p->pos++;
        Stmt *s = mk_stmt(S_USING, loc);
        expect(p, T_LPAREN, "after `using`");
        VEC(Stmt *) decls = {0};
        do {
            bool decl = at(p, K_VAR) || at(p, K_FIXED);
            if (!decl) {
                int save = p->pos;
                decl = try_decl_start(p) != NULL;
                p->pos = save;
            }
            if (!decl)
                perr(p, loc_here(p), "`using` declares what it closes: write `using (File f = ...) { ... }`");
            Stmt *d = parse_vardecl(p, false);
            if (d->pat) perr(p, d->loc, "`using` declares one name for each thing it closes, not a pattern");
            if (!d->init) perr(p, d->loc, "`%s` needs a value here: `using` closes what it is given", d->name);
            vec_push(decls, d);
        } while (accept(p, T_COMMA));
        expect(p, T_RPAREN, "to close `using (...)`");
        if (!at(p, T_LBRACE)) perr(p, loc_here(p), "the body of `using` must be in `{ }`");
        s->stmts = decls.data;
        s->nstmts = decls.len;
        s->body = parse_block(p);
        return s;
    }
    case K_ELSE:
        perr(p, loc, "`else` without a matching `if`");
    default:
        return parse_simple(p, true);
    }
}

// ---------------------------------------------------------------- declarations

static TParam *parse_tparams(Parser *p, int *n) {
    VEC(TParam) v = {0};
    expect(p, T_LBRACKET, "to start the type placeholders");
    do {
        TParam tp = {0};
        Token *t = cur(p);
        if (t->kind != T_TYPENAME) perr(p, t->loc, "a type placeholder must start with a capital letter");
        p->pos++;
        tp.name = t->text;
        tp.loc = t->loc;
        if (at(p, T_COLON))
            perr(p, loc_here(p), "a placeholder does not say what its type must have\nnote: each use is checked with the type it is given\nhelp: remove `: ...`");
        vec_push(v, tp);
    } while (accept(p, T_COMMA));
    expect(p, T_RBRACKET, "to close the type placeholders");
    *n = v.len;
    return v.data;
}

static Param *parse_params(Parser *p, int *n) {
    VEC(Param) v = {0};
    expect(p, T_LPAREN, "to start the parameters");
    while (!at(p, T_RPAREN)) {
        Param pa = {0};
        pa.is_ref = accept(p, K_REF);
        Tok after = peekn(p, 1)->kind;
        bool bare = at(p, T_IDENT) && (after == T_COMMA || after == T_RPAREN || after == T_ASSIGN);
        pa.type = bare ? NULL : parse_type(p);      // NULL: left out, worked out at each call
        Token *name = cur(p);
        if (name->kind == T_TYPENAME) perr(p, name->loc, "the parameter name `%s` must start with a lowercase letter", name->text);
        expect(p, T_IDENT, "as the parameter's name");
        pa.name = name->text;
        pa.loc = name->loc;
        if (accept(p, T_ASSIGN)) pa.def = parse_expr(p);
        vec_push(v, pa);
        if (!accept(p, T_COMMA)) break;
    }
    expect(p, T_RPAREN, "to close the parameters");
    *n = v.len;
    return v.data;
}

static void parse_func_tail(Parser *p, FuncDecl *f, bool sig_only) {
    f->params = parse_params(p, &f->nparams);
    if (at(p, K_WHERE))
        perr(p, loc_here(p), "a function does not say what its types must have: `where` after the parameters is not part of the language\n"
                             "note: each call works out the types, and the body is checked with them\n"
                             "help: remove `where ...`; leave out the types it was about, as in `largest(xs)`");
    VEC(Expr *) req = {0}, ens = {0};
    for (;;) {
        if (accept(p, K_REQUIRES)) vec_push(req, parse_head_expr(p));
        else if (accept(p, K_ENSURES)) vec_push(ens, parse_head_expr(p));
        else if (at(p, K_DECREASES)) {
            Loc loc = loc_here(p);
            p->pos++;
            if (f->decreases) perr(p, loc, "a function can have only one `decreases`");
            f->decreases = parse_head_expr(p);
        }
        else if (at(p, K_WHERE)) perr(p, loc_here(p), "`where` comes right after the parameters, before `requires`, `ensures` and `decreases`");
        else break;
    }
    f->requires = req.data;
    f->nrequires = req.len;
    f->ensures = ens.data;
    f->nensures = ens.len;
    f->sig_end = loc_here(p);
    if (sig_only && at(p, T_SEMI)) {
        // a method without a body: each class that extends this one and can be made writes it
        if (!f->owner || f->owner->kind != D_CLASS)
            perr(p, loc_here(p), "only a method of a class can be declared without a body\nhelp: give `%s` a body; for a method that each kind of value writes in its own way, use a class with `%s` declared this way and classes that extend it", f->name, f->name);
        if (f->is_private) perr(p, f->loc, "a method without a body cannot be `private`: the classes that extend this one must write it");
        if (f->nrequires || f->nensures || f->decreases) perr(p, f->loc, "a method without a body cannot have contracts\nnote: the methods that the extending classes write have their own");
        f->is_abstract = true;
        p->pos++;
        return;
    }
    if (!at(p, T_LBRACE)) perr(p, loc_here(p), "expected `{` to start the body of `%s`", f->name);
    p->cur_fn = f;
    if (peekn(p, 1)->kind == T_PIPE) {
        p->pos++;
        f->arms = parse_arms(p, &f->narms);
        f->end_loc = loc_here(p);
        expect(p, T_RBRACE, "to close the function");
    } else {
        f->body = parse_block(p);
        f->end_loc = f->body->end_loc;
    }
    p->cur_fn = NULL;
    p->quiet = 0;
}

static FuncDecl *new_func(Parser *p, const char *name, Loc loc, TypeExpr *ret, TypeDecl *owner) {
    FuncDecl *f = xalloc(sizeof *f);
    f->name = name;
    f->loc = loc;
    f->ret = ret;
    f->owner = owner;
    f->module = p->mod;
    f->is_lib = p->mod->is_lib;
    return f;
}

// The members of a type as they are read.
typedef struct {
    TypeDecl *d;
    VEC(FieldDecl) fields;
    VEC(FuncDecl *) methods, ctors;
    VEC(Expr *) invs;
} Members;

// In an enum: a case starts here, not a method (whose return type may also be a capitalized name).
static bool enum_case_ahead(Token *t) {
    if (t->kind != T_TYPENAME) return false;
    Tok n = t[1].kind;
    return n != T_IDENT && n != T_LT && n != T_LBRACKET && n != T_QUESTION && n != T_DOT;
}

// One member of a type: a field, a method, a constructor or an invariant.
static void member_item(Parser *p, void *arg) {
    Members *ms = arg;
    TypeDecl *d = ms->d;
    Loc loc = loc_here(p);
    const char *doc = cur(p)->doc;
    if (is_ident(p, "test") && peekn(p, 1)->kind == T_STRING)
        perr(p, loc, "a test cannot be inside a type\nhelp: write `test \"...\" { ... }` at the top level of the file, after the type");
    Token *tk = peekn(p, at(p, K_PRIVATE) ? 1 : 0);
    if (is_type_keyword(tk->kind) && tk[1].kind == T_TYPENAME && p->top_rec && p->spec == 0) {
        // a type where a member should be: the `}` of this one is missing
        psoft(p, tk[1].loc, "the type `%s` starts inside the type `%s`\nhelp: a `}` is missing above this line: `%s` is not closed yet",
              tk[1].text, d->name, d->name);
        note_at(d->loc, "`%s` starts here", d->name);
        p->resume = p->pos;
        longjmp(*p->top_rec, 2);
    }
    if (d->kind == D_ENUM && enum_case_ahead(tk))
        perr(p, loc, "the cases of a datatype come before its methods\nhelp: move `%s` up to the other cases", tk->text);
    if (at_stmt(p)) { stray_stmts(p, ms->methods.len + ms->ctors.len > 0); return; }
    if (at(p, K_INVARIANT)) {
        if (d->kind != D_CLASS) perr(p, loc, "only a class can have an `invariant`");
        p->pos++;
        vec_push(ms->invs, parse_expr(p));
        expect(p, T_SEMI, "after the invariant");
        return;
    }
    bool is_private = false, is_fixed = false, is_weak = false, is_override = false, is_strict = false;
    for (;;) {
        if (accept(p, K_PRIVATE)) is_private = true;
        else if (accept(p, K_FIXED)) is_fixed = true;
        else if (accept(p, K_WEAK)) is_weak = true;
        else if (accept(p, K_OVERRIDE)) is_override = true;
        else if (accept(p, K_STRICT)) is_strict = true;
        else break;
    }
    if (d->kind == D_CLASS && at(p, T_TYPENAME) && cur(p)->text == d->name && peekn(p, 1)->kind == T_LPAREN) {
        FuncDecl *f = new_func(p, d->name, loc, NULL, d);
        p->pos++;
        f->is_ctor = true;
        f->is_private = is_private;
        f->doc = doc;
        f->start = loc;
        parse_func_tail(p, f, false);
        if (f->arms) perr(p, f->loc, "a constructor cannot be written by cases");
        vec_push(ms->ctors, f);
        return;
    }
    old_function_ahead(p);
    TypeExpr *t = parse_type(p);
    Token *name = cur(p);
    if (name->kind == T_TYPENAME && d->kind == D_ENUM)
        for (int i = 0; i < d->ncases; i++)
            if (d->cases[i].name == name->text)
                perr(p, name->loc, "the method `%s` has the name of a case of `%s`\nnote: a case is written with a capital letter and a method with a lowercase one, so the two never share a name\nhelp: give the method a lowercase name", name->text, d->name);
    if (name->kind == T_TYPENAME) perr(p, name->loc, "the name `%s` must start with a lowercase letter", name->text);
    const char *member = name->text;
    if ((name->kind == K_SET || name->kind == K_MAP) && peekn(p, 1)->kind == T_LPAREN) {
        // `void set(K key, V value)`, which `x[key] = value` calls, and `map(f)`, as lists have it: the methods
        // that may have the name of a reserved word
        member = intern(name->kind == K_SET ? "set" : "map");
        p->pos++;
    } else expect(p, T_IDENT, "as the member's name");
    if (at(p, T_LPAREN) || at(p, T_LBRACKET) || at(p, T_LT)) {
        FuncDecl *f = new_func(p, member, name->loc, t, d);
        f->is_private = is_private;
        f->is_override = is_override;
        f->is_strict = is_strict;
        f->doc = doc;
        f->start = loc;
        if (is_fixed || is_weak) perr(p, loc, "a method cannot be `%s`", is_fixed ? "fixed" : "weak");
        if (at(p, T_LBRACKET)) { f->tparams = parse_tparams(p, &f->ntparams); f->listed = true; }
        else if (at(p, T_LT)) old_function_skip(p);
        parse_func_tail(p, f, true);
        vec_push(ms->methods, f);
    } else {
        if (d->kind == D_ENUM) perr(p, name->loc, "a datatype cannot have fields\nnote: the data of a datatype is carried by its cases\nhelp: give the cases the data, as in `Circle(float r)`");
        if (is_override || is_strict) perr(p, loc, "a field cannot be `%s`", is_override ? "override" : "strict");
        FieldDecl fd = { name->text, t, NULL, name->loc, is_private, is_fixed, is_weak, doc, loc, loc };
        if (accept(p, T_ASSIGN)) fd.def = parse_expr(p);
        fd.sig_end = loc_here(p);
        expect(p, T_SEMI, "after the field");
        vec_push(ms->fields, fd);
    }
}

static void parse_members(Parser *p, TypeDecl *d) {
    Members ms = { d, {0}, {0}, {0}, {0} };
    expect(p, T_LBRACE, "to start the body");
    while (!at(p, T_RBRACE)) {
        if (at(p, T_EOF)) perr(p, d->loc, "`%s` is never closed with `}`", d->name);
        guarded(p, 1, member_item, &ms);
    }
    p->pos++;
    accept(p, T_SEMI);
    d->fields = ms.fields.data;
    d->nfields = ms.fields.len;
    d->methods = ms.methods.data;
    d->nmethods = ms.methods.len;
    d->ctors = ms.ctors.data;
    d->nctors = ms.ctors.len;
    d->invariants = ms.invs.data;
    d->ninvariants = ms.invs.len;
}

// `type Name[T] = T where condition;`: another name for a type, perhaps with a condition on `value`.
static TypeDecl *parse_alias(Parser *p, bool is_private) {
    p->pos++;
    TypeDecl *d = xalloc(sizeof *d);
    d->kind = D_ALIAS;
    d->is_private = is_private;
    d->module = p->mod;
    Token *name = cur(p);
    p->pos++;
    d->name = name->text;
    d->loc = name->loc;
    if (at(p, T_LBRACKET)) d->tparams = parse_tparams(p, &d->ntparams);
    if (!at(p, T_ASSIGN)) perr(p, loc_here(p), "expected `=` after `type %s`\nhelp: a type is named as in `type Meters = float;` or `type Index = int where value >= 0;`", d->name);
    p->pos++;
    d->alias_of = parse_type(p);
    if (accept(p, K_WHERE)) {
        d->cond_start = loc_here(p);
        d->cond = parse_expr(p);
        d->cond_end = loc_here(p);
    }
    d->sig_end = loc_here(p);       // `csafe doc` shows the whole declaration, condition and all
    expect(p, T_SEMI, xfmt("after the type `%s`", d->name));
    return d;
}

static TypeDecl *parse_typedecl(Parser *p, bool is_private) {
    Token *kw = cur(p);
    p->pos++;
    TypeDecl *d = xalloc(sizeof *d);
    d->kind = kw->kind == K_STRUCT ? D_STRUCT : kw->kind == K_CLASS ? D_CLASS : D_ENUM;
    d->is_private = is_private;
    d->module = p->mod;
    Token *name = cur(p);
    if (name->kind == T_IDENT) perr(p, name->loc, "the type name `%s` must start with a capital letter", name->text);
    if (name->kind != T_TYPENAME) perr(p, name->loc, "expected a name after `%s`", tok_name(kw->kind));
    p->pos++;
    d->name = name->text;
    d->loc = name->loc;
    if (at(p, T_LBRACKET)) d->tparams = parse_tparams(p, &d->ntparams);
    else if (at(p, T_LT)) old_generics(p, true);
    if (accept(p, T_COLON)) {
        VEC(TypeExpr *) v = {0};
        do { vec_push(v, parse_type(p)); } while (accept(p, T_COMMA));
        d->supers = v.data;
        d->nsupers = v.len;
    }
    d->sig_end = loc_here(p);
    if (d->kind == D_ENUM) {
        VEC(CaseDecl) cases = {0};
        expect(p, T_LBRACE, "to start the cases");
        while (!at(p, T_RBRACE)) {
            Token *c = cur(p);
            // a method after the cases: it starts with its return type
            if (cases.len && !enum_case_ahead(c) && !(c->kind == T_IDENT && c[1].kind != T_DOT)) break;
            if (c->kind == T_IDENT) perr(p, c->loc, "the case name `%s` must start with a capital letter", c->text);
            if (c->kind != T_TYPENAME) perr(p, c->loc, "expected a case name");
            p->pos++;
            CaseDecl cd = { c->text, c->loc, NULL, 0 };
            if (accept(p, T_LPAREN)) {
                VEC(FieldDecl) fs = {0};
                while (!at(p, T_RPAREN)) {
                    FieldDecl fd = {0};
                    fd.type = parse_type(p);
                    Token *fn = expect(p, T_IDENT, "as the name of this piece of the case's data");
                    fd.name = fn->text;
                    fd.loc = fn->loc;
                    vec_push(fs, fd);
                    if (!accept(p, T_COMMA)) break;
                }
                expect(p, T_RPAREN, "to close the case's data");
                cd.fields = fs.data;
                cd.nfields = fs.len;
            }
            vec_push(cases, cd);
            if (!accept(p, T_COMMA)) break;
        }
        d->cases = cases.data;
        d->ncases = cases.len;
        if (cases.len == 0) perr(p, d->loc, "a datatype needs at least one case");
        bool has_methods = !at(p, T_RBRACE);
        if (has_methods) {
            // methods follow the cases, as in a struct
            d->sig_end = loc_here(p);                   // an enum is shown with its cases; its methods are listed after it
            Members ms = { d, {0}, {0}, {0}, {0} };
            while (!at(p, T_RBRACE)) {
                if (at(p, T_EOF)) perr(p, d->loc, "`%s` is never closed with `}`", d->name);
                guarded(p, 1, member_item, &ms);
            }
            d->methods = ms.methods.data;
            d->nmethods = ms.methods.len;
        }
        expect(p, T_RBRACE, "to close the datatype");
        if (!has_methods) {                             // an enum is shown with its cases
            d->sig_end = p->toks[p->pos - 1].loc;
            d->sig_end.col++;
        }
        accept(p, T_SEMI);
    } else {
        parse_members(p, d);
    }
    p->quiet = 0;
    return d;
}

// The text of a foreign type, put back together from its tokens.
static const char *raw_tokens_until_semi(Parser *p) {
    SB sb = {0};
    bool prev_word = false;
    if (at(p, T_STRING) && peekn(p, 1)->kind == T_SEMI) {
        Token *t = cur(p);
        p->pos++;
        return xfmt("%.*s", t->len, t->text);
    }
    while (!at(p, T_SEMI)) {
        Token *t = cur(p);
        if (t->kind == T_EOF) perr(p, t->loc, "expected `;` after the foreign type");
        bool word = t->kind == T_IDENT || t->kind == T_TYPENAME || t->kind == T_INT || (t->kind >= K_AS && t->kind <= K_F64);
        if (word && prev_word) sb_putc(&sb, ' ');
        if (t->kind == T_IDENT || t->kind == T_TYPENAME) sb_puts(&sb, t->text);
        else if (t->kind == T_INT) sb_printf(&sb, "%.*s", t->len, t->text);
        else sb_puts(&sb, tok_name(t->kind));
        prev_word = word;
        p->pos++;
    }
    if (sb.len == 0) perr(p, loc_here(p), "expected the foreign type after `=`");
    return intern(sb_str(&sb));
}

// import c "header.h" link "lib" { declarations }      and the same with `cpp`
static void parse_foreign_block(Parser *p, ImportDecl *im) {
    im->foreign = is_ident(p, "c") ? FOREIGN_C : FOREIGN_CPP;
    p->pos++;
    VEC(const char *) headers = {0}, links = {0};
    do {
        Token *t = expect(p, T_STRING, "as the header to include");
        vec_push(headers, xfmt("%.*s", t->len, t->text));
    } while (accept(p, T_COMMA));
    if (is_ident(p, "link")) {
        p->pos++;
        do {
            Token *t = expect(p, T_STRING, "as the library to link");
            vec_push(links, xfmt("%.*s", t->len, t->text));
        } while (accept(p, T_COMMA));
    }
    im->headers = headers.data;
    im->nheaders = headers.len;
    im->links = links.data;
    im->nlinks = links.len;
    VEC(ForeignType) types = {0};
    VEC(FuncDecl *) funcs = {0};
    expect(p, T_LBRACE, "to start the foreign declarations");
    while (!at(p, T_RBRACE)) {
        if (is_ident(p, "type") && peekn(p, 1)->kind == T_TYPENAME) {
            ForeignType ft = {0};
            p->pos++;
            ft.loc = loc_here(p);
            ft.name = cur(p)->text;
            p->pos++;
            expect(p, T_ASSIGN, "after the type's name: write `type Name = foreign type;`");
            ft.raw = raw_tokens_until_semi(p);
            expect(p, T_SEMI, "after the foreign type");
            vec_push(types, ft);
            continue;
        }
        TypeExpr *ret = parse_type(p);
        const char *recv = NULL;
        if (at(p, T_TYPENAME) && peekn(p, 1)->kind == T_DOT) {
            recv = cur(p)->text;
            p->pos += 2;
        }
        Token *name = cur(p);
        if (name->kind != T_IDENT && !(recv && name->kind >= K_AS && name->kind <= K_F64))
            perr(p, name->loc, "expected the name of a foreign function, but found %s", found_text(name));
        p->pos++;
        FuncDecl *f = new_func(p, name->kind == T_IDENT ? name->text : intern(tok_name(name->kind)), name->loc, ret, NULL);
        f->foreign = im->foreign;
        f->recv_type = recv;
        f->params = parse_params(p, &f->nparams);
        VEC(Expr *) req = {0}, ens = {0};
        for (;;) {
            if (accept(p, K_REQUIRES)) vec_push(req, parse_head_expr(p));
            else if (accept(p, K_ENSURES)) vec_push(ens, parse_head_expr(p));
            else break;
        }
        f->requires = req.data;
        f->nrequires = req.len;
        f->ensures = ens.data;
        f->nensures = ens.len;
        if (accept(p, T_ASSIGN)) {
            Token *t = expect(p, T_STRING, "as the foreign expression to use for this call");
            f->tmpl = xfmt("%.*s", t->len, t->text);
        }
        f->is_sig = true;
        f->end_loc = loc_here(p);
        expect(p, T_SEMI, "after the foreign declaration");
        vec_push(funcs, f);
    }
    expect(p, T_RBRACE, "to close the foreign declarations");
    accept(p, T_SEMI);
    im->ftypes = types.data;
    im->nftypes = types.len;
    im->ffuncs = funcs.data;
    im->nffuncs = funcs.len;
}

typedef VEC(ImportDecl) ImportVec;
static void parse_import(Parser *p, Module *m, ImportVec *out) {
    (void)m;
    ImportDecl im = {0};
    im.loc = loc_here(p);
    p->pos++;
    if (is_ident(p, "python") && peekn(p, 1)->kind == T_IDENT) {
        p->pos++;
        im.foreign = FOREIGN_PYTHON;
        VEC(const char *) path = {0};
        do {
            Token *t = expect(p, T_IDENT, "as a Python module name");
            vec_push(path, t->text);
        } while (accept(p, T_DOT));
        im.path = path.data;
        im.npath = path.len;
        im.alias = path.data[path.len - 1];
        if (accept(p, K_AS)) im.alias = expect(p, T_IDENT, "after `as`")->text;
        expect(p, T_SEMI, "after the import");
        vec_push(*out, im);
        return;
    }
    if ((is_ident(p, "c") || is_ident(p, "cpp")) && peekn(p, 1)->kind == T_STRING) {
        parse_foreign_block(p, &im);
        vec_push(*out, im);
        return;
    }
    bool names_form = (at(p, T_IDENT) || at(p, T_TYPENAME)) &&
                      (peekn(p, 1)->kind == T_COMMA || (peekn(p, 1)->kind == T_IDENT && strcmp(peekn(p, 1)->text, "from") == 0));
    if (names_form) {
        VEC(const char *) names = {0};
        do {
            if (!at(p, T_IDENT) && !at(p, T_TYPENAME)) perr(p, loc_here(p), "expected a name to import");
            vec_push(names, cur(p)->text);
            p->pos++;
        } while (accept(p, T_COMMA));
        if (!is_ident(p, "from")) perr(p, loc_here(p), "expected `from` after the names to import");
        p->pos++;
        im.names = names.data;
        im.nnames = names.len;
    }
    VEC(const char *) path = {0};
    do {
        Token *t = expect(p, T_IDENT, "as a module name");
        vec_push(path, t->text);
    } while (accept(p, T_DOT));
    im.path = path.data;
    im.npath = path.len;
    if (!names_form && accept(p, K_AS)) im.alias = expect(p, T_IDENT, "after `as`")->text;
    expect(p, T_SEMI, "after the import");
    vec_push(*out, im);
}

// The declarations of a file as they are read.
typedef struct {
    Module *m;
    ImportVec imports;
    VEC(FuncDecl *) funcs;
    VEC(TypeDecl *) types;
    VEC(GlobalDecl *) globals;
    VEC(FuncDecl *) tests;
} Tops;

// How an input of a test is made, as CSafe text, or NULL for a type that cannot be made up.
static const char *input_maker(TypeExpr *t) {
    if (t->kind == TE_LIST) {
        const char *e = input_maker(t->elem);
        return e ? xfmt("[%s for _ in 0 to __test.length()]", e) : NULL;
    }
    if (t->kind != TE_NAME) return NULL;
    switch (t->tok) {
    case K_INT: return "__test.whole()";
    case K_BOOL: return "__test.truth()";
    case K_FLOAT: return "__test.decimal()";
    case K_CHAR: return "__test.character()";
    case K_STRING: return "__test.text()";
    default: return NULL;
    }
}

static const char *type_text(TypeExpr *t) {
    if (t->kind == TE_LIST) return xfmt("%s[]", type_text(t->elem));
    return tok_name(t->tok);
}

// The statements that start a test with inputs: each input is made up, then shown, so that a
// failed run shows the input it failed with. They are read as if written in the test.
static Stmt *test_inputs(Parser *p, Tops *tops, FuncDecl *f) {
    SB b = {0};
    sb_puts(&b, "{ __test.start();\n");
    for (int i = 0; i < f->ninputs; i++) {
        Param *pa = &f->inputs[i];
        if (pa->is_ref) perr(p, pa->loc, "an input of a test cannot be `ref`");
        if (pa->def) perr(p, pa->loc, "an input of a test cannot have a default value: it is made up for each run");
        const char *mk = input_maker(pa->type);
        if (!mk) perr(p, pa->type->loc, "a test cannot make up inputs of this type\nhelp: a test can be given `int`, `bool`, `float`, `char` and `string`, and lists of them");
        sb_printf(&b, "fixed %s %s = %s;\n", type_text(pa->type), pa->name, mk);
    }
    for (int i = 0; i < f->ninputs; i++) {
        Param *pa = &f->inputs[i];
        // text and characters are shown in quotes, as they are inside a list
        const char *q = pa->type->kind != TE_NAME ? "" : pa->type->tok == K_STRING ? "\\\"" : pa->type->tok == K_CHAR ? "'" : "";
        sb_printf(&b, "print(\"input: %s = %s{%s}%s\");\n", pa->name, q, pa->name, q);
    }
    sb_puts(&b, "}");
    const char *text = sb_str(&b);
    int file = src_add(xfmt("%s (the inputs of test \"%s\")", src_path(p->mod->file), f->test_name), text);
    TokenList sub = lex(file, text, strlen(text), 1, 1);
    Parser sp_ = { sub.data, sub.len, 0, p->spec, p->spec_jmp, false, p->mod, p->rec, p->member_rec, p->top_rec, p->quiet };
    sp_.cur_fn = f;
    Stmt *s = parse_block(&sp_);
    // the module the inputs come from, once per file
    bool have = false;
    for (int i = 0; i < tops->imports.len; i++) if (tops->imports.data[i].lib_only) have = true;
    if (!have) {
        ImportDecl im = {0};
        im.loc = f->loc;
        im.path = xalloc(sizeof(const char *));
        im.path[0] = intern("test_inputs");
        im.npath = 1;
        im.alias = intern("__test");
        im.lib_only = true;
        vec_push(tops->imports, im);
    }
    return s;
}

// `test "name" [stops ["text"]] { ... }`, or `test "name" for (inputs) { ... }`: a function with
// no name that `csafe test` runs.
static void parse_test(Parser *p, Tops *tops, Loc loc) {
    p->pos++;
    Token *nt = cur(p);
    if (nt->kind != T_STRING) {
        if ((nt->kind == T_IDENT || nt->kind == T_TYPENAME) && (peekn(p, 1)->kind == T_LBRACE || peekn(p, 1)->kind == T_IDENT))
            perr(p, nt->loc, "the name of a test is written as text\nhelp: write `test \"%s\" { ... }`", nt->text);
        perr(p, nt->loc, "expected the name of the test, as text, after `test`");
    }
    p->pos++;
    int len = 0;
    const char *name = plain_string(p, nt, &len);
    if (len == 0) perr(p, nt->loc, "a test needs a name: `test \"what it shows\" { ... }`");
    if ((int)strlen(name) != len || strchr(name, '\n')) perr(p, nt->loc, "the name of a test must be on one line");
    for (int i = 0; i < tops->tests.len; i++)
        if (strcmp(tops->tests.data[i]->test_name, name) == 0) {
            psoft(p, nt->loc, "there is already a test named \"%s\" in this file\nhelp: give each test its own name: it is how `csafe test` reports it and picks it out", name);
            note_at(tops->tests.data[i]->loc, "the first test named \"%s\" is here", name);
            break;
        }
    FuncDecl *f = new_func(p, intern(xfmt("test \"%s\"", name)), nt->loc, NULL, NULL);
    f->ret = mk_te(TE_NAME, loc);
    f->ret->tok = K_VOID;
    f->is_test = true;
    f->test_name = name;
    f->is_private = true;
    f->start = loc;
    if (is_ident(p, "stops")) {
        p->pos++;
        f->test_stops = true;
        if (at(p, T_STRING)) {
            Token *st = cur(p);
            p->pos++;
            int sl = 0;
            f->test_stop_text = plain_string(p, st, &sl);
            if (sl == 0) perr(p, st->loc, "the text after `stops` is empty: leave it out to accept any stop");
        }
    }
    Stmt *prologue = NULL;
    if (at(p, K_FOR)) {
        if (f->test_stops) perr(p, loc_here(p), "a test that takes inputs cannot be marked `stops`\nhelp: write `for (...)` straight after the name; each input must pass");
        p->pos++;
        if (!at(p, T_LPAREN)) perr(p, loc_here(p), "expected `(` and the inputs of the test, as in `test \"%s\" for (int[] xs, int x) { ... }`", name);
        f->inputs = parse_params(p, &f->ninputs);
        if (f->ninputs == 0) perr(p, loc_here(p), "a test with `for` needs at least one input");
        for (int i = 0; i < f->ninputs; i++)
            if (!f->inputs[i].type)
                perr(p, f->inputs[i].loc, "an input of a test writes its type, as in `int[] %s`\nnote: the inputs are made from their types", f->inputs[i].name);
        prologue = test_inputs(p, tops, f);
    }
    f->sig_end = loc_here(p);
    if (!at(p, T_LBRACE)) {
        if (at(p, T_IDENT) && (strcmp(cur(p)->text, "stop") == 0 || strcmp(cur(p)->text, "stopping") == 0 || strcmp(cur(p)->text, "fails") == 0 || strcmp(cur(p)->text, "panics") == 0))
            perr(p, loc_here(p), "expected `{` to start the test\nhelp: a test that must stop is written `test \"%s\" stops { ... }`", name);
        if (at(p, T_LPAREN))
            perr(p, loc_here(p), "expected `{` to start the test\nhelp: a test that takes inputs is written `test \"%s\" for (int x) { ... }`", name);
        perr(p, loc_here(p), "expected `{` to start the test \"%s\"", name);
    }
    p->cur_fn = f;
    f->body = parse_block(p);
    f->end_loc = f->body->end_loc;
    p->cur_fn = NULL;
    p->quiet = 0;
    if (prologue) {
        // the inputs are made first, then the body runs, in one scope
        Stmt *b = f->body;
        Stmt **all = xalloc(sizeof(Stmt *) * (size_t)(prologue->nstmts + b->nstmts + 1));
        for (int i = 0; i < prologue->nstmts; i++) all[i] = prologue->stmts[i];
        for (int i = 0; i < b->nstmts; i++) all[prologue->nstmts + i] = b->stmts[i];
        b->stmts = all;
        b->nstmts += prologue->nstmts;
    }
    vec_push(tops->tests, f);
}

// One declaration of the file: an import, a type, a function or a global variable.
static void top_item(Parser *p, void *arg) {
    Tops *tops = arg;
    Module *m = tops->m;
    Loc loc = loc_here(p);
    Tok k = cur(p)->kind;
    const char *doc = cur(p)->doc;
    if (k == T_RBRACE) perr(p, loc, "this `}` closes nothing: every `{` above it is closed already");
    if (at_stmt(p)) { stray_stmts(p, tops->funcs.len + tops->types.len > 0); return; }
    bool untyped = untyped_func_ahead(p);
    if (k == T_IDENT && peekn(p, 1)->kind == T_LPAREN && !untyped)
        perr(p, loc, "expected a type, but found `%s`\nhelp: a function starts with the type it returns, as in `void %s() { ... }`, or with its name alone, as in `%s(x) { ... }`", cur(p)->text, cur(p)->text, cur(p)->text);
    if (at(p, K_IMPORT)) {
        if (tops->funcs.len || tops->types.len || tops->globals.len) perr(p, loc, "imports go at the top of the file, before any declaration");
        parse_import(p, m, &tops->imports);
        return;
    }
    bool is_private = false, is_strict = false, is_fixed = false;
    for (;;) {
        if (accept(p, K_PRIVATE)) is_private = true;
        else if (accept(p, K_STRICT)) is_strict = true;
        else if (accept(p, K_FIXED)) is_fixed = true;
        else break;
    }
    if (is_private || is_strict || is_fixed) {      // `strict nth(xs, int k) { ... }`
        untyped = untyped_func_ahead(p);
        if (cur(p)->kind == T_IDENT && peekn(p, 1)->kind == T_LPAREN && !untyped)
            perr(p, loc_here(p), "expected a type, but found `%s`\nhelp: a function starts with the type it returns, as in `void %s() { ... }`, or with its name alone, as in `%s(x) { ... }`", cur(p)->text, cur(p)->text, cur(p)->text);
    }
    if (is_ident(p, "test") && (peekn(p, 1)->kind == T_STRING ||
        ((peekn(p, 1)->kind == T_IDENT || peekn(p, 1)->kind == T_TYPENAME) && (peekn(p, 2)->kind == T_LBRACE || peekn(p, 2)->kind == T_IDENT)))) {
        if (is_private) perr(p, loc, "a test cannot be `private`\nhelp: leave out `private`: a test is never called by name, and it can use the `private` declarations of its file anyway");
        if (is_fixed) perr(p, loc, "a test cannot be `fixed`");
        parse_test(p, tops, loc);
        tops->tests.data[tops->tests.len - 1]->is_strict = is_strict;
        return;
    }
    if (is_ident(p, "type") && peekn(p, 1)->kind == T_TYPENAME) {
        if (is_strict || is_fixed) perr(p, loc, "a type cannot be `%s`", is_strict ? "strict" : "fixed");
        TypeDecl *d = parse_alias(p, is_private);
        d->doc = doc;
        d->start = loc;
        vec_push(tops->types, d);
        return;
    }
    if (is_ident(p, "interface") && peekn(p, 1)->kind == T_TYPENAME) {
        // the first method it declares, for the example
        const char *first = "int area()";
        if (peekn(p, 2)->kind == T_LBRACE)
            for (int i = 3; i < 40 && peekn(p, i)->kind != T_EOF && peekn(p, i)->kind != T_RBRACE; i++)
                if (peekn(p, i)->kind == T_SEMI) { if (i > 3) first = source_between(peekn(p, 3)->loc, peekn(p, i)->loc); break; }
        perr(p, loc, "there are no interfaces: a type has `+`, `<`, `len`, printing and the rest by having methods of the names they go by\n"
                     "help: for `+` give the type `Point add(Point other)`, for `<` and sorting `bool less(Point other)`, for printing `string to_text()`, for `using` `void close()`\n"
                     "help: to call one method on values of several types, make them subclasses of one class, and declare the method in that class with `;` in place of a body, as in `class %s { %s; }`",
             peekn(p, 1)->text, first);
    }
    if (at(p, K_STRUCT) || at(p, K_CLASS) || at(p, K_DATATYPE)) {
        if (is_strict || is_fixed) perr(p, loc, "a type cannot be `%s`", is_strict ? "strict" : "fixed");
        TypeDecl *d = parse_typedecl(p, is_private);
        d->doc = doc;
        d->start = loc;
        vec_push(tops->types, d);
        return;
    }
    if (at(p, K_VAR)) perr(p, loc, "`var` is only for local variables; a global needs its type written out");
    if (!untyped) old_function_ahead(p);
    TypeExpr *t = untyped ? NULL : parse_type(p);
    Token *name_t = cur(p);
    if (name_t->kind == T_TYPENAME) perr(p, name_t->loc, "the name `%s` must start with a lowercase letter; only types and datatype cases are capitalized", name_t->text);
    expect(p, T_IDENT, "as the name being declared");
    if (at(p, T_LPAREN) || at(p, T_LBRACKET) || at(p, T_LT)) {
        FuncDecl *f = new_func(p, name_t->text, name_t->loc, t, NULL);
        f->is_private = is_private;
        f->is_strict = is_strict;
        f->doc = doc;
        f->start = loc;
        if (is_fixed) perr(p, loc, "a function cannot be `fixed`");
        if (at(p, T_LBRACKET)) {
            Loc at_l = loc_here(p);
            f->tparams = parse_tparams(p, &f->ntparams);
            f->listed = true;
            if (!p->mod->is_lib)
                psoft(p, at_l, "a function of a program has no type placeholders\nnote: each call works out the types, and the body is checked with them\nhelp: remove `[...]` and leave out the types written with them, as in `%s(xs) { ... }`", f->name);
        }
        else if (at(p, T_LT)) old_function_skip(p);
        parse_func_tail(p, f, false);
        if (!t && f->foreign) perr(p, f->loc, "a foreign function writes its types");
        vec_push(tops->funcs, f);
    } else {
        GlobalDecl *g = xalloc(sizeof *g);
        g->name = name_t->text;
        g->loc = name_t->loc;
        g->type = t;
        g->is_fixed = is_fixed;
        g->is_private = is_private;
        g->module = m;
        g->doc = doc;
        g->start = loc;
        if (is_strict) perr(p, loc, "a variable cannot be `strict`");
        if (!accept(p, T_ASSIGN)) perr(p, loc_here(p), "a global variable needs a starting value: `%s = ...;`", g->name);
        g->init = parse_expr(p);
        g->sig_end = loc_here(p);
        expect(p, T_SEMI, "after the global variable");
        vec_push(tops->globals, g);
    }
}

// Reads a file. Syntax errors are reported, as many as can be told apart, and what could be
// read is returned; the caller must not go on to check a program in which there were any.
Module *parse_file(int file, const char *name, bool is_lib) {
    const char *text = src_text(file);
    int lex_before = lex_errors;
    TokenList tl = lex(file, text, strlen(text), 1, 1);
    Module *m = xalloc(sizeof *m);
    m->name = intern(name);
    m->path = src_path(file);
    m->file = file;
    m->is_lib = is_lib;
    if (is_lib) src_mark_lib(file);
    Parser P = { tl.data, tl.len, 0, 0, NULL, false, m };
    Parser *p = &P;
    Tops tops = { m, {0}, {0}, {0}, {0}, {0} };
    // a file with a mistake in its characters is not parsed: its tokens cannot be trusted
    if (lex_errors == lex_before)
        while (!at(p, T_EOF)) guarded(p, 2, top_item, &tops);
    m->imports = tops.imports.data;
    m->nimports = tops.imports.len;
    m->funcs = tops.funcs.data;
    m->nfuncs = tops.funcs.len;
    m->types = tops.types.data;
    m->ntypes = tops.types.len;
    m->globals = tops.globals.data;
    m->nglobals = tops.globals.len;
    m->tests = tops.tests.data;
    m->ntests = tops.tests.len;
    return m;
}
