// Turns CSafe source text into tokens.
#ifndef CSAFE_LEXER_H
#define CSAFE_LEXER_H
#include "util.h"

typedef enum {
    T_EOF, T_IDENT, T_TYPENAME, T_INT, T_FLOAT, T_CHAR, T_STRING,
    // keywords (kept in the same order as the table in lexer.c)
    K_AS, K_ASSERT, K_BOOL, K_BREAK, K_BYTE, K_CASE, K_CHAR, K_CHECK, K_CLASS, K_CONTINUE,
    K_DATATYPE, K_DECREASES, K_ELSE, K_ENSURES, K_EXISTS, K_FALSE, K_FIXED, K_FLOAT, K_FOR,
    K_FORALL, K_IF, K_IMPORT, K_IN, K_INT, K_INTERFACE, K_INVARIANT, K_IS, K_LOCK, K_MAP, K_NONE,
    K_OVERRIDE, K_PARALLEL, K_PRIVATE, K_PTR, K_REDUCE, K_REF, K_REQUIRES, K_RETURN, K_SET,
    K_SPAWN, K_STREAM, K_STRICT, K_STRING, K_STRUCT, K_SUPER, K_TAIL, K_THIS, K_TRUE, K_TRY, K_USING, K_VAR,
    K_VOID, K_WEAK, K_WHERE, K_WHILE, K_YIELD,
    K_I8, K_I16, K_I32, K_I64, K_U8, K_U16, K_U32, K_U64, K_F32, K_F64,
    // punctuation
    T_LPAREN, T_RPAREN, T_LBRACE, T_RBRACE, T_LBRACKET, T_RBRACKET,
    T_COMMA, T_SEMI, T_DOT, T_DOTDOT, T_COLON, T_QUESTION, T_QQ, T_ARROW,
    T_PLUS, T_MINUS, T_STAR, T_SLASH, T_PERCENT, T_PLUSW, T_MINUSW, T_STARW,
    T_AMP, T_PIPE, T_CARET, T_TILDE, T_SHL, T_SHR, T_ANDAND, T_OROR, T_BANG,
    T_EQ, T_NE, T_LT, T_LE, T_GT, T_GE,
    T_ASSIGN, T_PLUSEQ, T_MINUSEQ, T_STAREQ, T_SLASHEQ, T_PERCENTEQ,
    T_PLUSWEQ, T_MINUSWEQ, T_STARWEQ, T_AMPEQ, T_PIPEEQ, T_CARETEQ, T_SHLEQ, T_SHREQ,
    T_INC, T_DEC,
    T_COUNT
} Tok;

typedef struct {
    Tok kind;
    Loc loc;
    const char *text;     // interned name; or pointer to raw text (strings: between the quotes)
    int len;              // length of raw text
    uint64_t ival;        // T_INT magnitude, T_CHAR code point
    double fval;
    const char *doc;      // the `///` lines just before it (one per line, without the `///`), or NULL
} Token;

// The `ival` of a T_STRING token: how its text is written.
enum { TEXT_RAW = 1,      // r"...": `\` and `{` mean themselves
       TEXT_LINES = 2,    // """ on several lines """: the first line end and the common indentation go
       TEXT_TRIPLE = 4 }; // """ on one line """: between three quotes, as it is

typedef struct { Token *data; int len; } TokenList;

// Lex `len` bytes of `text`. Locations start at (line, col) in `file`.
// A mistake in the characters is reported and the lexer goes on after it, so that one run
// reports them all; `lex_errors` counts them. Text with such a mistake is not parsed.
TokenList lex(int file, const char *text, size_t len, int line, int col);
extern int lex_errors;
const char *tok_name(Tok t);

// Decode one escape sequence or UTF-8 character at s (s < end). Returns the
// code point and advances *adv; for a \xNN escape sets *is_byte.
// Returns -1 on a malformed escape.
int64_t decode_char(const char *s, const char *end, int *adv, bool *is_byte);
#endif
