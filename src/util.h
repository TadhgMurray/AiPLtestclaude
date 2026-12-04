// Shared helpers for the CSafe compiler: memory, strings, source files, messages.
#ifndef CSAFE_UTIL_H
#define CSAFE_UTIL_H
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int file; int line; int col; } Loc;

// The compiler is a batch program: memory is never freed.
void *xalloc(size_t n);                       // zero-filled
void *xgrow(void *p, size_t oldn, size_t newn);
char *xstrndup(const char *s, size_t n);
char *xfmt(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
const char *intern(const char *s);            // pointer-equal for equal text
const char *intern_n(const char *s, size_t n);

#define VEC(T) struct { T *data; int len; int cap; }
#define vec_push(v, x) do { \
    if ((v).len == (v).cap) { \
        int ncap_ = (v).cap ? (v).cap * 2 : 8; \
        (v).data = xgrow((v).data, sizeof(*(v).data) * (size_t)(v).cap, sizeof(*(v).data) * (size_t)ncap_); \
        (v).cap = ncap_; \
    } \
    (v).data[(v).len++] = (x); } while (0)

typedef struct { char *data; size_t len, cap; } SB;
void sb_putc(SB *b, char c);
void sb_puts(SB *b, const char *s);
void sb_putn(SB *b, const char *s, size_t n);
void sb_printf(SB *b, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
char *sb_str(SB *b);                          // NUL-terminated view

int src_add(const char *path, const char *text);
const char *src_path(int file);
void src_mark_lib(int file);
const char *src_text(int file);
char *read_file(const char *path);            // NULL if unreadable

// Messages. The text may hold several lines: the first is the headline, and each later
// line, written "help: ..." or "note: ...", is printed under the source line.
void error_at(Loc loc, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
void warn_at(Loc loc, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
void note_at(Loc loc, const char *fmt, ...) __attribute__((format(printf, 2, 3)));   // a second place, for the message before it
// The parser tells the printer how far an expression reaches: its marker is at `at`, and
// `first` and `last` are its first and last token.
void span_note(Loc at, Loc first, Loc last);
bool source_excerpt(Loc loc, const char **text, const char **mark);   // the source line of a place and the marker under it
extern Loc (*error_place)(Loc loc);         // set by the checker: where an error goes, and what notes it gets
void later_note(Loc loc, const char *text);  // a note given after the notes of the error being reported
char *source_call_text(Loc loc);              // `name(...)` as written at loc, when it is on one line; else NULL
const char *source_between(Loc a, Loc b);   // the text from `a` up to `b`, without comments (tools.c)
_Noreturn void fatal(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
void show_warnings(void);                     // warnings are held back until this is called, and dropped if there was an error
extern int error_count, warning_count;
extern bool quiet_warnings;
extern int message_color;                     // 0: colour when writing to a terminal, 1: always, 2: never
extern bool message_json;                     // one JSON object per message instead of text

// The closest name. near_start(wrong); near_try(each name allowed there); near_help() gives
// "" or an extra line for the message that suggests the closest one.
void near_start(const char *name);
void near_try(const char *candidate);
void near_word(const char *word);             // a reserved word: offered only as another language's name for it
const char *near_help(void);
#endif
