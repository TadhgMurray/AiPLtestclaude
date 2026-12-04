// Run-time support for programs built by the CSafe compiler through C.
// Everything is `static`: the generated program is a single C file that includes this one.
#ifndef CSAFE_RT_H
#define CSAFE_RT_H
#ifdef CS_PYTHON
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#endif
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <math.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#ifdef CS_PARALLEL
#include <pthread.h>
#endif

// A `tail return` whose call must reuse the caller's stack frame. clang can be told so, and
// GCC from version 15; an older GCC is left to make the tail call by its own optimization.
#if defined(__clang__) || (defined(__GNUC__) && __GNUC__ >= 15)
#define CS_TAIL __attribute__((musttail))
#else
#define CS_TAIL
#endif

// Counts of users. While parallel tasks are running, and from the program's first `spawn`
// to its end, the counts are changed atomically; the rest of the time, and in programs
// without parallel code, they are plain.
#ifdef CS_PARALLEL
#ifndef CS_PAR_STORAGE
#define CS_PAR_STORAGE static
#endif
// Not zero while more than one thread may be running the program's code:
//   CS_PAR_FORM     a parallel form is running its tasks on the worker threads
//   CS_PAR_SPAWNED  the program has spawned a thread (it stays set: the thread, or one it gave
//                   a value to, may run until the program ends)
CS_PAR_STORAGE int cs_par_active;
enum { CS_PAR_FORM = 1, CS_PAR_SPAWNED = 2 };
#define CS_PAR_ON __builtin_expect(__atomic_load_n(&cs_par_active, __ATOMIC_RELAXED), 0)
// (The read is an acquire: a task that sees a count of one, and so changes storage in place,
// is then ordered after the other tasks' last uses of that storage, which ended with their release.)
// On x86 the acquire is the same instruction as a plain read, so the flag is not looked at there.
#if defined(__x86_64__) || defined(__i386__)
#define CS_RC(p) __atomic_load_n(&(p)->rc, __ATOMIC_ACQUIRE)
#else
#define CS_RC(p) (CS_PAR_ON ? __atomic_load_n(&(p)->rc, __ATOMIC_ACQUIRE) : (p)->rc)
#endif
#define CS_RC_INC(p) (CS_PAR_ON ? (void)__atomic_fetch_add(&(p)->rc, 1, __ATOMIC_RELAXED) : (void)(p)->rc++)
#define CS_RC_DEC0(p) (CS_PAR_ON ? __atomic_sub_fetch(&(p)->rc, 1, __ATOMIC_ACQ_REL) == 0 : --(p)->rc == 0)
#else
#define CS_RC(p) ((p)->rc)
#define CS_RC_INC(p) ((void)(p)->rc++)
#define CS_RC_DEC0(p) (--(p)->rc == 0)
#endif

// ---------------------------------------------------------------- stops

// A place in the source that a stop can name. The compiler writes the table: with each place
// come its line of source, the marker that goes under it, and the function it is in.
typedef struct { const char *file; int line, col; const char *text, *mark, *fn; } cs_loc;
static const cs_loc *cs_locp;

// The calls that are running, kept by a program built with `--trace`: a call notes the place
// it is made from on its way in and drops the note on its way out. Only the newest
// CS_TRACE_KEPT notes are kept, so a note costs the same however deep the calls go.
// `req` is kept with or without `--trace`, for a `requires` tested where a function starts: a call
// that may fail it puts its place there (plus one) just before the call, and the function takes
// it on its way in, leaving 0.
#define CS_TRACE_KEPT 256
typedef struct { uint64_t depth; int32_t at[CS_TRACE_KEPT]; int32_t req; } cs_trace;
#ifndef CS_TRACE_STORAGE
#ifdef CS_PARALLEL
#define CS_TRACE_STORAGE static __thread       // each task has its own calls
#else
#define CS_TRACE_STORAGE static
#endif
#endif
CS_TRACE_STORAGE cs_trace cs_tr;
#ifdef CS_TRACE
static int cs_trace_on = 1;
#else
static int cs_trace_on = 0;
#endif
#define CS_TRACE_IN(loc) ((void)(cs_tr.at[cs_tr.depth++ & (CS_TRACE_KEPT - 1)] = (loc)))
#define CS_TRACE_OUT() ((void)cs_tr.depth--)
#define CS_REQ_FROM(loc) ((void)(cs_tr.req = (loc) + 1))
#define CS_REQ_TAKE() ({ int32_t r_ = cs_tr.req; cs_tr.req = 0; r_; })

// A stop is written straight to the error output, in pieces: nothing here waits for a lock
// or needs memory, so it also works from the handler that catches running out of stack.
static void cs_err(const char *s, size_t n) {
    while (n) {
        ssize_t w = write(2, s, n);
        if (w <= 0) return;
        s += w; n -= (size_t)w;
    }
}
static void cs_errs(const char *s) { cs_err(s, strlen(s)); }
static void cs_verrf(const char *fmt, va_list ap) {
    char buf[512];
    va_list again;
    va_copy(again, ap);
    int k = vsnprintf(buf, sizeof buf, fmt, ap);
    if (k < (int)sizeof buf) { if (k > 0) cs_err(buf, (size_t)k); }
    else {
        // a long message of the program's own (`check ... else "..."`)
        char *big = malloc((size_t)k + 1);
        if (big) { vsnprintf(big, (size_t)k + 1, fmt, again); cs_err(big, (size_t)k); free(big); }
        else cs_err(buf, sizeof buf - 1);
    }
    va_end(again);
}
static __attribute__((format(printf, 1, 2))) void cs_errf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    cs_verrf(fmt, ap);
    va_end(ap);
}

// Colour, as in the compiler's messages: only on a terminal, and not where NO_COLOR is set.
static const char *cs_paint(const char *code) {
    static int on = -1;
    if (on < 0) {
        const char *term = getenv("TERM");
        on = isatty(2) && !getenv("NO_COLOR") && !(term && strcmp(term, "dumb") == 0);
    }
    return on ? code : "";
}
#define CS_C_RESET cs_paint("\033[0m")
#define CS_C_BOLD  cs_paint("\033[1m")
#define CS_C_EDGE  cs_paint("\033[1;34m")
#define CS_C_STOP  cs_paint("\033[1;31m")
#define CS_C_NOTE  cs_paint("\033[1;36m")
#define CS_C_HELP  cs_paint("\033[1;32m")

// The line of source of a place, with its number, and the marker under it. Returns the
// width of the left edge.
static int cs_show_source(const cs_loc *l, const char *color) {
    if (!l || l->line <= 0 || !l->mark || !*l->mark) return 1;
    int w = 1;
    for (int n = l->line; n >= 10; n /= 10) w++;
    size_t blank = strspn(l->mark, " \t");
    cs_errf("%s%*s |%s\n%s%*d |%s ", CS_C_EDGE, w, "", CS_C_RESET, CS_C_EDGE, w, l->line, CS_C_RESET);
    cs_errs(l->text);
    cs_errf("\n%s%*s |%s ", CS_C_EDGE, w, "", CS_C_RESET);
    cs_err(l->mark, blank);
    cs_errs(color);
    cs_errs(l->mark + blank);
    cs_errf("%s\n", CS_C_RESET);
    return w;
}

// The values a failed condition was made of, said in a note under its line of source:
// "`lo` is 9, `hi` is 4". The program writes them down only once the condition has failed,
// just before it stops (cs_note_val, further down), so a test that passes costs nothing more.
#ifdef CS_PARALLEL
static __thread struct { int n, len; char text[640]; } cs_note;
static __thread int cs_spawned_at;      // in a spawned task: one more than the place of its `spawn`
#else
static struct { int n, len; char text[640]; } cs_note;
#define cs_spawned_at 0
#endif

// What follows the first line of a stop: the line of source, the values in the note, then the
// calls that led there, the newest first. The first call is shown with its line of source, the
// next ones take a line each, and a call made many times over (a function that calls itself) is shown once.
// `seen` is the place of a call that the report has shown already (-1: none): listed again
// among the calls, it takes one line.
static void cs_stop_rest(const cs_loc *l, const char *color, int seen) {
    int w = cs_show_source(l, color);
    if (cs_note.n) {
        cs_errf("%s%*s =%s %snote%s: ", CS_C_EDGE, w, "", CS_C_RESET, CS_C_NOTE, CS_C_RESET);
        cs_err(cs_note.text, (size_t)cs_note.len);
        cs_errs("\n");
    }
    if (!cs_trace_on) {
        cs_errf("%s%*s =%s %shelp%s: build with `--trace` to see the calls that led here\n", CS_C_EDGE, w, "", CS_C_RESET, CS_C_HELP, CS_C_RESET);
        return;
    }
    uint64_t depth = cs_tr.depth, kept = depth < CS_TRACE_KEPT ? depth : CS_TRACE_KEPT, i = 0;
    for (int shown = 0; i < kept && shown < 12; shown++) {
        int32_t at = cs_tr.at[(depth - 1 - i) & (CS_TRACE_KEPT - 1)];
        uint64_t same = 1;
        while (i + same < kept && cs_tr.at[(depth - 1 - i - same) & (CS_TRACE_KEPT - 1)] == at) same++;
        const cs_loc *c = &cs_locp[at];
        // a spawned task's calls start at the function it was given: its first call is the `spawn`
        bool spawn = cs_spawned_at && i + same == depth;
        cs_errf("%s%s:%d:%d: %s%snote:%s %s from ", CS_C_BOLD, c->file, c->line, c->col, CS_C_RESET, CS_C_NOTE, CS_C_RESET, spawn ? "spawned" : "called");
        if (c->fn && *c->fn) { cs_errs("`"); cs_errs(c->fn); cs_errs("`"); }
        else cs_errs("here");
        if (same > 1) cs_errf(", %" PRIu64 " times in a row", same);
        cs_errs("\n");
        if (i == 0 && at != seen) cs_show_source(c, CS_C_NOTE);
        i += same;
    }
    if (i < depth) cs_errf("%s%*s =%s %snote%s: and %" PRIu64 " call%s before %s\n", CS_C_EDGE, 1, "", CS_C_RESET, CS_C_NOTE, CS_C_RESET,
                           depth - i, depth - i == 1 ? "" : "s", i == 1 ? "it" : "these");
    if (cs_spawned_at && (i < depth || depth == 0)) {
        // the `spawn` is not among the calls shown
        const cs_loc *c = &cs_locp[cs_spawned_at - 1];
        cs_errf("%s%s:%d:%d: %s%snote:%s spawned from ", CS_C_BOLD, c->file, c->line, c->col, CS_C_RESET, CS_C_NOTE, CS_C_RESET);
        if (c->fn && *c->fn) { cs_errs("`"); cs_errs(c->fn); cs_errs("`"); }
        else cs_errs("here");
        cs_errs("\n");
        if (depth == 0) cs_show_source(c, CS_C_NOTE);
    }
}

// The first task to stop reports; the rest wait for the exit. This takes no lock, so the
// handler that catches running out of stack uses it too: two tasks that stop at the same
// moment, in either way, give one report.
#ifdef CS_PARALLEL
static int cs_stop_taken;
static __thread int cs_stop_mine;
static void cs_stop_one(bool in_handler) {
    if (cs_stop_mine) return;           // this thread is reporting already (it ran out of stack while doing so)
    if (__atomic_exchange_n(&cs_stop_taken, 1, __ATOMIC_SEQ_CST)) {
        // The handler interrupted its thread anywhere, perhaps inside the output library with
        // a lock held that the report needs: it gives the report time, then ends the program itself.
        if (in_handler) { struct timespec ts = { 2, 0 }; nanosleep(&ts, NULL); _exit(70); }
        for (;;) pause();
    }
    cs_stop_mine = 1;
}
#else
#define cs_stop_one(in_handler) ((void)0)
#endif

static __attribute__((noreturn, cold, format(printf, 2, 3))) void cs_stopf(int loc, const char *fmt, ...) {
    cs_stop_one(false);
    fflush(stdout);
    const cs_loc *l = loc >= 0 && cs_locp ? &cs_locp[loc] : NULL;
    if (l) cs_errf("%s%s:%d:%d: %s", CS_C_BOLD, l->file, l->line, l->col, CS_C_RESET);
    cs_errf("%sstop:%s %s", CS_C_STOP, CS_C_RESET, CS_C_BOLD);
    va_list ap;
    va_start(ap, fmt);
    cs_verrf(fmt, ap);
    va_end(ap);
    cs_errf("%s\n", CS_C_RESET);
    cs_stop_rest(l, CS_C_STOP, -1);
    _exit(70);
}

// Arithmetic that stops says its operands. `code` is the whole-number type (CS_K_*, the low
// three bits), the operation (CS_OP_*, shifted by 3), CS_AR_RESULT when `a` is the result the
// machine worked out and `b` one operand (the other is worked back from the two: the code
// that passes does not have to keep it), and CS_AR_SWAP when the two operands came in the
// other order. Both code generators call this; src/core.h has the same numbers.
enum { CS_K_INT, CS_K_I32, CS_K_I16, CS_K_I8, CS_K_U64, CS_K_U32, CS_K_U16, CS_K_BYTE };
enum { CS_OP_ADD, CS_OP_SUB, CS_OP_MUL, CS_OP_DIV, CS_OP_NEG, CS_OP_ABS, CS_OP_DIV0, CS_OP_MOD0 };
#define CS_AR_RESULT 128
#define CS_AR_SWAP 256
static const char *const cs_k_names[8] = { "int", "i32", "i16", "i8", "u64", "u32", "u16", "byte" };
static int64_t cs_k_fit(uint64_t v, int k) {         // v cut to the type's bits, as that type holds it
    switch (k) {
    case CS_K_I32: return (int32_t)v;
    case CS_K_I16: return (int16_t)v;
    case CS_K_I8: return (int8_t)v;
    case CS_K_U32: return (uint32_t)v;
    case CS_K_U16: return (uint16_t)v;
    case CS_K_BYTE: return (uint8_t)v;
    default: return (int64_t)v;
    }
}
static void cs_k_text(char *buf, size_t n, int64_t v, int k, bool paren) {
    if (k >= CS_K_U64) snprintf(buf, n, "%" PRIu64, (uint64_t)v);
    else if (paren && v < 0) snprintf(buf, n, "(%" PRId64 ")", v);
    else snprintf(buf, n, "%" PRId64, v);
}
static __attribute__((noreturn, cold)) void cs_stop_arith(int loc, int code, int64_t a, int64_t b) {
    int k = code & 7, op = (code >> 3) & 15;
    if (code & CS_AR_RESULT) {
        uint64_t r = (uint64_t)a;
        if (op == CS_OP_ADD) a = cs_k_fit(r - (uint64_t)b, k);
        else if (op == CS_OP_SUB) a = cs_k_fit(r + (uint64_t)b, k);
        else if (b & 1) {
            // a product cut to the type's bits: an odd factor has an inverse modulo 2^64, which undoes it
            uint64_t inv = (uint64_t)b;
            for (int i = 0; i < 5; i++) inv *= 2 - (uint64_t)b * inv;
            a = cs_k_fit(r * inv, k);
        } else if (b) a = k >= CS_K_U64 ? (int64_t)(r / (uint64_t)b) : (int64_t)r / b;     // a product that is whole in 64 bits
    }
    if (code & CS_AR_SWAP) { int64_t t = a; a = b; b = t; }
    a = cs_k_fit((uint64_t)a, k);
    b = cs_k_fit((uint64_t)b, k);
    char x[32], y[32];
    const char *ty = cs_k_names[k];
    static const char sym[] = "+-*/";
    switch (op) {
    case CS_OP_NEG: case CS_OP_ABS: {
        int bits = k == CS_K_INT ? 64 : k == CS_K_I32 ? 32 : k == CS_K_I16 ? 16 : 8;
        cs_k_text(x, sizeof x, bits == 64 ? INT64_MIN : -((int64_t)1 << (bits - 1)), k, false);
        cs_stopf(loc, "whole-number overflow: %s(%s) does not fit in %s", op == CS_OP_NEG ? "-" : "abs", x, ty);
    }
    case CS_OP_DIV0: case CS_OP_MOD0:
        cs_k_text(x, sizeof x, a, k, false);
        cs_stopf(loc, "%s of %s by zero", op == CS_OP_DIV0 ? "division" : "remainder", x);
    default:
        cs_k_text(x, sizeof x, a, k, false);
        cs_k_text(y, sizeof y, b, k, true);
        cs_stopf(loc, "whole-number overflow: %s %c %s does not fit in %s", x, sym[op & 3], y, ty);
    }
}
static __attribute__((noreturn, cold)) void cs_stop_shift(int64_t n, int loc) { cs_stopf(loc, "shift by %" PRId64 " is out of range", n); }
// what: 0 a list, 1 a string, 2 an array
static __attribute__((noreturn, cold)) void cs_stop_index(int64_t i, int64_t n, int loc, int what) {
    cs_stopf(loc, "index %" PRId64 " is out of range for %s of length %" PRId64, i, what == 1 ? "a string" : what == 2 ? "an array" : "a list", n);
}
static __attribute__((noreturn, cold)) void cs_stop_slice(int64_t a, int64_t b, int64_t n, int loc, bool is_str) {
    cs_stopf(loc, "slice %" PRId64 " to %" PRId64 " is out of range for a %s of length %" PRId64, a, b, is_str ? "string" : "list", n);
}
static __attribute__((noreturn, cold)) void cs_unreachable(int loc) { cs_stopf(loc, "internal error: reached code the compiler believed unreachable"); }

static const char *const cs_stop_kinds[] = { "check failed", "assert failed", "requires failed", "ensures failed", "invariant failed", "internal error",
                                             "decreases failed: this loop or recursion is not getting closer to its end",
                                             "the step of the range is 0", "cannot repeat text a negative number of times",
                                             "the position is inside a character, not at its start" };
static __attribute__((noreturn, cold)) void cs_stop_check(int loc, int kind) { cs_stopf(loc, "%s", cs_stop_kinds[kind]); }
// A `requires` that failed, tested where its function starts. `from` is the place of the call
// plus one when the call noted it (0: it did not, as a call through a function value does): the
// stop is then the call's, since the mistake is the caller's, and the `requires` with its values is a note.
static __attribute__((noreturn, cold)) void cs_stop_requires(int loc, int from) {
    if (from <= 0 || loc < 0 || !cs_locp) cs_stop_check(loc, 2);
    cs_stop_one(false);
    fflush(stdout);
    const cs_loc *c = &cs_locp[from - 1], *l = &cs_locp[loc];
    cs_errf("%s%s:%d:%d: %s%sstop:%s %srequires failed%s\n", CS_C_BOLD, c->file, c->line, c->col, CS_C_RESET, CS_C_STOP, CS_C_RESET, CS_C_BOLD, CS_C_RESET);
    cs_show_source(c, CS_C_STOP);
    cs_errf("%s%s:%d:%d: %s%snote:%s ", CS_C_BOLD, l->file, l->line, l->col, CS_C_RESET, CS_C_NOTE, CS_C_RESET);
    if (l->fn && *l->fn) { cs_errs("`"); cs_errs(l->fn); cs_errs("` requires this\n"); }
    else cs_errs("the `requires` that failed\n");
    cs_stop_rest(l, CS_C_NOTE, from - 1);
    _exit(70);
}

static inline __attribute__((malloc)) void *cs_alloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (__builtin_expect(!p, 0)) cs_stopf(-1, "out of memory");
    return p;
}
static inline __attribute__((malloc)) void *cs_alloc0(size_t n) {
    void *p = calloc(1, n ? n : 1);
    if (__builtin_expect(!p, 0)) cs_stopf(-1, "out of memory");
    return p;
}

// Large blocks are lined up so the system can back them with large pages, which
// matters a great deal for loops that stride through a big list.
static __attribute__((malloc)) void *cs_alloc_data(size_t n) {
    if (n >= ((size_t)4 << 20)) {
        void *p = NULL;
        if (posix_memalign(&p, (size_t)2 << 20, n) == 0 && p) {
            madvise(p, n, MADV_HUGEPAGE);
            return p;
        }
    }
    return cs_alloc(n);
}

// Small blocks (strings, boxed values, objects, list and map headers) come from
// per-thread free lists kept by size, which is several times faster than malloc
// for the short-lived values a program makes all the time. Define CS_USE_MALLOC
// to use malloc for everything, so that memory checkers see each block.
#ifndef CS_USE_MALLOC
#define CS_NCLASS 16
static __thread void *cs_free_lists[CS_NCLASS];
static __thread char *cs_chunk;
static __thread size_t cs_chunk_left;
static inline __attribute__((malloc)) void *cs_small_alloc(size_t n) {
    size_t c = (n + 15) >> 4;
    if (__builtin_expect(c > CS_NCLASS || c == 0, 0)) return cs_alloc(n);
    void *p = cs_free_lists[c - 1];
    if (__builtin_expect(p != NULL, 1)) { cs_free_lists[c - 1] = *(void **)p; return p; }
    size_t sz = c << 4;
    if (cs_chunk_left < sz) { cs_chunk = cs_alloc(1 << 16); cs_chunk_left = 1 << 16; }
    p = cs_chunk;
    cs_chunk += sz;
    cs_chunk_left -= sz;
    return p;
}
static inline void cs_small_free(void *p, size_t n) {
    size_t c = (n + 15) >> 4;
    if (__builtin_expect(c > CS_NCLASS || c == 0, 0)) { free(p); return; }
    *(void **)p = cs_free_lists[c - 1];
    cs_free_lists[c - 1] = p;
}
#else
static inline __attribute__((malloc)) void *cs_small_alloc(size_t n) { return cs_alloc(n); }
static inline void cs_small_free(void *p, size_t n) { (void)n; free(p); }
#endif
static inline __attribute__((malloc)) void *cs_small_alloc0(size_t n) { void *p = cs_small_alloc(n); memset(p, 0, n); return p; }

// ---------------------------------------------------------------- checked arithmetic

// K is the CS_K_* of the type (for CS_NEG, with CS_OP_NEG or CS_OP_ABS in it). A sum or a
// difference that does not fit passes its result, from which cs_stop_arith works the left
// operand back, so the way that passes keeps nothing alive that it did not keep before.
#define CS_ADD(T, K, a, b, loc) ({ T a_ = (a), b_ = (b), r_; if (__builtin_expect(__builtin_add_overflow(a_, b_, &r_), 0)) \
    cs_stop_arith(loc, (K) | CS_OP_ADD << 3 | CS_AR_RESULT, (int64_t)r_, (int64_t)b_); r_; })
// the same, giving the left operand to the stop: for a sum whose right side is worked out last
#define CS_ADDL(T, K, a, b, loc) ({ T a_ = (a), b_ = (b), r_; if (__builtin_expect(__builtin_add_overflow(a_, b_, &r_), 0)) \
    cs_stop_arith(loc, (K) | CS_OP_ADD << 3 | CS_AR_RESULT | CS_AR_SWAP, (int64_t)r_, (int64_t)a_); r_; })
#define CS_SUB(T, K, a, b, loc) ({ T a_ = (a), b_ = (b), r_; if (__builtin_expect(__builtin_sub_overflow(a_, b_, &r_), 0)) \
    cs_stop_arith(loc, (K) | CS_OP_SUB << 3 | CS_AR_RESULT, (int64_t)r_, (int64_t)b_); r_; })
// A product by an odd factor can be undone too. When the left factor is an odd number written
// in the program (`3 * n`), nothing but the result is needed; by an odd constant on the right
// the test of `b_ & 1` goes away when the program is compiled, and with it the need to keep a_.
#define CS_MUL(T, K, a, b, loc) ({ T a_ = (a), b_ = (b), r_; if (__builtin_expect(__builtin_mul_overflow(a_, b_, &r_), 0)) { \
    if (__builtin_constant_p(a) && (a_ & 1)) cs_stop_arith(loc, (K) | CS_OP_MUL << 3 | CS_AR_RESULT | CS_AR_SWAP, (int64_t)r_, (int64_t)a_); \
    if (b_ & 1) cs_stop_arith(loc, (K) | CS_OP_MUL << 3 | CS_AR_RESULT, (int64_t)r_, (int64_t)b_); \
    cs_stop_arith(loc, (K) | CS_OP_MUL << 3, (int64_t)a_, (int64_t)b_); } r_; })
#define CS_DIVS(T, K, MIN, a, b, loc) ({ T a_ = (a), b_ = (b); if (__builtin_expect(b_ == 0, 0)) cs_stop_arith(loc, (K) | CS_OP_DIV0 << 3, (int64_t)a_, 0); \
    if (__builtin_expect(b_ == -1 && a_ == (MIN), 0)) cs_stop_arith(loc, (K) | CS_OP_DIV << 3, (int64_t)a_, -1); (T)(a_ / b_); })
#define CS_MODS(T, K, MIN, a, b, loc) ({ T a_ = (a), b_ = (b); if (__builtin_expect(b_ == 0, 0)) cs_stop_arith(loc, (K) | CS_OP_MOD0 << 3, (int64_t)a_, 0); \
    (T)(b_ == -1 ? 0 : a_ % b_); })
#define CS_DIVU(T, K, a, b, loc) ({ T a_ = (a), b_ = (b); if (__builtin_expect(b_ == 0, 0)) cs_stop_arith(loc, (K) | CS_OP_DIV0 << 3, (int64_t)a_, 0); (T)(a_ / b_); })
#define CS_MODU(T, K, a, b, loc) ({ T a_ = (a), b_ = (b); if (__builtin_expect(b_ == 0, 0)) cs_stop_arith(loc, (K) | CS_OP_MOD0 << 3, (int64_t)a_, 0); (T)(a_ % b_); })
#define CS_NEG(T, K, MIN, a, loc) ({ T a_ = (a); if (__builtin_expect(a_ == (MIN), 0)) cs_stop_arith(loc, (K), 0, 0); (T)(-a_); })
#define CS_SHL(T, UT, BITS, a, n, loc) ({ int64_t n_ = (n); if (__builtin_expect((uint64_t)n_ >= (BITS), 0)) cs_stop_shift(n_, loc); (T)((UT)(a) << n_); })
#define CS_SHR(T, BITS, a, n, loc) ({ int64_t n_ = (n); if (__builtin_expect((uint64_t)n_ >= (BITS), 0)) cs_stop_shift(n_, loc); (T)((a) >> n_); })
#define CS_WRAP(T, UT, a, op, b) ((T)((UT)(a) op (UT)(b)))

static __attribute__((noreturn, cold)) void cs_stop_fit(__int128 v, const char *ty, int loc) {
    char buf[48];
    int n = 0;
    bool neg = v < 0;
    unsigned __int128 u = neg ? (unsigned __int128)(-(v + 1)) + 1 : (unsigned __int128)v;
    char tmp[48];
    do { tmp[n++] = (char)('0' + (int)(u % 10)); u /= 10; } while (u);
    int k = 0;
    if (neg) buf[k++] = '-';
    while (n) buf[k++] = tmp[--n];
    buf[k] = 0;
    cs_stopf(loc, "%s does not fit in %s", buf, ty);
}
#define CS_CONV(T, LO, HI, v, ty, loc) ({ __int128 v_ = (__int128)(v); if (__builtin_expect(v_ < (__int128)(LO) || v_ > (__int128)(HI), 0)) cs_stop_fit(v_, ty, loc); (T)v_; })

static inline int64_t cs_idx(int64_t i, int64_t n, int loc, int what) {
    if (__builtin_expect((uint64_t)i >= (uint64_t)n, 0)) cs_stop_index(i, n, loc, what);
    return i;
}
static inline int64_t cs_idx_end(int64_t k, int64_t n, int loc) {
    if (__builtin_expect(k > n, 0)) cs_stop_index(-k, n, loc, false);
    return n - k;
}

// ---------------------------------------------------------------- text building

typedef struct { char *p; int64_t len, cap; char small[104]; } cs_buf;    // start as {0}; short text needs no allocation

// A buffer that outgrows `small` lives in a block from malloc that starts with CS_BUF_HDR bytes
// kept free: the header of a long string (cs_str_alloc), so that cs_buf_take can make the block
// the string's own instead of copying the text.
#define CS_BUF_HDR 40
static void cs_buf_need(cs_buf *b, int64_t extra) {
    if (b->len + extra <= b->cap) return;
    if (!b->p && b->len + extra <= (int64_t)sizeof b->small) { b->p = b->small; b->cap = sizeof b->small; return; }
    int64_t nc = b->cap ? b->cap * 2 : 64;
    while (nc < b->len + extra) nc *= 2;
    char *np;
    if (b->p == b->small) { np = malloc((size_t)nc + CS_BUF_HDR); if (np) memcpy(np + CS_BUF_HDR, b->small, (size_t)b->len); }
    else np = realloc(b->p ? b->p - CS_BUF_HDR : NULL, (size_t)nc + CS_BUF_HDR);
    if (!np) cs_stopf(-1, "out of memory");
    b->p = np + CS_BUF_HDR;
    b->cap = nc;
}
static inline void cs_buf_free(cs_buf *b) { if (b->p && b->p != b->small) free(b->p - CS_BUF_HDR); b->p = NULL; b->len = b->cap = 0; }
// memcpy for the short runs that text is mostly made of, without a call: the run is moved as
// two pieces of 8, 4 or 1 bytes that may overlap
static inline void cs_copy(void *dst, const void *src, int64_t n) {
    char *d = dst;
    const char *s = src;
    if (n > 16) memcpy(d, s, (size_t)n);
    else if (n >= 8) { uint64_t x, y; memcpy(&x, s, 8); memcpy(&y, s + n - 8, 8); memcpy(d, &x, 8); memcpy(d + n - 8, &y, 8); }
    else if (n >= 4) { uint32_t x, y; memcpy(&x, s, 4); memcpy(&y, s + n - 4, 4); memcpy(d, &x, 4); memcpy(d + n - 4, &y, 4); }
    else if (n > 0) { char x = s[0], y = s[n / 2], z = s[n - 1]; d[0] = x; d[n / 2] = y; d[n - 1] = z; }
}
static inline void cs_buf_put(cs_buf *b, const char *s, int64_t n) {
    if (b->len + n > b->cap) cs_buf_need(b, n);
    cs_copy(b->p + b->len, s, n);
    b->len += n;
}
static inline void cs_buf_putc(cs_buf *b, char c) { cs_buf_need(b, 1); b->p[b->len++] = c; }
static inline void cs_buf_puts(cs_buf *b, const char *s) { cs_buf_put(b, s, (int64_t)strlen(s)); }

// ---------------------------------------------------------------- strings

typedef struct cs_str { int64_t rc; int64_t len; uint64_t hash; uint8_t d[]; } cs_str;      // hash is 0 until first asked for
#define CS_STRLIT(name, n, text) static struct { int64_t rc; int64_t len; uint64_t hash; uint8_t d[(n) + 1]; } name = { -1, (n), 0, text }
CS_STRLIT(cs_empty_str_, 0, "");
#define cs_empty_str ((cs_str *)&cs_empty_str_)

static inline cs_str *cs_str_retain(cs_str *s) { if (s && CS_RC(s) >= 0) CS_RC_INC(s); return s; }
// A string's block holds its text and one byte more. Up to CS_STR_SMALL bytes, the block comes
// from the small lists, whose sizes are multiples of 16: what the text leaves over is room to
// grow in. A longer string has a block from malloc, with the room it has for text written 16
// bytes before it. Which of the two a block is follows from the length alone, and a string
// only ever grows in place, so a long one never becomes short.
#define CS_STR_SMALL 256
static inline size_t cs_str_size(int64_t len) { return (sizeof(cs_str) + (size_t)len + 1 + 15) & ~(size_t)15; }
static inline int64_t cs_str_room(const cs_str *s) {
    size_t n = cs_str_size(s->len);
    return n <= CS_STR_SMALL ? (int64_t)(n - sizeof(cs_str) - 1) : ((const int64_t *)s)[-2];
}
// a block for `len` bytes of text, with room for `room` if it is a long one; the text is not filled in
static inline cs_str *cs_str_alloc(int64_t len, int64_t room) {
    size_t n = cs_str_size(len);
    cs_str *s;
    if (__builtin_expect(n <= CS_STR_SMALL, 1)) s = cs_small_alloc(n);
    else {
        int64_t *p = cs_alloc(sizeof(cs_str) + (size_t)room + 1 + 16);
        p[0] = room;
        s = (cs_str *)(p + 2);
    }
    s->rc = 1;
    s->len = len;
    s->hash = 0;
    return s;
}
static inline void cs_str_free(cs_str *s) {
    size_t n = cs_str_size(s->len);
    if (__builtin_expect(n <= CS_STR_SMALL, 1)) cs_small_free(s, n); else free((int64_t *)s - 2);
}
static inline void cs_str_release(cs_str *s) { if (s && CS_RC(s) > 0 && CS_RC_DEC0(s)) cs_str_free(s); }

static cs_str *cs_str_new(const void *p, int64_t n) {
    if (n == 0) return cs_empty_str;
    cs_str *s = cs_str_alloc(n, n);
    cs_copy(s->d, p, n);
    s->d[n] = 0;
    return s;
}
static cs_str *cs_buf_take(cs_buf *b) {
    if (b->p == b->small || !b->p || cs_str_size(b->len) <= CS_STR_SMALL) {
        cs_str *s = cs_str_new(b->p, b->len);
        cs_buf_free(b);
        return s;
    }
    // a long text keeps the buffer's block, with what is left over as room to grow in
    if (b->len == b->cap) cs_buf_need(b, 1);
    _Static_assert(CS_BUF_HDR == 16 + sizeof(cs_str), "the buffer keeps room for a string's header");
    int64_t *p = (int64_t *)(b->p - CS_BUF_HDR);
    p[0] = b->cap - 1;
    cs_str *s = (cs_str *)(p + 2);
    s->rc = 1;
    s->len = b->len;
    s->hash = 0;
    s->d[s->len] = 0;
    b->p = NULL;
    b->len = b->cap = 0;
    return s;
}
static cs_str *cs_str_concat(cs_str *a, cs_str *b) {
    if (a->len == 0) return cs_str_retain(b);
    if (b->len == 0) return cs_str_retain(a);
    cs_str *s = cs_str_alloc(a->len + b->len, a->len + b->len);
    cs_copy(s->d, a->d, a->len);
    cs_copy(s->d + a->len, b->d, b->len);
    s->d[s->len] = 0;
    return s;
}
// a + b for `a = a + b`: the caller hands over its use of a and gets the result's. When that
// use was the only one, nothing else can see a, and b is added in a's own block: in the room
// the block has, or in a bigger block with half as much room again, so that a text built
// piece by piece has each byte copied a bounded number of times. A string that has another
// user (a variable, a list, a task) or is written in the program is never changed.
static cs_str *cs_str_append(cs_str *a, cs_str *b) {
    if (b->len == 0) return a;
    if (CS_RC(a) != 1) {
        cs_str *s = cs_str_concat(a, b);
        cs_str_release(a);
        return s;
    }
    int64_t an = a->len, bn = b->len, n = an + bn;
    if (n > cs_str_room(a)) {
        cs_str *s;
        if (cs_str_size(an) > CS_STR_SMALL) {
            int64_t room = an + an / 2 > n ? an + an / 2 : n;
            int64_t *p = realloc((int64_t *)a - 2, sizeof(cs_str) + (size_t)room + 1 + 16);
            if (__builtin_expect(!p, 0)) cs_stopf(-1, "out of memory");
            p[0] = room;
            s = (cs_str *)(p + 2);
        } else {
            s = cs_str_alloc(n, an + an / 2 > n ? an + an / 2 : n);
            memcpy(s->d, a->d, (size_t)an);
            cs_small_free(a, cs_str_size(an));
        }
        if (b == a) b = s;          // `s = s + s`
        a = s;
    }
    cs_copy(a->d + an, b->d, bn);
    a->len = n;
    a->hash = 0;
    a->d[n] = 0;
    return a;
}
// memcmp(a, b, n) == 0 without a call for short runs, read the way cs_copy reads them
static inline bool cs_bytes_eq(const uint8_t *a, const uint8_t *b, int64_t n) {
    if (n > 16) return memcmp(a, b, (size_t)n) == 0;
    if (n >= 8) {
        uint64_t a1, a2, b1, b2;
        memcpy(&a1, a, 8); memcpy(&a2, a + n - 8, 8); memcpy(&b1, b, 8); memcpy(&b2, b + n - 8, 8);
        return ((a1 ^ b1) | (a2 ^ b2)) == 0;
    }
    if (n >= 4) {
        uint32_t a1, a2, b1, b2;
        memcpy(&a1, a, 4); memcpy(&a2, a + n - 4, 4); memcpy(&b1, b, 4); memcpy(&b2, b + n - 4, 4);
        return ((a1 ^ b1) | (a2 ^ b2)) == 0;
    }
    return n == 0 || (a[0] == b[0] && a[n / 2] == b[n / 2] && a[n - 1] == b[n - 1]);
}
static inline bool cs_str_eq(cs_str *a, cs_str *b) { return a == b || (a->len == b->len && cs_bytes_eq(a->d, b->d, a->len)); }
static inline int cs_str_cmp(cs_str *a, cs_str *b) {
    int64_t n = a->len < b->len ? a->len : b->len;
    int c = memcmp(a->d, b->d, (size_t)n);
    if (c) return c < 0 ? -1 : 1;
    return a->len < b->len ? -1 : a->len > b->len;
}
static inline uint64_t cs_hash_bytes(const uint8_t *p, int64_t n) {
    uint64_t h = 0x9e3779b97f4a7c15ull ^ (uint64_t)n;
    while (n >= 8) {
        uint64_t k;
        memcpy(&k, p, 8);
        h = (h ^ k) * 0xff51afd7ed558ccdull;
        h ^= h >> 32;
        p += 8;
        n -= 8;
    }
    uint64_t k = 0;         // the last 0 to 7 bytes, the first in the lowest byte (without a call to memcpy)
    if (n >= 4) {
        uint32_t lo, hi;
        memcpy(&lo, p, 4);
        memcpy(&hi, p + n - 4, 4);
        k = lo | (uint64_t)hi >> (8 * (8 - n)) << 32;
    } else if (n > 0) k = (uint64_t)p[0] | (uint64_t)p[n / 2] << (8 * (n / 2)) | (uint64_t)p[n - 1] << (8 * (n - 1));
    h = (h ^ k) * 0xc4ceb9fe1a85ec53ull;
    h ^= h >> 29;
    return h;
}
static inline uint64_t cs_hash_u64(uint64_t x) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdull; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ull; x ^= x >> 33;
    return x;
}
// (Two threads may work the hash of the same text out at the same moment: both write the same number.)
static inline uint64_t cs_str_hash(cs_str *s) {
    uint64_t h = __atomic_load_n(&s->hash, __ATOMIC_RELAXED);
    if (__builtin_expect(h == 0, 0)) {
        h = cs_hash_bytes(s->d, s->len);
        if (h == 0) h = 1;
        __atomic_store_n(&s->hash, h, __ATOMIC_RELAXED);
    }
    return h;
}
static inline bool cs_is_char_start(cs_str *s, int64_t i) { return i >= s->len || (s->d[i] & 0xC0) != 0x80; }
static cs_str *cs_str_slice(cs_str *s, int64_t a, int64_t b, int loc, bool checked) {
    if (checked) {
        if (a < 0 || b < a || b > s->len) cs_stop_slice(a, b, s->len, loc, true);
        if (!cs_is_char_start(s, a) || !cs_is_char_start(s, b)) cs_stopf(loc, "slice %" PRId64 " to %" PRId64 " splits a character", a, b);
    }
    return cs_str_new(s->d + a, b - a);
}
static bool cs_str_contains(cs_str *s, cs_str *sub) {
    if (sub->len == 0) return true;
    if (sub->len > s->len) return false;
    return memmem(s->d, (size_t)s->len, sub->d, (size_t)sub->len) != NULL;
}
static inline int64_t cs_str_charlen(cs_str *s, int64_t i) {
    uint8_t c = s->d[i];
    int64_t n = c < 0x80 ? 1 : c >= 0xF0 ? 4 : c >= 0xE0 ? 3 : c >= 0xC0 ? 2 : 1;
    return i + n > s->len ? s->len - i : n;
}
static inline uint32_t cs_str_decode(cs_str *s, int64_t i) {
    uint8_t c = s->d[i];
    if (c < 0x80) return c;
    int64_t n = cs_str_charlen(s, i);
    uint32_t v = n == 4 ? (c & 0x07u) : n == 3 ? (c & 0x0Fu) : n == 2 ? (c & 0x1Fu) : c;
    for (int64_t k = 1; k < n; k++) v = (v << 6) | (s->d[i + k] & 0x3Fu);
    // text read from outside need not be valid UTF-8; bytes that are not a character read as U+FFFD
    if (__builtin_expect(v > 0x10FFFF || (v >= 0xD800 && v <= 0xDFFF) || (n == 1 && c >= 0x80), 0)) return 0xFFFD;
    return v;
}
static int cs_utf8_encode(uint32_t c, char *out) {
    if (c < 0x80) { out[0] = (char)c; return 1; }
    if (c < 0x800) { out[0] = (char)(0xC0 | (c >> 6)); out[1] = (char)(0x80 | (c & 0x3F)); return 2; }
    if (c < 0x10000) { out[0] = (char)(0xE0 | (c >> 12)); out[1] = (char)(0x80 | ((c >> 6) & 0x3F)); out[2] = (char)(0x80 | (c & 0x3F)); return 3; }
    out[0] = (char)(0xF0 | (c >> 18)); out[1] = (char)(0x80 | ((c >> 12) & 0x3F)); out[2] = (char)(0x80 | ((c >> 6) & 0x3F)); out[3] = (char)(0x80 | (c & 0x3F));
    return 4;
}
static cs_str *cs_str_from_char(uint32_t c) {
    char buf[4];
    int n = cs_utf8_encode(c, buf);
    return cs_str_new(buf, n);
}

// ---------------------------------------------------------------- text forms of values

// The digits are worked out here: a program turns numbers into text all the time, and
// snprintf takes several times as long over it.
static void cs_show_u64(cs_buf *b, uint64_t v) {
    char tmp[24];
    int n = sizeof tmp;
    do { tmp[--n] = (char)('0' + v % 10); v /= 10; } while (v);
    cs_buf_put(b, tmp + n, (int64_t)sizeof tmp - n);
}
static void cs_show_int(cs_buf *b, int64_t v) {
    char tmp[24];
    int n = sizeof tmp;
    uint64_t u = v < 0 ? 0 - (uint64_t)v : (uint64_t)v;
    do { tmp[--n] = (char)('0' + u % 10); u /= 10; } while (u);
    if (v < 0) tmp[--n] = '-';
    cs_buf_put(b, tmp + n, (int64_t)sizeof tmp - n);
}
static void cs_show_hex(cs_buf *b, uint64_t v) {
    char tmp[24];
    int n = snprintf(tmp, sizeof tmp, "%" PRIx64, v);
    cs_buf_put(b, tmp, n);
}
// The shortest text that reads back as the same number, in the form Python's repr gives.
static void cs_show_float(cs_buf *b, double d) {
    if (isnan(d)) { cs_buf_puts(b, "nan"); return; }
    if (isinf(d)) { cs_buf_puts(b, d > 0 ? "inf" : "-inf"); return; }
    char e[40];
    for (int p = 0; p < 17; p++) {
        snprintf(e, sizeof e, "%.*e", p, d);
        if (strtod(e, NULL) == d) break;
    }
    char digits[24];
    int nd = 0;
    const char *s = e;
    bool neg = false;
    if (*s == '-') { neg = true; s++; }
    for (; *s && *s != 'e'; s++) if (*s != '.') digits[nd++] = *s;
    int ex = atoi(s + 1);
    while (nd > 1 && digits[nd - 1] == '0') nd--;
    if (neg) cs_buf_putc(b, '-');
    if (ex >= -4 && ex < 16) {
        if (ex >= 0) {
            for (int i = 0; i <= ex; i++) cs_buf_putc(b, i < nd ? digits[i] : '0');
            cs_buf_putc(b, '.');
            if (nd > ex + 1) cs_buf_put(b, digits + ex + 1, nd - ex - 1);
            else cs_buf_putc(b, '0');
        } else {
            cs_buf_puts(b, "0.");
            for (int i = 0; i < -ex - 1; i++) cs_buf_putc(b, '0');
            cs_buf_put(b, digits, nd);
        }
    } else {
        cs_buf_putc(b, digits[0]);
        if (nd > 1) { cs_buf_putc(b, '.'); cs_buf_put(b, digits + 1, nd - 1); }
        char tmp[16];
        int n = snprintf(tmp, sizeof tmp, "e%c%02d", ex < 0 ? '-' : '+', ex < 0 ? -ex : ex);
        cs_buf_put(b, tmp, n);
    }
}
static void cs_show_fixed(cs_buf *b, double d, int prec) {
    char tmp[400];
    int n = snprintf(tmp, sizeof tmp, "%.*f", prec, d);
    if (n > (int)sizeof tmp - 1) n = (int)sizeof tmp - 1;
    cs_buf_put(b, tmp, n);
}
static inline void cs_show_bool(cs_buf *b, bool v) { cs_buf_puts(b, v ? "true" : "false"); }
static void cs_show_char(cs_buf *b, uint32_t c, bool quoted) {
    char u[4];
    if (!quoted) { cs_buf_put(b, u, cs_utf8_encode(c, u)); return; }
    cs_buf_putc(b, '\'');
    if (c == '\'' || c == '\\') { cs_buf_putc(b, '\\'); cs_buf_putc(b, (char)c); }
    else if (c == '\n') cs_buf_puts(b, "\\n");
    else if (c == '\r') cs_buf_puts(b, "\\r");
    else if (c == '\t') cs_buf_puts(b, "\\t");
    else cs_buf_put(b, u, cs_utf8_encode(c, u));
    cs_buf_putc(b, '\'');
}
static void cs_show_str(cs_buf *b, cs_str *s, bool quoted) {
    if (!quoted) { cs_buf_put(b, (const char *)s->d, s->len); return; }
    cs_buf_putc(b, '"');
    for (int64_t i = 0; i < s->len; i++) {
        uint8_t c = s->d[i];
        if (c == '"' || c == '\\') { cs_buf_putc(b, '\\'); cs_buf_putc(b, (char)c); }
        else if (c == '\n') cs_buf_puts(b, "\\n");
        else if (c == '\r') cs_buf_puts(b, "\\r");
        else if (c == '\t') cs_buf_puts(b, "\\t");
        else cs_buf_putc(b, (char)c);
    }
    cs_buf_putc(b, '"');
}
// Pad what was written since `start` to `width` columns.
static void cs_pad(cs_buf *b, int64_t start, int64_t width, bool left) {
    int64_t n = 0;
    for (int64_t i = start; i < b->len; i++) if (((uint8_t)b->p[i] & 0xC0) != 0x80) n++;
    if (n >= width) return;
    int64_t pad = width - n;
    cs_buf_need(b, pad);
    if (left) memset(b->p + b->len, ' ', (size_t)pad);
    else {
        memmove(b->p + start + pad, b->p + start, (size_t)(b->len - start));
        memset(b->p + start, ' ', (size_t)pad);
    }
    b->len += pad;
}

// ---------------------------------------------------------------- describing element types

typedef struct cs_tdesc {
    int64_t size;
    void (*retain)(void *slot);
    void (*release)(void *slot);
    bool (*eq)(const void *a, const void *b);
    uint64_t (*hash)(const void *a);
    void (*show)(cs_buf *b, const void *a, bool quoted);
    int (*cmp)(const void *a, const void *b);
} cs_tdesc;

// ---------------------------------------------------------------- the values in a stop's note

// Adds one value to the note a stop prints: the label ("`lo` is ") and the value's text form.
// Text longer than about 40 bytes is cut where a character and an escape are whole, and `...`
// after the closing quote says so. Four values at most; the place stops right after.
static void cs_note_put(const char *s, int64_t n) {
    int64_t room = (int64_t)sizeof cs_note.text - cs_note.len;
    if (n > room) n = room;
    if (n > 0) { memcpy(cs_note.text + cs_note.len, s, (size_t)n); cs_note.len += (int)n; }
}
static void cs_note_add(const char *label, const char *v, int64_t n) {
    if (cs_note.n == 4) return;
    if (cs_note.n++) cs_note_put(", ", 2);
    cs_note_put(label, (int64_t)strlen(label));
    if (n <= 48) { cs_note_put(v, n); return; }
    int64_t cut = 40;
    while (cut > 1 && ((uint8_t)v[cut] & 0xC0) == 0x80) cut--;
    int64_t slashes = 0;
    while (cut - 1 - slashes > 0 && v[cut - 1 - slashes] == '\\') slashes++;
    if (slashes & 1) cut--;
    cs_note_put(v, cut);
    cs_note_put(v[0] == '"' ? "\"..." : "...", v[0] == '"' ? 4 : 3);
}
static __attribute__((cold, noinline)) void cs_note_val(const char *label, const cs_tdesc *td, const void *p) {
    cs_buf b = {0};
    td->show(&b, p, true);
    cs_note_add(label, b.p ? b.p : "", b.len);
    cs_buf_free(&b);
}

// ---------------------------------------------------------------- lists

typedef struct cs_list { int64_t rc; int64_t len; int64_t cap; void *data; } cs_list;

static inline cs_list *cs_list_retain(cs_list *l) { if (l && CS_RC(l) >= 0) CS_RC_INC(l); return l; }
static cs_list *cs_list_new(const cs_tdesc *td, int64_t cap) {
    cs_list *l = cs_small_alloc(sizeof *l);
    l->rc = 1;
    l->len = 0;
    l->cap = cap;
    l->data = cap ? cs_alloc_data((size_t)(cap * td->size)) : NULL;
    return l;
}
static void cs_list_free(cs_list *l, const cs_tdesc *td) {
    if (td->release) for (int64_t i = 0; i < l->len; i++) td->release((char *)l->data + i * td->size);
    free(l->data);
    cs_small_free(l, sizeof *l);
}
static inline void cs_list_release(cs_list *l, const cs_tdesc *td) { if (l && CS_RC(l) > 0 && CS_RC_DEC0(l)) cs_list_free(l, td); }
static cs_list *cs_list_copy(cs_list *l, const cs_tdesc *td, int64_t extra) {
    cs_list *n = cs_list_new(td, l->len + extra);
    if (l->len) memcpy(n->data, l->data, (size_t)(l->len * td->size));
    n->len = l->len;
    if (td->retain) for (int64_t i = 0; i < n->len; i++) td->retain((char *)n->data + i * td->size);
    return n;
}
// Make *pl safe to change in place: if anything else shares the storage, take a private copy.
static inline void cs_list_unique(cs_list **pl, const cs_tdesc *td) {
    cs_list *l = *pl;
    if (__builtin_expect(CS_RC(l) != 1, 0)) {
        cs_list *n = cs_list_copy(l, td, 0);
        cs_list_release(l, td);
        *pl = n;
    }
}
static void cs_list_grow(cs_list *l, const cs_tdesc *td, int64_t need) {
    int64_t nc = l->cap ? l->cap * 2 : 4;
    while (nc < need) nc *= 2;
    void *nd = realloc(l->data, (size_t)(nc * td->size));
    if (!nd) cs_stopf(-1, "out of memory");
    l->data = nd;
    l->cap = nc;
}
// Reserve room for one more element and return its slot; the caller stores into it.
static inline void *cs_list_push_slot(cs_list **pl, const cs_tdesc *td) {
    cs_list_unique(pl, td);
    cs_list *l = *pl;
    if (__builtin_expect(l->len == l->cap, 0)) cs_list_grow(l, td, l->len + 1);
    return (char *)l->data + (l->len++) * td->size;
}
// Add all of b's elements at the end of *pl.
static void cs_list_extend(cs_list **pl, cs_list *b, const cs_tdesc *td) {
    int64_t n = b->len;
    if (n == 0) return;
    cs_list_unique(pl, td);
    cs_list *l = *pl;
    if (l->len + n > l->cap) cs_list_grow(l, td, l->len + n);
    char *dst = (char *)l->data + l->len * td->size;
    memcpy(dst, b->data, (size_t)(n * td->size));
    if (td->retain) for (int64_t i = 0; i < n; i++) td->retain(dst + i * td->size);
    l->len += n;
}
static void cs_list_pop(cs_list **pl, const cs_tdesc *td, void *out, int loc) {
    cs_list_unique(pl, td);
    cs_list *l = *pl;
    if (l->len == 0) cs_stopf(loc, "the list is empty");
    l->len--;
    memcpy(out, (char *)l->data + l->len * td->size, (size_t)td->size);
}
static void *cs_list_insert_slot(cs_list **pl, const cs_tdesc *td, int64_t i, int loc) {
    cs_list_unique(pl, td);
    cs_list *l = *pl;
    if (i < 0 || i > l->len) cs_stop_index(i, l->len, loc, false);
    if (l->len == l->cap) cs_list_grow(l, td, l->len + 1);
    char *base = l->data;
    memmove(base + (i + 1) * td->size, base + i * td->size, (size_t)((l->len - i) * td->size));
    l->len++;
    return base + i * td->size;
}
static void cs_list_remove_at(cs_list **pl, const cs_tdesc *td, int64_t i, void *out, int loc) {
    cs_list_unique(pl, td);
    cs_list *l = *pl;
    if (i < 0 || i >= l->len) cs_stop_index(i, l->len, loc, false);
    char *base = l->data;
    memcpy(out, base + i * td->size, (size_t)td->size);
    memmove(base + i * td->size, base + (i + 1) * td->size, (size_t)((l->len - i - 1) * td->size));
    l->len--;
}
static void cs_list_clear(cs_list **pl, const cs_tdesc *td) {
    cs_list *l = *pl;
    if (CS_RC(l) != 1) { cs_list_release(l, td); *pl = cs_list_new(td, 0); return; }
    if (td->release) for (int64_t i = 0; i < l->len; i++) td->release((char *)l->data + i * td->size);
    l->len = 0;
}
static cs_list *cs_list_concat(cs_list *a, cs_list *b, const cs_tdesc *td) {
    cs_list *n = cs_list_copy(a, td, b->len);
    if (b->len) memcpy((char *)n->data + a->len * td->size, b->data, (size_t)(b->len * td->size));
    if (td->retain) for (int64_t i = 0; i < b->len; i++) td->retain((char *)n->data + (a->len + i) * td->size);
    n->len = a->len + b->len;
    return n;
}
static cs_list *cs_list_repeat(cs_list *a, int64_t k, const cs_tdesc *td, int loc) {
    if (k < 0) cs_stopf(loc, "cannot repeat a list %" PRId64 " times", k);
    __int128 total = (__int128)a->len * k;
    if (total > (__int128)1 << 40) cs_stopf(-1, "out of memory");
    cs_list *n = cs_list_new(td, (int64_t)total);
    char *dst = n->data;
    const char *src = a->data;
    size_t unit = (size_t)(a->len * td->size), bytes = unit * (size_t)k;
    if (bytes) {
        if (unit == 1) memset(dst, src[0], bytes);
        else {
            // copy one block, then keep doubling what is there
            memcpy(dst, src, unit);
            size_t filled = unit;
            while (filled < bytes) {
                size_t c = filled < bytes - filled ? filled : bytes - filled;
                memcpy(dst + filled, dst, c);
                filled += c;
            }
        }
    }
    n->len = (int64_t)total;
    if (td->retain) for (int64_t i = 0; i < n->len; i++) td->retain((char *)n->data + i * td->size);
    return n;
}
static cs_list *cs_list_slice(cs_list *a, int64_t lo, int64_t hi, const cs_tdesc *td, int loc, bool checked) {
    if (checked && (lo < 0 || hi < lo || hi > a->len)) cs_stop_slice(lo, hi, a->len, loc, false);
    cs_list *n = cs_list_new(td, hi - lo);
    if (hi > lo) memcpy(n->data, (char *)a->data + lo * td->size, (size_t)((hi - lo) * td->size));
    n->len = hi - lo;
    if (td->retain) for (int64_t i = 0; i < n->len; i++) td->retain((char *)n->data + i * td->size);
    return n;
}
static bool cs_list_eq(cs_list *a, cs_list *b, const cs_tdesc *td) {
    if (a == b) return true;
    if (a->len != b->len) return false;
    for (int64_t i = 0; i < a->len; i++)
        if (!td->eq((char *)a->data + i * td->size, (char *)b->data + i * td->size)) return false;
    return true;
}
static bool cs_list_contains(cs_list *a, const void *v, const cs_tdesc *td) {
    for (int64_t i = 0; i < a->len; i++) if (td->eq((char *)a->data + i * td->size, v)) return true;
    return false;
}
static uint64_t cs_list_hash(cs_list *a, const cs_tdesc *td) {
    uint64_t h = 0x9e3779b97f4a7c15ull;
    for (int64_t i = 0; i < a->len; i++) h = cs_hash_u64(h ^ td->hash((char *)a->data + i * td->size));
    return h;
}
static int cs_list_cmp(cs_list *a, cs_list *b, const cs_tdesc *td) {
    int64_t n = a->len < b->len ? a->len : b->len;
    for (int64_t i = 0; i < n; i++) {
        int c = td->cmp((char *)a->data + i * td->size, (char *)b->data + i * td->size);
        if (c) return c;
    }
    return a->len < b->len ? -1 : a->len > b->len;
}
static void cs_list_show(cs_buf *b, cs_list *a, const cs_tdesc *td) {
    cs_buf_putc(b, '[');
    for (int64_t i = 0; i < a->len; i++) {
        if (i) cs_buf_puts(b, ", ");
        td->show(b, (char *)a->data + i * td->size, true);
    }
    cs_buf_putc(b, ']');
}

// ---------------------------------------------------------------- maps and sets
// Entries are kept in the order they were first added. A set is a map with no values.

typedef struct cs_map {
    int64_t rc;
    int64_t count;      // live entries
    int64_t used;       // entry slots handed out, including removed ones
    int64_t ecap;
    int64_t icap;       // size of the index table (a power of two), 0 when empty
    int32_t *index;     // entry number + 1, or 0 for empty
    uint8_t *entries;
} cs_map;

static inline int64_t cs_al8(int64_t n) { return (n + 7) & ~(int64_t)7; }
static inline int64_t cs_map_esize(const cs_tdesc *kd, const cs_tdesc *vd) { return 16 + cs_al8(kd->size) + (vd ? cs_al8(vd->size) : 0); }
static inline uint8_t *cs_map_entry(cs_map *m, int64_t i, const cs_tdesc *kd, const cs_tdesc *vd) { return m->entries + i * cs_map_esize(kd, vd); }
#define CS_E_HASH(e) (*(uint64_t *)(e))
#define CS_E_LIVE(e) (*(uint8_t *)((e) + 8))
#define CS_E_KEY(e) ((void *)((e) + 16))
#define CS_E_VAL(e, kd) ((void *)((e) + 16 + cs_al8((kd)->size)))

static inline cs_map *cs_map_retain(cs_map *m) { if (m && CS_RC(m) >= 0) CS_RC_INC(m); return m; }
static cs_map *cs_map_new(void) { cs_map *m = cs_small_alloc0(sizeof *m); m->rc = 1; return m; }
static void cs_map_free(cs_map *m, const cs_tdesc *kd, const cs_tdesc *vd) {
    for (int64_t i = 0; i < m->used; i++) {
        uint8_t *e = cs_map_entry(m, i, kd, vd);
        if (!CS_E_LIVE(e)) continue;
        if (kd->release) kd->release(CS_E_KEY(e));
        if (vd && vd->release) vd->release(CS_E_VAL(e, kd));
    }
    free(m->index);
    free(m->entries);
    cs_small_free(m, sizeof *m);
}
static inline void cs_map_release(cs_map *m, const cs_tdesc *kd, const cs_tdesc *vd) { if (m && CS_RC(m) > 0 && CS_RC_DEC0(m)) cs_map_free(m, kd, vd); }
static inline int64_t cs_map_cap(cs_map *m) { return m->used; }
static inline bool cs_map_live(cs_map *m, int64_t i, const cs_tdesc *kd, const cs_tdesc *vd) { return CS_E_LIVE(cs_map_entry(m, i, kd, vd)); }
static inline void *cs_map_key_at(cs_map *m, int64_t i, const cs_tdesc *kd, const cs_tdesc *vd) { return CS_E_KEY(cs_map_entry(m, i, kd, vd)); }
static inline void *cs_map_val_at(cs_map *m, int64_t i, const cs_tdesc *kd, const cs_tdesc *vd) { return CS_E_VAL(cs_map_entry(m, i, kd, vd), kd); }

static void cs_map_reindex(cs_map *m, const cs_tdesc *kd, const cs_tdesc *vd, int64_t icap) {
    free(m->index);
    m->index = cs_alloc0((size_t)icap * sizeof(int32_t));
    m->icap = icap;
    for (int64_t i = 0; i < m->used; i++) {
        uint8_t *e = cs_map_entry(m, i, kd, vd);
        if (!CS_E_LIVE(e)) continue;
        uint64_t pos = CS_E_HASH(e) & (uint64_t)(icap - 1);
        while (m->index[pos]) pos = (pos + 1) & (uint64_t)(icap - 1);
        m->index[pos] = (int32_t)(i + 1);
    }
}
// Room for one more entry: squeeze out removed entries or grow.
static void cs_map_make_room(cs_map *m, const cs_tdesc *kd, const cs_tdesc *vd) {
    int64_t es = cs_map_esize(kd, vd);
    if (m->used == m->ecap) {
        if (m->count < m->used - m->used / 4 && m->used > 8) {
            int64_t j = 0;
            for (int64_t i = 0; i < m->used; i++) {
                uint8_t *e = m->entries + i * es;
                if (!CS_E_LIVE(e)) continue;
                if (i != j) memcpy(m->entries + j * es, e, (size_t)es);
                j++;
            }
            m->used = j;
        } else {
            int64_t nc = m->ecap ? m->ecap * 2 : 8;
            if (nc > INT32_MAX - 2) cs_stopf(-1, "out of memory");
            uint8_t *ne = realloc(m->entries, (size_t)(nc * es));
            if (!ne) cs_stopf(-1, "out of memory");
            m->entries = ne;
            m->ecap = nc;
        }
        int64_t icap = 16;
        while (icap < m->ecap * 2) icap *= 2;
        cs_map_reindex(m, kd, vd, icap);
    }
}
static cs_map *cs_map_copy(cs_map *m, const cs_tdesc *kd, const cs_tdesc *vd) {
    cs_map *n = cs_map_new();
    int64_t es = cs_map_esize(kd, vd);
    if (m->used) {
        n->entries = cs_alloc((size_t)(m->ecap * es));
        n->ecap = m->ecap;
        int64_t j = 0;
        for (int64_t i = 0; i < m->used; i++) {
            uint8_t *e = m->entries + i * es;
            if (!CS_E_LIVE(e)) continue;
            uint8_t *d = n->entries + j * es;
            memcpy(d, e, (size_t)es);
            if (kd->retain) kd->retain(CS_E_KEY(d));
            if (vd && vd->retain) vd->retain(CS_E_VAL(d, kd));
            j++;
        }
        n->used = n->count = j;
        cs_map_reindex(n, kd, vd, m->icap ? m->icap : 16);
    }
    return n;
}
static inline void cs_map_unique(cs_map **pm, const cs_tdesc *kd, const cs_tdesc *vd) {
    cs_map *m = *pm;
    if (__builtin_expect(CS_RC(m) != 1, 0)) {
        cs_map *n = cs_map_copy(m, kd, vd);
        cs_map_release(m, kd, vd);
        *pm = n;
    }
}
// Entry number for the key, or -1.
static int64_t cs_map_lookup(cs_map *m, const void *key, uint64_t h, const cs_tdesc *kd, const cs_tdesc *vd) {
    if (!m->icap) return -1;
    uint64_t mask = (uint64_t)(m->icap - 1), pos = h & mask;
    for (;;) {
        int32_t ix = m->index[pos];
        if (!ix) return -1;
        uint8_t *e = cs_map_entry(m, ix - 1, kd, vd);
        if (CS_E_LIVE(e) && CS_E_HASH(e) == h && kd->eq(CS_E_KEY(e), key)) return ix - 1;
        pos = (pos + 1) & mask;
    }
}
static inline bool cs_map_has(cs_map *m, const void *key, const cs_tdesc *kd, const cs_tdesc *vd) {
    return cs_map_lookup(m, key, kd->hash(key), kd, vd) >= 0;
}
// The value slot for the key, or NULL.
static inline void *cs_map_find(cs_map *m, const void *key, const cs_tdesc *kd, const cs_tdesc *vd) {
    int64_t i = cs_map_lookup(m, key, kd->hash(key), kd, vd);
    return i < 0 ? NULL : CS_E_VAL(cs_map_entry(m, i, kd, vd), kd);
}
static void *cs_map_get(cs_map *m, const void *key, const cs_tdesc *kd, const cs_tdesc *vd, int loc) {
    void *v = cs_map_find(m, key, kd, vd);
    if (__builtin_expect(!v, 0)) {
        cs_buf b;
        b.p = NULL; b.len = b.cap = 0;
        kd->show(&b, key, true);
        cs_buf_putc(&b, 0);
        cs_stopf(loc, "key %s is not in the map", b.p);
    }
    return v;
}
// The value slot for the key, adding the key (its bytes are moved in) if it is new.
static void *cs_map_put(cs_map **pm, const void *key, const cs_tdesc *kd, const cs_tdesc *vd, bool *existed) {
    cs_map_unique(pm, kd, vd);
    cs_map *m = *pm;
    uint64_t h = kd->hash(key);
    int64_t i = cs_map_lookup(m, key, h, kd, vd);
    if (i >= 0) { *existed = true; return CS_E_VAL(cs_map_entry(m, i, kd, vd), kd); }
    *existed = false;
    cs_map_make_room(m, kd, vd);
    uint8_t *e = cs_map_entry(m, m->used, kd, vd);
    CS_E_HASH(e) = h;
    memset(e + 8, 0, 8);
    CS_E_LIVE(e) = 1;
    memcpy(CS_E_KEY(e), key, (size_t)kd->size);
    uint64_t mask = (uint64_t)(m->icap - 1), pos = h & mask;
    while (m->index[pos]) pos = (pos + 1) & mask;
    m->index[pos] = (int32_t)(m->used + 1);
    m->used++;
    m->count++;
    return CS_E_VAL(e, kd);
}
// The value slot for a key that is not in the map, added for a change made through `m[k]`
// (SPEC 4.5). The map keeps a copy of the key; the caller keeps its own and fills the slot.
static void *cs_map_add(cs_map **pm, const void *key, const cs_tdesc *kd, const cs_tdesc *vd) {
    bool existed;
    void *slot = cs_map_put(pm, key, kd, vd, &existed);
    if (kd->retain) kd->retain((void *)key);
    return slot;
}
static void cs_map_remove(cs_map **pm, const void *key, const cs_tdesc *kd, const cs_tdesc *vd) {
    cs_map *m = *pm;
    uint64_t h = kd->hash(key);
    if (cs_map_lookup(m, key, h, kd, vd) < 0) return;
    cs_map_unique(pm, kd, vd);
    m = *pm;
    int64_t i = cs_map_lookup(m, key, h, kd, vd);
    uint8_t *e = cs_map_entry(m, i, kd, vd);
    CS_E_LIVE(e) = 0;
    if (kd->release) kd->release(CS_E_KEY(e));
    if (vd && vd->release) vd->release(CS_E_VAL(e, kd));
    m->count--;
    // the index keeps pointing at the dead entry; lookups skip it, and it goes away at the next rebuild
}
static void cs_map_clear(cs_map **pm, const cs_tdesc *kd, const cs_tdesc *vd) {
    cs_map_release(*pm, kd, vd);
    *pm = cs_map_new();
}
static bool cs_map_eq(cs_map *a, cs_map *b, const cs_tdesc *kd, const cs_tdesc *vd) {
    if (a == b) return true;
    if (a->count != b->count) return false;
    for (int64_t i = 0; i < a->used; i++) {
        uint8_t *e = cs_map_entry(a, i, kd, vd);
        if (!CS_E_LIVE(e)) continue;
        int64_t j = cs_map_lookup(b, CS_E_KEY(e), CS_E_HASH(e), kd, vd);
        if (j < 0) return false;
        if (vd && !vd->eq(CS_E_VAL(e, kd), CS_E_VAL(cs_map_entry(b, j, kd, vd), kd))) return false;
    }
    return true;
}
static uint64_t cs_map_hash(cs_map *a, const cs_tdesc *kd, const cs_tdesc *vd) {
    uint64_t h = 0;
    for (int64_t i = 0; i < a->used; i++) {
        uint8_t *e = cs_map_entry(a, i, kd, vd);
        if (!CS_E_LIVE(e)) continue;
        uint64_t x = CS_E_HASH(e);
        if (vd) x = cs_hash_u64(x ^ vd->hash(CS_E_VAL(e, kd)));
        h += cs_hash_u64(x);
    }
    return h;
}
static void cs_map_show(cs_buf *b, cs_map *a, const cs_tdesc *kd, const cs_tdesc *vd) {
    cs_buf_putc(b, '{');
    bool first = true;
    for (int64_t i = 0; i < a->used; i++) {
        uint8_t *e = cs_map_entry(a, i, kd, vd);
        if (!CS_E_LIVE(e)) continue;
        if (!first) cs_buf_puts(b, ", ");
        first = false;
        kd->show(b, CS_E_KEY(e), true);
        if (vd) { cs_buf_puts(b, ": "); vd->show(b, CS_E_VAL(e, kd), true); }
    }
    cs_buf_putc(b, '}');
}

// ---------------------------------------------------------------- function values, objects, interfaces

typedef struct __attribute__((may_alias)) cs_closure { int64_t rc; void *fn; void (*drop)(struct cs_closure *); size_t size; } cs_closure;
static inline cs_closure *cs_clo_retain(cs_closure *c) { if (c && CS_RC(c) >= 0) CS_RC_INC(c); return c; }
static inline void cs_clo_release(cs_closure *c) {
    if (c && CS_RC(c) > 0 && CS_RC_DEC0(c)) { if (c->drop) c->drop(c); cs_small_free(c, c->size); }
}

// A stream: the saved state of a generator. `state` is 0 before the first value, the
// number of the `yield` it is paused at, -1 when finished, -2 while its body is running.
typedef struct __attribute__((may_alias)) cs_gen {
    int64_t rc;
    bool (*resume)(struct cs_gen *, void *out);
    void (*drop)(struct cs_gen *);
    size_t size;
    int32_t state;
} cs_gen;
static inline cs_gen *cs_gen_new(size_t size, bool (*resume)(cs_gen *, void *), void (*drop)(cs_gen *)) {
    cs_gen *g = (cs_gen *)cs_small_alloc(size);
    memset(g, 0, size);
    g->rc = 1;
    g->resume = resume;
    g->drop = drop;
    g->size = size;
    return g;
}
static inline cs_gen *cs_gen_retain(cs_gen *g) { if (g) CS_RC_INC(g); return g; }
static inline void cs_gen_release(cs_gen *g) {
    if (g && CS_RC_DEC0(g)) { g->drop(g); cs_small_free(g, g->size); }
}
static inline bool cs_gen_next(cs_gen *g, void *out, int loc) {
    if (__builtin_expect(g->state < 0, 0)) {
        if (g->state == -2) cs_stopf(loc, "a `seq` was asked for its next value while it was still working out the previous one");
        return false;
    }
    if (cs_trace_on) {
        // the stream's own code runs now: a stop inside it is traced back to where it was asked
        CS_TRACE_IN(loc);
        bool more = g->resume(g, out);
        CS_TRACE_OUT();
        return more;
    }
    return g->resume(g, out);
}

typedef struct { int id; const void *const *tab; } cs_itab_entry;
typedef struct cs_class {
    const struct cs_class *parent;
    const char *name;
    void (*drop)(void *obj);
    void (*show)(cs_buf *b, void *obj);
    const void *const *vtable;
    const cs_itab_entry *itabs;
    int nitabs;
    size_t size;
#ifdef CS_LEAK_CHECK
    int64_t *live;              // how many objects of exactly this class exist
#endif
} cs_class;
// With --leak-check, objects are counted as they are made and released.
#ifdef CS_LEAK_CHECK
#define CS_LEAK_NEW(c) ((void)__atomic_fetch_add((c)->live, 1, __ATOMIC_RELAXED))
#define CS_LEAK_FREE(c) ((void)__atomic_fetch_sub((c)->live, 1, __ATOMIC_RELAXED))
typedef struct { const char *name; int64_t *live; } cs_leak_ent;
static void cs_leak_report(const cs_leak_ent *tab, int n) {
    int64_t total = 0;
    for (int i = 0; i < n; i++) total += *tab[i].live;
    fflush(stdout);
    if (total == 0) { fprintf(stderr, "leak check: every object was released\n"); return; }
    fprintf(stderr, "leak check: %" PRId64 " object%s still alive at the end of the program\n", total, total == 1 ? " is" : "s are");
    for (int i = 0; i < n; i++)
        if (*tab[i].live) fprintf(stderr, "  %" PRId64 " of class %s\n", *tab[i].live, tab[i].name);
    fprintf(stderr, "objects that refer to each other in a loop are never released; mark one direction `weak`\n");
}
#else
#define CS_LEAK_NEW(c) ((void)0)
#define CS_LEAK_FREE(c) ((void)0)
#endif
// A weak cell stands between a `weak` field and the object it refers to. The object
// knows its cell and empties it when the object is released.
#ifdef CS_WEAK
typedef struct cs_weak { int64_t rc; struct cs_obj *obj; } cs_weak;
typedef struct __attribute__((may_alias)) cs_obj { int64_t rc; const cs_class *cls; cs_weak *wk; } cs_obj;
#ifdef CS_PARALLEL
static pthread_mutex_t cs_weak_mu = PTHREAD_MUTEX_INITIALIZER;
#define CS_WEAK_LOCK() do { if (CS_PAR_ON) pthread_mutex_lock(&cs_weak_mu); } while (0)
#define CS_WEAK_UNLOCK() do { if (CS_PAR_ON) pthread_mutex_unlock(&cs_weak_mu); } while (0)
#else
#define CS_WEAK_LOCK() ((void)0)
#define CS_WEAK_UNLOCK() ((void)0)
#endif
static inline cs_weak *cs_weak_retain(cs_weak *w) { if (w) CS_RC_INC(w); return w; }
static inline void cs_weak_release(cs_weak *w) { if (w && CS_RC_DEC0(w)) cs_small_free(w, sizeof *w); }
// The cell for an object (made the first time it is asked for), or NULL for no object.
static cs_weak *cs_weak_of(cs_obj *o) {
    if (!o) return NULL;
    CS_WEAK_LOCK();
    if (!o->wk) {
        cs_weak *w = cs_small_alloc(sizeof *w);
        w->rc = 1;                  // held by the object itself
        w->obj = o;
        o->wk = w;
    }
    cs_weak *w = cs_weak_retain(o->wk);
    CS_WEAK_UNLOCK();
    return w;
}
// The object, held for the caller, or NULL if it is gone.
static cs_obj *cs_weak_get(cs_weak *w) {
    if (!w) return NULL;
    CS_WEAK_LOCK();
    cs_obj *o = w->obj;
    if (o) {
        // an object another task is releasing right now must not be brought back
        int64_t r = __atomic_load_n(&o->rc, __ATOMIC_RELAXED);
        while (r > 0 && !__atomic_compare_exchange_n(&o->rc, &r, r + 1, true, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) { }
        if (r <= 0) o = NULL;
    }
    CS_WEAK_UNLOCK();
    return o;
}
static inline void cs_weak_gone(cs_obj *o) {
    if (o->wk) {
        CS_WEAK_LOCK();
        o->wk->obj = NULL;
        CS_WEAK_UNLOCK();
        cs_weak_release(o->wk);
    }
}
#else
typedef struct __attribute__((may_alias)) cs_obj { int64_t rc; const cs_class *cls; } cs_obj;
#define cs_weak_gone(o) ((void)0)
#endif
static inline cs_obj *cs_obj_retain(cs_obj *o) { if (o && CS_RC(o) >= 0) CS_RC_INC(o); return o; }
// An object's drop function may leave one object it held in cs_obj_tail instead of
// releasing it; that one is released here, in a loop. So a chain of a million linked
// objects is released without a million nested calls.
static __thread cs_obj *cs_obj_tail;
static inline void cs_obj_release(cs_obj *o) {
    while (o && CS_RC(o) > 0 && CS_RC_DEC0(o)) {
        size_t n = o->cls->size;
        cs_weak_gone(o);
        CS_LEAK_FREE(o->cls);
        o->cls->drop(o);
        cs_small_free(o, n);
        o = cs_obj_tail;
        cs_obj_tail = NULL;
    }
}
static inline bool cs_obj_is(cs_obj *o, const cs_class *c) {
    for (const cs_class *k = o->cls; k; k = k->parent) if (k == c) return true;
    return false;
}
typedef struct { cs_obj *obj; const void *const *tab; } cs_iface;
static inline const void *const *cs_find_itab(const cs_class *c, int id) {
    for (int i = 0; i < c->nitabs; i++) if (c->itabs[i].id == id) return c->itabs[i].tab;
    cs_stopf(-1, "internal error: missing interface table");
}

typedef struct { int64_t lo, hi; } cs_range;
static inline int64_t cs_range_len(cs_range r) { return r.hi > r.lo ? r.hi - r.lo : 0; }

// ---------------------------------------------------------------- input, output, the outside world

// (While several threads run, the text and its end of line go out together: lines of two threads do not mix.)
static void cs_print(cs_str *s, bool newline) {
#ifdef CS_PARALLEL
    if (CS_PAR_ON && newline) {
        flockfile(stdout);
        fwrite_unlocked(s->d, 1, (size_t)s->len, stdout);
        putc_unlocked('\n', stdout);
        funlockfile(stdout);
        return;
    }
#endif
    fwrite(s->d, 1, (size_t)s->len, stdout);
    if (newline) fputc('\n', stdout);
}
// What goes to standard error comes after what was printed before it.
static void cs_eprint(cs_str *s) {
    fflush(stdout);
    fwrite(s->d, 1, (size_t)s->len, stderr);
    fputc('\n', stderr);
}
static cs_str *cs_read_all(void) {
    fflush(stdout);
    size_t cap = 4096, n = 0;
    char *buf = malloc(cap);
    if (!buf) cs_stopf(-1, "out of memory");
    for (;;) {
        if (n == cap) {
            cap *= 2;
            char *nb = realloc(buf, cap);
            if (!nb) { free(buf); cs_stopf(-1, "out of memory"); }
            buf = nb;
        }
        size_t got = fread(buf + n, 1, cap - n, stdin);
        if (got == 0) break;
        n += got;
    }
    cs_str *s = cs_str_new(buf, (int64_t)n);
    free(buf);
    return s;
}
// `exit(n)`: the program ends now, whatever its other threads are doing. One thread ends it.
static __attribute__((noreturn)) void cs_exit(int64_t code) {
#ifdef CS_PARALLEL
    static int taken;
    if (__atomic_exchange_n(&taken, 1, __ATOMIC_SEQ_CST)) for (;;) pause();
#endif
    fflush(stdout);
    exit((int)code);
}
static cs_str *cs_read_line(void) {
    char *line = NULL;
    size_t cap = 0;
    fflush(stdout);
    ssize_t n = getline(&line, &cap, stdin);
    if (n < 0) { free(line); return NULL; }
    if (n > 0 && line[n - 1] == '\n') n--;
    cs_str *s = cs_str_new(line, n);
    free(line);
    return s;
}
static bool cs_parse_int(cs_str *s, int64_t *out) {
    const uint8_t *p = s->d, *e = s->d + s->len;
    bool neg = false;
    if (p < e && (*p == '-' || *p == '+')) { neg = *p == '-'; p++; }
    if (p == e) return false;
    uint64_t v = 0;
    for (; p < e; p++) {
        if (*p < '0' || *p > '9') return false;
        uint64_t d = (uint64_t)(*p - '0');
        if (v > (UINT64_MAX - d) / 10) return false;
        v = v * 10 + d;
    }
    if (neg) { if (v > (uint64_t)INT64_MAX + 1) return false; *out = (int64_t)(0 - v); }
    else { if (v > (uint64_t)INT64_MAX) return false; *out = (int64_t)v; }
    return true;
}
static bool cs_parse_float(cs_str *s, double *out) {
    if (s->len == 0 || s->d[0] == ' ' || s->d[0] == '\t' || s->d[0] == '\n') return false;
    char *end = NULL;
    errno = 0;
    double v = strtod((const char *)s->d, &end);
    if (end != (const char *)s->d + s->len) return false;
    for (int64_t i = 0; i < s->len; i++) { uint8_t c = s->d[i]; if (c == 'x' || c == 'X' || c == 'p' || c == 'P') return false; }
    *out = v;
    return true;
}

static int cs_argc;
static char **cs_argv;
static cs_list *cs_args(const cs_tdesc *td) {
    int n = cs_argc > 1 ? cs_argc - 1 : 0;
    cs_list *l = cs_list_new(td, n);
    for (int i = 0; i < n; i++) ((cs_str **)l->data)[i] = cs_str_new(cs_argv[i + 1], (int64_t)strlen(cs_argv[i + 1]));
    l->len = n;
    return l;
}
static double cs_clock(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}
static __thread uint64_t cs_rng_state = 0;
static void cs_seed(int64_t n) { cs_rng_state = (uint64_t)n * 6364136223846793005ull + 1442695040888963407ull; if (!cs_rng_state) cs_rng_state = 1; }
static double cs_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}
static void cs_sleep(double seconds) {
    if (!(seconds > 0)) return;
    fflush(stdout);
    struct timespec ts = { (time_t)seconds, (long)((seconds - (double)(time_t)seconds) * 1e9) };
    while (nanosleep(&ts, &ts) != 0 && errno == EINTR) { }
}
static double cs_random(void) {
    if (!cs_rng_state) { struct timespec ts; clock_gettime(CLOCK_REALTIME, &ts); cs_rng_state = (uint64_t)ts.tv_nsec * 6364136223846793005ull + (uint64_t)ts.tv_sec + 1442695040888963407ull; }
    cs_rng_state ^= cs_rng_state << 13; cs_rng_state ^= cs_rng_state >> 7; cs_rng_state ^= cs_rng_state << 17;
    return (double)(cs_rng_state >> 11) * (1.0 / 9007199254740992.0);
}
static cs_str *cs_env(cs_str *name) {
    const char *v = getenv((const char *)name->d);
    return v ? cs_str_new(v, (int64_t)strlen(v)) : NULL;
}
static cs_str *cs_read_file(cs_str *path) {
    FILE *f = fopen((const char *)path->d, "rb");
    if (!f) return NULL;
    cs_buf b;
    b.p = NULL; b.len = b.cap = 0;
    char tmp[65536];
    size_t n;
    while ((n = fread(tmp, 1, sizeof tmp, f)) > 0) cs_buf_put(&b, tmp, (int64_t)n);
    bool bad = ferror(f);
    fclose(f);
    if (bad) { cs_buf_free(&b); return NULL; }
    return cs_buf_take(&b);
}
static bool cs_write_file(cs_str *path, cs_str *text) {
    FILE *f = fopen((const char *)path->d, "wb");
    if (!f) return false;
    bool ok = fwrite(text->d, 1, (size_t)text->len, f) == (size_t)text->len;
    if (fclose(f) != 0) ok = false;
    return ok;
}
static bool cs_append_file(cs_str *path, cs_str *text) {
    FILE *f = fopen((const char *)path->d, "ab");
    if (!f) return false;
    bool ok = fwrite(text->d, 1, (size_t)text->len, f) == (size_t)text->len;
    if (fclose(f) != 0) ok = false;
    return ok;
}
static bool cs_file_exists(cs_str *path) { return access((const char *)path->d, F_OK) == 0; }
static bool cs_remove_file(cs_str *path) { return remove((const char *)path->d) == 0; }
static int cs_name_cmp(const void *a, const void *b) {
    cs_str *x = *(cs_str *const *)a, *y = *(cs_str *const *)b;
    int64_t n = x->len < y->len ? x->len : y->len;
    int c = memcmp(x->d, y->d, (size_t)n);
    return c ? c : (x->len > y->len) - (x->len < y->len);
}
// The names in a directory, in order; NULL if it cannot be read.
static cs_list *cs_list_dir(cs_str *path, const cs_tdesc *td) {
    DIR *d = opendir((const char *)path->d);
    if (!d) return NULL;
    cs_list *l = cs_list_new(td, 0);
    struct dirent *en;
    while ((en = readdir(d)) != NULL) {
        if (strcmp(en->d_name, ".") == 0 || strcmp(en->d_name, "..") == 0) continue;
        *(cs_str **)cs_list_push_slot(&l, td) = cs_str_new(en->d_name, (int64_t)strlen(en->d_name));
    }
    closedir(d);
    if (l->len > 1) qsort(l->data, (size_t)l->len, sizeof(cs_str *), cs_name_cmp);
    return l;
}
// ---------------------------------------------------------------- files and programs, by descriptor

// The library's File and Process (lib/fs.csafe, lib/process.csafe) hold the system's number
// for what they have open, and come here for each use. A failure gives -1, false or NULL,
// and cs_os_error() then says why, in the system's words.
static __thread int cs_last_errno;
static int64_t cs_fail(void) { cs_last_errno = errno ? errno : EIO; return -1; }
static cs_str *cs_os_error(void) {
    const char *m = strerror(cs_last_errno ? cs_last_errno : EIO);
    return cs_str_new(m, (int64_t)strlen(m));
}
static bool cs_has_nul(cs_str *s) { return strlen((const char *)s->d) != (size_t)s->len; }
// mode is one of r, w, a, r+, w+, a+ (the library has checked it)
static int64_t cs_fd_open(cs_str *path, cs_str *mode) {
    const char *m = (const char *)mode->d;
    int fl = m[0] == 'r' ? O_RDONLY : m[0] == 'w' ? (O_WRONLY | O_CREAT | O_TRUNC) : (O_WRONLY | O_CREAT | O_APPEND);
    if (m[0] && m[1] == '+') fl = (fl & ~(O_RDONLY | O_WRONLY)) | O_RDWR;
    if (cs_has_nul(path)) { cs_last_errno = EINVAL; return -1; }
    int fd;
    do fd = open((const char *)path->d, fl | O_CLOEXEC, 0666); while (fd < 0 && errno == EINTR);
    if (fd < 0) return cs_fail();
    struct stat st;
    if (fstat(fd, &st) == 0 && S_ISDIR(st.st_mode)) { close(fd); cs_last_errno = EISDIR; return -1; }
    return fd;
}
// Up to n bytes: an empty list at the end, NULL on a failure.
static cs_list *cs_fd_read(int64_t fd, int64_t n, const cs_tdesc *td) {
    if (n < 0) n = 0;
    if (n > (1 << 30)) n = 1 << 30;
    cs_list *l = cs_list_new(td, n ? n : 1);
    ssize_t got = 0;
    if (n) { do got = read((int)fd, l->data, (size_t)n); while (got < 0 && errno == EINTR); }
    if (got < 0) { cs_fail(); cs_list_release(l, td); return NULL; }
    l->len = got;
    return l;
}
// Writing to a pipe whose reader has gone is a failure (EPIPE), not the end of the program:
// SIGPIPE is held back while writing, and one that this caused is taken away again.
typedef struct { sigset_t sig, old; bool was_pending; } cs_nopipe;
static void cs_nopipe_begin(cs_nopipe *np) {
    sigset_t pending;
    sigemptyset(&np->sig);
    sigaddset(&np->sig, SIGPIPE);
    sigpending(&pending);
    np->was_pending = sigismember(&pending, SIGPIPE);
    pthread_sigmask(SIG_BLOCK, &np->sig, &np->old);
}
static void cs_nopipe_end(cs_nopipe *np) {
    sigset_t pending;
    sigpending(&pending);
    if (!np->was_pending && sigismember(&pending, SIGPIPE)) { struct timespec zero = { 0, 0 }; sigtimedwait(&np->sig, NULL, &zero); }
    pthread_sigmask(SIG_SETMASK, &np->old, NULL);
}
static bool cs_write_all(int64_t fd, const uint8_t *p, int64_t n) {
    cs_nopipe np;
    cs_nopipe_begin(&np);
    bool ok = true;
    while (n > 0) {
        ssize_t w = write((int)fd, p, (size_t)n);
        if (w < 0 && errno == EINTR) continue;
        if (w <= 0) { cs_fail(); ok = false; break; }
        p += w;
        n -= w;
    }
    cs_nopipe_end(&np);
    return ok;
}
static bool cs_fd_write(int64_t fd, cs_list *data) { return cs_write_all(fd, (const uint8_t *)data->data, data->len); }
static bool cs_fd_write_text(int64_t fd, cs_str *text) { return cs_write_all(fd, text->d, text->len); }
static int64_t cs_fd_seek(int64_t fd, int64_t pos) {
    if (pos < 0) { cs_last_errno = EINVAL; return -1; }
    off_t r = lseek((int)fd, (off_t)pos, SEEK_SET);
    return r < 0 ? cs_fail() : (int64_t)r;
}
static int64_t cs_fd_tell(int64_t fd) {
    off_t r = lseek((int)fd, 0, SEEK_CUR);
    return r < 0 ? cs_fail() : (int64_t)r;
}
// Asks the system to put what was written on the disk. A pipe or a terminal has no disk: that is not a failure.
static bool cs_fd_sync(int64_t fd) {
    if (fsync((int)fd) == 0 || errno == EINVAL || errno == EROFS) return true;
    cs_fail();
    return false;
}
static bool cs_fd_close(int64_t fd) {
    if (close((int)fd) == 0 || errno == EINTR) return true;
    cs_fail();
    return false;
}
static bool cs_make_dir(cs_str *path) {
    if (cs_has_nul(path)) { cs_last_errno = EINVAL; return false; }
    if (mkdir((const char *)path->d, 0777) == 0) return true;
    cs_fail();
    return false;
}

// Starts `prog` with `args`, with no shell in between. Its standard input and output are pipes
// whose other ends go to *in and *out; its error output too, to *err, unless err is NULL, when
// it shares the program's own. The process number, or -1.
static int64_t cs_spawn(cs_str *prog, cs_list *args, int *in, int *out, int *err) {
    int pi[2], po[2], pe[2] = { -1, -1 };
    if (cs_has_nul(prog)) { cs_last_errno = EINVAL; return -1; }
    for (int64_t i = 0; i < args->len; i++) if (cs_has_nul(((cs_str **)args->data)[i])) { cs_last_errno = EINVAL; return -1; }
    if (pipe2(pi, O_CLOEXEC) != 0) return cs_fail();
    if (pipe2(po, O_CLOEXEC) != 0) { cs_fail(); close(pi[0]); close(pi[1]); return -1; }
    if (err && pipe2(pe, O_CLOEXEC) != 0) { cs_fail(); close(pi[0]); close(pi[1]); close(po[0]); close(po[1]); return -1; }
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, pi[0], 0);
    posix_spawn_file_actions_adddup2(&fa, po[1], 1);
    if (err) posix_spawn_file_actions_adddup2(&fa, pe[1], 2);
    char **argv = cs_alloc(sizeof(char *) * (size_t)(args->len + 2));
    argv[0] = (char *)prog->d;
    for (int64_t i = 0; i < args->len; i++) argv[i + 1] = (char *)((cs_str **)args->data)[i]->d;
    argv[args->len + 1] = NULL;
    extern char **environ;
    fflush(stdout);
    pid_t pid;
    int rc = posix_spawnp(&pid, (const char *)prog->d, &fa, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    free(argv);
    close(pi[0]);
    close(po[1]);
    if (err) close(pe[1]);
    if (rc != 0) {
        cs_last_errno = rc;
        close(pi[1]);
        close(po[0]);
        if (err) close(pe[0]);
        return -1;
    }
    *in = pi[1];
    *out = po[0];
    if (err) *err = pe[0];
    return pid;
}
// The exit status of a process once it has ended; 128 + the signal's number if a signal ended it.
static int64_t cs_proc_wait(int64_t pid) {
    int st;
    pid_t r;
    do r = waitpid((pid_t)pid, &st, 0); while (r < 0 && errno == EINTR);
    if (r < 0) return cs_fail();
    if (WIFEXITED(st)) return WEXITSTATUS(st);
    if (WIFSIGNALED(st)) return 128 + WTERMSIG(st);
    return -1;
}
// Runs a program to its end: gives it its input, and collects its output and error output at
// the same time, so that no pipe can fill up and hold it. [status, output, error output], or NULL.
static cs_list *cs_proc_run(cs_str *prog, cs_list *args, cs_str *input, const cs_tdesc *td) {
    int in, out, err;
    int64_t pid = cs_spawn(prog, args, &in, &out, &err);
    if (pid < 0) return NULL;
    cs_buf bo, be;
    bo.p = be.p = NULL;
    bo.len = bo.cap = be.len = be.cap = 0;
    int64_t off = 0;
    if (input->len == 0) { close(in); in = -1; }
    else fcntl(in, F_SETFL, fcntl(in, F_GETFL) | O_NONBLOCK);
    cs_nopipe np;
    cs_nopipe_begin(&np);
    char tmp[65536];
    while (in >= 0 || out >= 0 || err >= 0) {
        struct pollfd p[3];
        int n = 0, wi = -1, wo = -1, we = -1;
        if (in >= 0) { wi = n; p[n].fd = in; p[n].events = POLLOUT; p[n++].revents = 0; }
        if (out >= 0) { wo = n; p[n].fd = out; p[n].events = POLLIN; p[n++].revents = 0; }
        if (err >= 0) { we = n; p[n].fd = err; p[n].events = POLLIN; p[n++].revents = 0; }
        if (poll(p, (nfds_t)n, -1) < 0) { if (errno == EINTR) continue; break; }
        if (wi >= 0 && p[wi].revents) {
            ssize_t w = write(in, input->d + off, (size_t)(input->len - off));
            if (w > 0) off += w;
            if (off == input->len || (w < 0 && errno != EAGAIN && errno != EINTR)) { close(in); in = -1; }
        }
        for (int k = 0; k < 2; k++) {
            int at = k ? we : wo;
            int *fd = k ? &err : &out;
            if (at < 0 || !p[at].revents) continue;
            ssize_t r = read(*fd, tmp, sizeof tmp);
            if (r > 0) cs_buf_put(k ? &be : &bo, tmp, (int64_t)r);
            else if (r == 0 || (errno != EINTR && errno != EAGAIN)) { close(*fd); *fd = -1; }
        }
    }
    if (in >= 0) close(in);
    if (out >= 0) close(out);
    if (err >= 0) close(err);
    cs_nopipe_end(&np);
    int64_t status = cs_proc_wait(pid);
    char num[24];
    int nl = snprintf(num, sizeof num, "%" PRId64, status);
    cs_list *l = cs_list_new(td, 3);
    *(cs_str **)cs_list_push_slot(&l, td) = cs_str_new(num, nl);
    *(cs_str **)cs_list_push_slot(&l, td) = cs_buf_take(&bo);
    *(cs_str **)cs_list_push_slot(&l, td) = cs_buf_take(&be);
    return l;
}
// Starts a program that this one talks to: [process, its input, its output], or NULL.
static cs_list *cs_proc_start(cs_str *prog, cs_list *args, const cs_tdesc *td) {
    int in, out;
    int64_t pid = cs_spawn(prog, args, &in, &out, NULL);
    if (pid < 0) return NULL;
    cs_list *l = cs_list_new(td, 3);
    *(int64_t *)cs_list_push_slot(&l, td) = pid;
    *(int64_t *)cs_list_push_slot(&l, td) = in;
    *(int64_t *)cs_list_push_slot(&l, td) = out;
    return l;
}
static double cs_f2i_check(double d, double lo, double hi, const char *ty, int loc) {
    if (!(d >= lo && d <= hi)) {
        cs_buf b;
        b.p = NULL; b.len = b.cap = 0;
        cs_show_float(&b, d);
        cs_buf_putc(&b, 0);
        cs_stopf(loc, "%s does not fit in %s", b.p, ty);
    }
    return d;
}

// ---------------------------------------------------------------- Python: who may use it

// Python lets one thread at a time in. Normally the program's only thread holds that
// right for good. While parallel tasks run it is handed back, and every use of Python
// takes it for just that use, so calls into Python from tasks run one at a time.
#ifdef CS_PYTHON
static int cs_py_shared;
#define CS_PY_IN PyGILState_STATE gs_ = PyGILState_UNLOCKED; if (cs_py_shared) gs_ = PyGILState_Ensure()
#define CS_PY_OUT do { if (cs_py_shared) PyGILState_Release(gs_); } while (0)
#endif

// ---------------------------------------------------------------- parallel code

static __thread char *cs_stack_lo, *cs_stack_hi;      // this thread's stack, for telling a stack overflow from other faults

// A parallel loop of n passes is cut into chunks, and each chunk is one call of the
// task: task(lo, hi, chunk). The cut depends only on n, never on the number of
// threads, so results that are combined chunk by chunk are the same on every run.
typedef void (*cs_task_fn)(cs_closure *, int64_t lo, int64_t hi, int64_t chunk);
static inline int64_t cs_par_chunks(int64_t n) { return n <= 0 ? 0 : n < 256 ? n : 256; }
static __attribute__((noreturn, cold)) void cs_stop_stripe(int64_t i, int loc) {
    cs_stopf(loc, "a pass of a parallel loop reached index %" PRId64 ", outside its own part of the list", i);
}
static inline int64_t cs_stripe(int64_t i, int64_t d, int64_t w, int loc) {
    int64_t lo;
    if (__builtin_expect(__builtin_mul_overflow(d, w, &lo) || i < lo || i - lo >= w, 0)) cs_stop_stripe(i, loc);
    return i;
}

typedef struct {
    cs_closure *task; cs_closure **tasks;
    int64_t n, nchunks;
    int64_t next;                 // the next chunk nobody has taken yet
    int workers;                  // threads still inside this job
    const cs_trace *calls;        // with `--trace`: the calls that led to the parallel form
    int spawned_at;               // and, when a spawned task started the form, where that task was spawned
} cs_par_job;

static void cs_par_work(cs_par_job *j) {
    int64_t base = j->nchunks ? j->n / j->nchunks : 0, rem = j->nchunks ? j->n % j->nchunks : 0;
    for (;;) {
        int64_t c = __atomic_fetch_add(&j->next, 1, __ATOMIC_RELAXED);
        if (c >= j->nchunks) break;
        if (j->tasks) ((cs_task_fn)j->tasks[c]->fn)(j->tasks[c], 0, 1, c);
        else {
            int64_t lo = c * base + (c < rem ? c : rem);
            ((cs_task_fn)j->task->fn)(j->task, lo, lo + base + (c < rem ? 1 : 0), c);
        }
    }
}

#ifdef CS_PARALLEL
static pthread_mutex_t cs_par_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t cs_par_wake = PTHREAD_COND_INITIALIZER, cs_par_done = PTHREAD_COND_INITIALIZER;
static cs_par_job *cs_par_cur;
static int64_t cs_par_gen;
static int cs_par_threads;        // 0 until the first parallel form runs
static int cs_par_busy;           // a parallel form has the workers now
static __thread int cs_in_task;

// A thread's stack is 8 MB, as the main thread's usually is. Below it is a megabyte that
// cannot be touched, as the system keeps below the main thread's: a call with a big frame
// that runs out of stack faults there instead of landing in other memory.
#define CS_PAR_STACK ((size_t)8 << 20)
#define CS_PAR_GUARD ((size_t)1 << 20)

// Starts a thread that runs for the rest of the program: `run` is given the low end of the
// thread's memory (the part that cannot be touched, then the stack). False if the system refuses.
static bool cs_thread_start(void *(*run)(void *)) {
    char *low = mmap(NULL, CS_PAR_GUARD + CS_PAR_STACK, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_STACK, -1, 0);
    if (low == MAP_FAILED) return false;
    pthread_t th;
    pthread_attr_t at;
    pthread_attr_init(&at);
    pthread_attr_setstack(&at, low + CS_PAR_GUARD, CS_PAR_STACK);
    pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
    bool ok = mprotect(low + CS_PAR_GUARD, CS_PAR_STACK, PROT_READ | PROT_WRITE) == 0 && pthread_create(&th, &at, run, low) == 0;
    pthread_attr_destroy(&at);
    if (!ok) munmap(low, CS_PAR_GUARD + CS_PAR_STACK);
    return ok;
}
// The first thing such a thread does: it stops cleanly when it runs out of stack, like the main thread.
static void cs_thread_enter(void *low) {
    cs_stack_lo = (char *)low + 65536;
    cs_stack_hi = (char *)low + CS_PAR_GUARD + CS_PAR_STACK;
    // (the handler's own stack comes from the system, not from malloc: it is never given back)
    stack_t ss = { mmap(NULL, 1 << 16, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0), 0, 1 << 16 };
    if (ss.ss_sp != MAP_FAILED) sigaltstack(&ss, NULL);
}

// Threads that wait for each other: in `join`, `send` and `receive`, and at the end of `main`
// for the tasks it spawned. Such a thread waits on a condition of its own, and whoever lets it
// go on wakes exactly that thread and counts it as no longer waiting. So the run time knows at
// every moment how many threads wait with nothing on its way to wake them. When that is every
// thread that runs the program's code, none of them can ever go on. The first thread is then
// always one of them (it runs the program's code until the end), and it stops the program at
// the place where it waits. Threads waiting for a `lock`, or for the passes of a parallel form,
// are not counted as waiting: a program stuck there is not found.
typedef struct cs_waiter { pthread_mutex_t mu; pthread_cond_t cv; int woken; struct cs_waiter *next; } cs_waiter;
typedef struct { cs_waiter *head, *tail; } cs_waitq;
static __thread cs_waiter cs_me_w = { PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, 0, NULL };
static __thread int cs_other_thread;      // 0 on the first thread
static pthread_mutex_t cs_wt_mu = PTHREAD_MUTEX_INITIALIZER;
static int64_t cs_wt_live = 1;            // threads running the program's code: the first, the spawned tasks not
                                          // finished (also those no thread has taken yet), the workers while a parallel form runs
static int64_t cs_wt_waiting;             // of those, how many wait and have not been woken
static cs_waiter *cs_wt_first;            // the first thread's, once it has waited
static int cs_wt_stuck;                   // every thread waits: the first one reports

// (cs_wt_mu held) when every thread waits, the first one is told
static void cs_wt_check(void) {
    if (cs_wt_waiting < cs_wt_live || cs_wt_stuck || !cs_wt_first) return;
    __atomic_store_n(&cs_wt_stuck, 1, __ATOMIC_RELEASE);
    pthread_mutex_lock(&cs_wt_first->mu);
    pthread_cond_signal(&cs_wt_first->cv);
    pthread_mutex_unlock(&cs_wt_first->mu);
}
static void cs_wt_live_add(int64_t d) {
    pthread_mutex_lock(&cs_wt_mu);
    cs_wt_live += d;
    cs_wt_check();
    pthread_mutex_unlock(&cs_wt_mu);
}
// Waits in q until a waker lets this thread go on. `mu` guards q: it is held on entry and on return.
static void cs_wait_on(cs_waitq *q, pthread_mutex_t *mu, int loc, const char *stuck) {
    cs_waiter *me = &cs_me_w;
    me->woken = 0;
    me->next = NULL;
    if (q->tail) q->tail->next = me; else q->head = me;
    q->tail = me;
    pthread_mutex_lock(&cs_wt_mu);
    if (!cs_other_thread) cs_wt_first = me;
    cs_wt_waiting++;
    cs_wt_check();
    pthread_mutex_unlock(&cs_wt_mu);
    pthread_mutex_unlock(mu);
    pthread_mutex_lock(&me->mu);
    while (!me->woken) {
        if (!cs_other_thread && __atomic_load_n(&cs_wt_stuck, __ATOMIC_ACQUIRE)) {
            pthread_mutex_unlock(&me->mu);
            cs_stopf(loc, "%s", stuck);
        }
        pthread_cond_wait(&me->cv, &me->mu);
    }
    pthread_mutex_unlock(&me->mu);
    pthread_mutex_lock(mu);
}
// (the mutex that guards q held) the thread that has waited longest in q goes on
static void cs_wake_one(cs_waitq *q) {
    cs_waiter *w = q->head;
    if (!w) return;
    q->head = w->next;
    if (!q->head) q->tail = NULL;
    pthread_mutex_lock(&cs_wt_mu);
    cs_wt_waiting--;
    pthread_mutex_unlock(&cs_wt_mu);
    pthread_mutex_lock(&w->mu);
    w->woken = 1;
    pthread_cond_signal(&w->cv);
    pthread_mutex_unlock(&w->mu);
}
static void cs_wake_all(cs_waitq *q) { while (q->head) cs_wake_one(q); }
#define CS_STUCK "every thread is waiting, so none can go on: "

static void *cs_par_worker(void *arg) {
    cs_thread_enter(arg);
    cs_other_thread = 1;
    cs_in_task = 1;
    int64_t seen = 0;
    pthread_mutex_lock(&cs_par_mu);
    for (;;) {
        while (cs_par_gen == seen) pthread_cond_wait(&cs_par_wake, &cs_par_mu);
        seen = cs_par_gen;
        cs_par_job *j = cs_par_cur;
        if (!j) continue;
        j->workers++;
        pthread_mutex_unlock(&cs_par_mu);
        if (j->calls) cs_tr = *j->calls;        // a stop in this task lists them after the task's own calls
        cs_spawned_at = j->spawned_at;
        cs_par_work(j);
        pthread_mutex_lock(&cs_par_mu);
        if (--j->workers == 0) pthread_cond_broadcast(&cs_par_done);
    }
    return NULL;
}

static void cs_par_go(cs_par_job *j) {
    if (j->nchunks <= 0) return;
    if (cs_in_task || j->nchunks == 1) { cs_par_work(j); return; }      // already in a task: its passes run here, in order
    pthread_mutex_lock(&cs_par_mu);
    // (a spawned thread may get here while another thread's parallel form has the workers: its passes run here too)
    if (cs_par_busy) { pthread_mutex_unlock(&cs_par_mu); cs_par_work(j); return; }
    if (cs_par_threads == 0) {
        const char *e = getenv("CSAFE_THREADS");
        long nt = e ? strtol(e, NULL, 10) : sysconf(_SC_NPROCESSORS_ONLN);
        if (nt < 1) nt = 1;
        if (nt > 256) nt = 256;
        cs_par_threads = (int)nt;
        for (long i = 1; i < nt; i++)
            if (!cs_thread_start(cs_par_worker)) { cs_par_threads = (int)i; break; }       // fewer workers than asked for
    }
    if (cs_par_threads == 1) { pthread_mutex_unlock(&cs_par_mu); cs_par_work(j); return; }
    cs_par_busy = 1;
#ifdef CS_PYTHON
    // (a spawned thread never holds Python: its code, and so its tasks, cannot use it)
    PyThreadState *pyts = NULL;
    if (!cs_spawned_at) { pyts = PyEval_SaveThread(); cs_py_shared = 1; }
#endif
    cs_trace calls;
    if (cs_trace_on) { calls = cs_tr; j->calls = &calls; }
    j->spawned_at = cs_spawned_at;
    j->workers = 1;
    cs_par_cur = j;
    cs_par_gen++;
    cs_wt_live_add(cs_par_threads - 1);     // until the form ends, the workers run the program's code (see cs_wait_on)
    __atomic_or_fetch(&cs_par_active, CS_PAR_FORM, __ATOMIC_SEQ_CST);
    pthread_cond_broadcast(&cs_par_wake);
    pthread_mutex_unlock(&cs_par_mu);
    cs_in_task = 1;
    cs_par_work(j);
    cs_in_task = 0;
    pthread_mutex_lock(&cs_par_mu);
    cs_par_cur = NULL;
    j->workers--;
    while (j->workers > 0) pthread_cond_wait(&cs_par_done, &cs_par_mu);
    cs_wt_live_add(-(cs_par_threads - 1));
    __atomic_and_fetch(&cs_par_active, ~CS_PAR_FORM, __ATOMIC_SEQ_CST);
#ifdef CS_PYTHON
    if (pyts) { cs_py_shared = 0; PyEval_RestoreThread(pyts); }
#endif
    cs_par_busy = 0;
    pthread_mutex_unlock(&cs_par_mu);
}
#else
static void cs_par_go(cs_par_job *j) { cs_par_work(j); }
#endif

static void cs_parallel_for(int64_t n, cs_closure *task) {
    cs_par_job j = { task, NULL, n, cs_par_chunks(n), 0, 0, NULL, 0 };
    cs_par_go(&j);
}
static void cs_parallel_run(cs_list *tasks) {
    cs_par_job j = { NULL, (cs_closure **)tasks->data, tasks->len, tasks->len, 0, 0, NULL, 0 };
    cs_par_go(&j);
}

#ifdef CS_PARALLEL
// Mutex[T]: the value lives inside, and is reached only between lock and unlock.
typedef struct cs_mutex { int64_t rc; pthread_mutex_t mu; const cs_tdesc *td; _Alignas(16) char val[]; } cs_mutex;
static cs_mutex *cs_mutex_new(const cs_tdesc *td, const void *value) {
    cs_mutex *m = cs_alloc(sizeof(cs_mutex) + (size_t)td->size);
    m->rc = 1;
    pthread_mutex_init(&m->mu, NULL);
    m->td = td;
    memcpy(m->val, value, (size_t)td->size);
    return m;
}
static inline cs_mutex *cs_mutex_retain(cs_mutex *m) { if (m) CS_RC_INC(m); return m; }
static inline void cs_mutex_release(cs_mutex *m) {
    if (m && CS_RC_DEC0(m)) { if (m->td->release) m->td->release(m->val); pthread_mutex_destroy(&m->mu); free(m); }
}
static inline void cs_mutex_lock(cs_mutex *m, int loc) {
    int r = pthread_mutex_lock(&m->mu);
    if (__builtin_expect(r != 0, 0)) cs_stopf(loc, "this `Mutex` could not be locked");
}
static inline void cs_mutex_unlock(cs_mutex *m) { pthread_mutex_unlock(&m->mu); }

// Atomic[int]
typedef struct cs_atomic { int64_t rc; int64_t v; } cs_atomic;
static cs_atomic *cs_atomic_new(int64_t v) { cs_atomic *a = cs_alloc(sizeof *a); a->rc = 1; a->v = v; return a; }
static inline cs_atomic *cs_atomic_retain(cs_atomic *a) { if (a) CS_RC_INC(a); return a; }
static inline void cs_atomic_release(cs_atomic *a) { if (a && CS_RC_DEC0(a)) free(a); }
static inline int64_t cs_atomic_add(cs_atomic *a, int64_t n) { return (int64_t)((uint64_t)__atomic_fetch_add(&a->v, n, __ATOMIC_SEQ_CST) + (uint64_t)n); }
static inline int64_t cs_atomic_get(cs_atomic *a) { return __atomic_load_n(&a->v, __ATOMIC_SEQ_CST); }
static inline void cs_atomic_set(cs_atomic *a, int64_t v) { __atomic_store_n(&a->v, v, __ATOMIC_SEQ_CST); }

// ---------------------------------------------------------------- threads the program starts: spawn, Task, Channel

// `spawn f(a, b)` starts f on a thread of its own and goes on. The compiler has made the call
// into a function value that holds copies of the arguments and a Task for the result; here
// it is handed to a thread. A thread that has finished its task waits for the next one, so
// a program that spawns many short tasks makes few threads. Each thread has its own free
// lists of small blocks (cs_small_alloc); a block may be freed by another thread than made it.
//
// From the first spawn on, counts of users are changed atomically for the rest of the run
// (CS_PAR_SPAWNED): a value given to another thread shares its storage with the copy the
// giver kept, until one of them changes it.
typedef struct cs_spawned { cs_closure *run; int at; struct cs_spawned *next; } cs_spawned;
static pthread_mutex_t cs_sp_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t cs_sp_work = PTHREAD_COND_INITIALIZER;
static cs_spawned *cs_sp_head, *cs_sp_tail;       // tasks no thread has taken yet
static int64_t cs_sp_queued, cs_sp_idle;          // how many of those; threads waiting for one
static int64_t cs_sp_running;                     // tasks spawned and not finished
static cs_waitq cs_sp_end;                        // the first thread, at the end of `main`, waiting for them

static void *cs_sp_thread(void *arg) {
    cs_thread_enter(arg);
    cs_other_thread = 1;
    pthread_mutex_lock(&cs_sp_mu);
    for (;;) {
        while (!cs_sp_head) { cs_sp_idle++; pthread_cond_wait(&cs_sp_work, &cs_sp_mu); cs_sp_idle--; }
        cs_spawned *s = cs_sp_head;
        cs_sp_head = s->next;
        if (!cs_sp_head) cs_sp_tail = NULL;
        cs_sp_queued--;
        pthread_mutex_unlock(&cs_sp_mu);
        cs_closure *c = s->run;
        cs_spawned_at = s->at + 1;
        free(s);
        cs_tr.depth = 0;                // its calls start here
        ((cs_task_fn)c->fn)(c, 0, 1, 0);
        cs_clo_release(c);              // the arguments, and this thread's hold on the Task
        pthread_mutex_lock(&cs_sp_mu);
        if (--cs_sp_running == 0) cs_wake_all(&cs_sp_end);
        cs_wt_live_add(-1);             // (after the threads it lets go on are no longer counted as waiting)
    }
    return NULL;
}

static void cs_spawn_task(cs_closure *run, int loc) {
    __atomic_or_fetch(&cs_par_active, CS_PAR_SPAWNED, __ATOMIC_SEQ_CST);      // before another thread can reach anything
    cs_spawned *s = cs_alloc(sizeof *s);
    s->run = cs_clo_retain(run);
    s->at = loc;
    s->next = NULL;
    pthread_mutex_lock(&cs_sp_mu);
    if (cs_sp_tail) cs_sp_tail->next = s; else cs_sp_head = s;
    cs_sp_tail = s;
    cs_sp_running++;
    cs_wt_live_add(1);
    // every task has a thread to itself: one that is waiting, or a new one
    bool ok = true;
    if (++cs_sp_queued <= cs_sp_idle) pthread_cond_signal(&cs_sp_work);
    else ok = cs_thread_start(cs_sp_thread);
    pthread_mutex_unlock(&cs_sp_mu);
    if (__builtin_expect(!ok, 0)) cs_stopf(loc, "the system refused to start another thread");
}

// When `main` returns, the program waits for the tasks that are still running.
static void cs_wait_tasks(void) {
    pthread_mutex_lock(&cs_sp_mu);
    while (cs_sp_running > 0) cs_wait_on(&cs_sp_end, &cs_sp_mu, -1, CS_STUCK "`main` has returned and waits for the tasks it spawned");
    pthread_mutex_unlock(&cs_sp_mu);
}

// Task[T]: where a spawned call leaves its result. `join` waits for it and gives a copy,
// as often as it is asked. td is NULL for a call that gives nothing.
typedef struct cs_task { int64_t rc; pthread_mutex_t mu; cs_waitq q; int done; const cs_tdesc *td; _Alignas(16) char val[]; } cs_task;
static cs_task *cs_task_new(const cs_tdesc *td) {
    cs_task *t = cs_alloc0(sizeof(cs_task) + (size_t)(td ? td->size : 0));
    t->rc = 1;
    pthread_mutex_init(&t->mu, NULL);
    t->td = td;
    return t;
}
static inline cs_task *cs_task_retain(cs_task *t) { if (t) CS_RC_INC(t); return t; }
static void cs_task_free(cs_task *t) {
    if (t->done && t->td && t->td->release) t->td->release(t->val);
    pthread_mutex_destroy(&t->mu);
    free(t);
}
static inline void cs_task_release(cs_task *t) { if (t && CS_RC_DEC0(t)) cs_task_free(t); }
// the result (owned by the task from here on; NULL for none) is in, and whoever waits may go on
static void cs_task_put(cs_task *t, const void *value) {
    pthread_mutex_lock(&t->mu);
    if (value) memcpy(t->val, value, (size_t)t->td->size);
    t->done = 1;
    cs_wake_all(&t->q);
    pthread_mutex_unlock(&t->mu);
}
// waits for the result and writes a copy of it to `out` (the caller owns the copy)
static void cs_task_join(cs_task *t, void *out, int loc) {
    pthread_mutex_lock(&t->mu);
    while (!t->done) cs_wait_on(&t->q, &t->mu, loc, CS_STUCK "this one waits for the task to finish");
    pthread_mutex_unlock(&t->mu);
    if (out) {
        memcpy(out, t->val, (size_t)t->td->size);
        if (t->td->retain) t->td->retain(out);
    }
}

// Channel[T]: a queue of at most `cap` values that any number of threads may send to and
// receive from. Sending waits while it is full; receiving waits while it is empty and open.
// The room for the values grows as it is needed, up to `cap`.
typedef struct cs_chan {
    int64_t rc;
    pthread_mutex_t mu;
    cs_waitq receivers, senders;    // waiting for a value (or the close), and for room
    const cs_tdesc *td;
    int64_t cap, have, head, n;     // have: how many values `buf` has room for; n of them are waiting, from `head` on
    int closed;
    char *buf;
} cs_chan;
static cs_chan *cs_chan_new(int64_t cap, const cs_tdesc *td, int loc) {
    if (__builtin_expect(cap < 1, 0)) cs_stopf(loc, "a channel needs room for at least one value, but %" PRId64 " was asked for", cap);
    cs_chan *c = cs_alloc0(sizeof *c);
    c->rc = 1;
    pthread_mutex_init(&c->mu, NULL);
    c->td = td;
    c->cap = cap;
    return c;
}
static inline cs_chan *cs_chan_retain(cs_chan *c) { if (c) CS_RC_INC(c); return c; }
static void cs_chan_free(cs_chan *c) {
    // values nobody received are released with the channel
    if (c->td->release)
        for (int64_t i = 0; i < c->n; i++) c->td->release(c->buf + ((c->head + i) % c->have) * c->td->size);
    free(c->buf);
    pthread_mutex_destroy(&c->mu);
    free(c);
}
static inline void cs_chan_release(cs_chan *c) { if (c && CS_RC_DEC0(c)) cs_chan_free(c); }
// the value at `value` goes into the channel (which owns it from here on)
static void cs_chan_send(cs_chan *c, const void *value, int loc) {
    size_t sz = (size_t)c->td->size;
    pthread_mutex_lock(&c->mu);
    while (c->n == c->cap && !c->closed) cs_wait_on(&c->senders, &c->mu, loc, CS_STUCK "this one waits for room in the channel");
    if (__builtin_expect(c->closed, 0)) { pthread_mutex_unlock(&c->mu); cs_stopf(loc, "send on a closed channel"); }
    if (c->n == c->have) {
        int64_t more = c->have ? c->have * 2 : 4;
        if (more > c->cap) more = c->cap;
        char *nb = cs_alloc((size_t)more * (sz ? sz : 1));
        for (int64_t i = 0; i < c->n; i++) memcpy(nb + (size_t)i * sz, c->buf + (size_t)((c->head + i) % c->have) * sz, sz);
        free(c->buf);
        c->buf = nb;
        c->have = more;
        c->head = 0;
    }
    memcpy(c->buf + (size_t)((c->head + c->n) % c->have) * sz, value, sz);
    c->n++;
    cs_wake_one(&c->receivers);
    pthread_mutex_unlock(&c->mu);
}
// The next value into `out` (the caller owns it), waiting for one if `wait`. False when
// there is none: the channel is closed and empty, or, without `wait`, just empty.
static bool cs_chan_receive(cs_chan *c, void *out, bool wait, int loc) {
    size_t sz = (size_t)c->td->size;
    pthread_mutex_lock(&c->mu);
    while (wait && c->n == 0 && !c->closed) cs_wait_on(&c->receivers, &c->mu, loc, CS_STUCK "this one waits for a value from the channel");
    if (c->n == 0) { pthread_mutex_unlock(&c->mu); return false; }
    memcpy(out, c->buf + (size_t)c->head * sz, sz);
    c->head = (c->head + 1) % c->have;
    c->n--;
    cs_wake_one(&c->senders);
    pthread_mutex_unlock(&c->mu);
    return true;
}
static void cs_chan_close(cs_chan *c, int loc) {
    pthread_mutex_lock(&c->mu);
    if (__builtin_expect(c->closed, 0)) { pthread_mutex_unlock(&c->mu); cs_stopf(loc, "this channel is closed already"); }
    c->closed = 1;
    cs_wake_all(&c->receivers);
    cs_wake_all(&c->senders);
    pthread_mutex_unlock(&c->mu);
}
#endif

// ---------------------------------------------------------------- foreign code

#ifdef CS_FOREIGN
// Text handed to C must not contain a zero byte: C would see it end there.
static const char *cs_c_str(cs_str *s, int loc) {
    if (__builtin_expect(memchr(s->d, 0, (size_t)s->len) != NULL, 0)) cs_stopf(loc, "text with a zero byte in it cannot be passed to C");
    return (const char *)s->d;
}
static cs_str *cs_str_from_c(const char *p, int loc) {
    if (__builtin_expect(!p, 0)) cs_stopf(loc, "C gave back no text (a null pointer) where a `string` was declared");
    return cs_str_new(p, (int64_t)strlen(p));
}
static cs_str *cs_str_from_c_opt(const char *p) { return p ? cs_str_new(p, (int64_t)strlen(p)) : NULL; }

// A C++ object: held through a counted handle, deleted when the last holder lets go.
typedef struct cs_foreign { int64_t rc; void *obj; void (*del)(void *); } cs_foreign;
static cs_foreign *cs_foreign_new(void *obj, void (*del)(void *)) {
    cs_foreign *f = cs_small_alloc(sizeof *f);
    f->rc = 1;
    f->obj = obj;
    f->del = del;
    return f;
}
static inline cs_foreign *cs_foreign_retain(cs_foreign *f) { if (f) CS_RC_INC(f); return f; }
static inline void cs_foreign_release(cs_foreign *f) {
    if (f && CS_RC_DEC0(f)) { f->del(f->obj); cs_small_free(f, sizeof *f); }
}
__attribute__((noreturn)) void cs_foreign_fail(const char *what, int loc) { cs_stopf(loc, "C++ exception: %s", what); }
#endif

// ---------------------------------------------------------------- Python

#ifdef CS_PYTHON
#include <setjmp.h>
static __thread jmp_buf *cs_py_catch;       // set while Py.attempt is running
static __thread cs_str *cs_py_caught;
static __attribute__((noreturn, cold)) void cs_py_fail(int loc) {
    PyObject *t = NULL, *v = NULL, *tb = NULL;
    PyErr_Fetch(&t, &v, &tb);
    PyErr_NormalizeException(&t, &v, &tb);
    const char *tn = t ? ((PyTypeObject *)t)->tp_name : "error";
    PyObject *s = v ? PyObject_Str(v) : NULL;
    const char *msg = s ? PyUnicode_AsUTF8(s) : NULL;
    if (cs_py_catch) {
        // handled by the program: what the interrupted code was holding is not released
        char buf[1024];
        int n = snprintf(buf, sizeof buf, "%s%s%s", tn, msg && *msg ? ": " : "", msg ? msg : "");
        if (n >= (int)sizeof buf) n = (int)sizeof buf - 1;
        cs_py_caught = cs_str_new(buf, n);
        Py_XDECREF(s); Py_XDECREF(t); Py_XDECREF(v); Py_XDECREF(tb);
        if (cs_py_shared) PyGILState_Release(PyGILState_UNLOCKED);
        longjmp(*cs_py_catch, 1);
    }
    cs_stopf(loc, "Python error: %s%s%s", tn, msg && *msg ? ": " : "", msg ? msg : "");
}
static cs_str *cs_py_attempt(cs_closure *task) {
    jmp_buf jb, *outer = cs_py_catch;
    uint64_t calls = cs_tr.depth;
    cs_py_catch = &jb;
    if (setjmp(jb) == 0) {
        ((void (*)(cs_closure *, int64_t, int64_t, int64_t))task->fn)(task, 0, 1, 0);
        cs_py_catch = outer;
        return NULL;
    }
    cs_py_catch = outer;
    cs_tr.depth = calls;            // the calls that were cut short are not running any more
    return cs_py_caught;
}
static __attribute__((noreturn, cold)) void cs_py_wrong(PyObject *o, const char *want, int loc) {
    cs_stopf(loc, "a Python value of type `%s` cannot become %s", Py_TYPE(o)->tp_name, want);
}
static void cs_py_start(void) {
    Py_Initialize();
    // packages of an active virtual environment are found too; Python's own printing is not held back
    PyRun_SimpleString("import sys, os, site\n"
                       "_v = os.environ.get('VIRTUAL_ENV')\n"
                       "if _v:\n"
                       "    site.addsitedir(os.path.join(_v, 'lib', 'python%d.%d' % sys.version_info[:2], 'site-packages'))\n"
                       "sys.stdout.reconfigure(write_through=True)\n");
}
static void cs_py_finish(void) { fflush(stdout); Py_FinalizeEx(); }
static inline PyObject *cs_py_retain(PyObject *o) { if (o) { CS_PY_IN; Py_INCREF(o); CS_PY_OUT; } return o; }
static inline void cs_py_release(PyObject *o) { if (o) { CS_PY_IN; Py_DECREF(o); CS_PY_OUT; } }
static PyObject *cs_py_import(const char *name, int loc) {
    CS_PY_IN;
    PyObject *m = PyImport_ImportModule(name);
    if (!m) cs_py_fail(loc);
    CS_PY_OUT;
    return m;
}
static PyObject *cs_py_getattr(PyObject *o, const char *name, int loc) {
    CS_PY_IN;
    PyObject *r = PyObject_GetAttrString(o, name);
    if (!r) cs_py_fail(loc);
    CS_PY_OUT;
    return r;
}
static void cs_py_setattr(PyObject *o, const char *name, PyObject *v, int loc) {
    CS_PY_IN;
    if (PyObject_SetAttrString(o, name, v) != 0) cs_py_fail(loc);
    CS_PY_OUT;
}
static PyObject *cs_py_call(PyObject *f, PyObject **args, int n, int loc) {
    fflush(stdout);                 // what this program printed so far comes before what Python prints
    CS_PY_IN;
    PyObject *t = PyTuple_New(n);
    if (!t) cs_py_fail(loc);
    for (int i = 0; i < n; i++) { Py_INCREF(args[i]); PyTuple_SET_ITEM(t, i, args[i]); }
    PyObject *r = PyObject_CallObject(f, t);
    Py_DECREF(t);
    if (!r) cs_py_fail(loc);
    CS_PY_OUT;
    return r;
}
static PyObject *cs_py_getitem(PyObject *o, PyObject *k, int loc) {
    CS_PY_IN;
    PyObject *r = PyObject_GetItem(o, k);
    if (!r) cs_py_fail(loc);
    CS_PY_OUT;
    return r;
}
static void cs_py_setitem(PyObject *o, PyObject *k, PyObject *v, int loc) {
    CS_PY_IN;
    if (PyObject_SetItem(o, k, v) != 0) cs_py_fail(loc);
    CS_PY_OUT;
}
static PyObject *cs_py_binop(int op, PyObject *a, PyObject *b, int loc) {
    CS_PY_IN;
    PyObject *r = op == '+' ? PyNumber_Add(a, b) : op == '-' ? PyNumber_Subtract(a, b) : op == '*' ? PyNumber_Multiply(a, b)
                : op == '/' ? PyNumber_TrueDivide(a, b) : PyNumber_Remainder(a, b);
    if (!r) cs_py_fail(loc);
    CS_PY_OUT;
    return r;
}
static bool cs_py_cmp(int op, PyObject *a, PyObject *b, int loc) {
    CS_PY_IN;
    int r = PyObject_RichCompareBool(a, b, op);
    if (r < 0) cs_py_fail(loc);
    CS_PY_OUT;
    return r != 0;
}
static int64_t cs_py_len(PyObject *o, int loc) {
    CS_PY_IN;
    Py_ssize_t n = PyObject_Length(o);
    if (n < 0) cs_py_fail(loc);
    CS_PY_OUT;
    return (int64_t)n;
}
static PyObject *cs_py_iter(PyObject *o, int loc) {
    CS_PY_IN;
    PyObject *r = PyObject_GetIter(o);
    if (!r) cs_py_fail(loc);
    CS_PY_OUT;
    return r;
}
static PyObject *cs_py_next(PyObject *it, int loc) {       // NULL when there is nothing left
    CS_PY_IN;
    PyObject *r = PyIter_Next(it);
    if (!r && PyErr_Occurred()) cs_py_fail(loc);
    CS_PY_OUT;
    return r;
}
static bool cs_py_eq(PyObject *a, PyObject *b) {
    CS_PY_IN;
    int r = PyObject_RichCompareBool(a, b, Py_EQ);
    if (r < 0) { PyErr_Clear(); r = 0; }
    CS_PY_OUT;
    return r != 0;
}
static uint64_t cs_py_hash(PyObject *o) {
    CS_PY_IN;
    Py_hash_t h = PyObject_Hash(o);
    if (h == -1 && PyErr_Occurred()) { PyErr_Clear(); h = 0; }
    CS_PY_OUT;
    return cs_hash_u64((uint64_t)h);
}
static void cs_py_show(cs_buf *b, PyObject *o, bool quoted) {
    CS_PY_IN;
    PyObject *s = quoted ? PyObject_Repr(o) : PyObject_Str(o);
    Py_ssize_t n = 0;
    const char *p = s ? PyUnicode_AsUTF8AndSize(s, &n) : NULL;
    if (p) cs_buf_put(b, p, (int64_t)n);
    else { PyErr_Clear(); cs_buf_puts(b, "<Python value>"); }
    Py_XDECREF(s);
    CS_PY_OUT;
}
// Python to CSafe: each of these tests what it was given.
static int64_t cs_py_to_int(PyObject *o, int64_t lo, int64_t hi, const char *ty, int loc) {
    CS_PY_IN;
    if (PyFloat_Check(o) || PyBool_Check(o)) cs_py_wrong(o, "a whole number", loc);
    PyObject *ix = PyNumber_Index(o);
    if (!ix) { PyErr_Clear(); cs_py_wrong(o, "a whole number", loc); }
    int over = 0;
    long long v = PyLong_AsLongLongAndOverflow(ix, &over);
    if (over || v < lo || v > hi) {
        PyObject *s = PyObject_Str(ix);
        cs_stopf(loc, "%s does not fit in %s", s ? PyUnicode_AsUTF8(s) : "this Python number", ty);
    }
    Py_DECREF(ix);
    CS_PY_OUT;
    return (int64_t)v;
}
static uint64_t cs_py_to_u64(PyObject *o, int loc) {
    CS_PY_IN;
    if (PyFloat_Check(o) || PyBool_Check(o)) cs_py_wrong(o, "a whole number", loc);
    PyObject *ix = PyNumber_Index(o);
    if (!ix) { PyErr_Clear(); cs_py_wrong(o, "a whole number", loc); }
    unsigned long long v = PyLong_AsUnsignedLongLong(ix);
    if (v == (unsigned long long)-1 && PyErr_Occurred()) {
        PyErr_Clear();
        PyObject *s = PyObject_Str(ix);
        cs_stopf(loc, "%s does not fit in u64", s ? PyUnicode_AsUTF8(s) : "this Python number");
    }
    Py_DECREF(ix);
    CS_PY_OUT;
    return (uint64_t)v;
}
static double cs_py_to_float(PyObject *o, int loc) {
    CS_PY_IN;
    if (PyBool_Check(o) || PyUnicode_Check(o)) cs_py_wrong(o, "a number", loc);
    double d = PyFloat_AsDouble(o);
    if (d == -1.0 && PyErr_Occurred()) { PyErr_Clear(); cs_py_wrong(o, "a number", loc); }
    CS_PY_OUT;
    return d;
}
static bool cs_py_to_bool(PyObject *o, int loc) {
    CS_PY_IN;
    int r = PyObject_IsTrue(o);
    if (r < 0) cs_py_fail(loc);
    CS_PY_OUT;
    return r != 0;
}
static cs_str *cs_py_to_str(PyObject *o, int loc) {
    CS_PY_IN;
    if (!PyUnicode_Check(o)) cs_py_wrong(o, "a `string`", loc);
    Py_ssize_t n = 0;
    const char *p = PyUnicode_AsUTF8AndSize(o, &n);
    if (!p) cs_py_fail(loc);
    cs_str *s = cs_str_new(p, (int64_t)n);
    CS_PY_OUT;
    return s;
}
static uint32_t cs_py_to_char(PyObject *o, int loc) {
    CS_PY_IN;
    if (!PyUnicode_Check(o) || PyUnicode_GetLength(o) != 1) cs_py_wrong(o, "a `char` (text of exactly one character)", loc);
    uint32_t c = (uint32_t)PyUnicode_ReadChar(o, 0);
    CS_PY_OUT;
    return c;
}
static PyObject *cs_py_from_str(cs_str *s, int loc) {
    CS_PY_IN;
    PyObject *r = PyUnicode_DecodeUTF8((const char *)s->d, (Py_ssize_t)s->len, "strict");
    if (!r) cs_py_fail(loc);
    CS_PY_OUT;
    return r;
}
static PyObject *cs_py_check(PyObject *o, int loc) { if (!o) cs_py_fail(loc); return o; }
// The items of any Python sequence or other iterable, as a list or tuple to read from.
static PyObject *cs_py_items(PyObject *o, const char *want, int loc) {
    if (PyUnicode_Check(o) || PyBytes_Check(o) || PyDict_Check(o)) cs_py_wrong(o, want, loc);
    PyObject *f = PySequence_Fast(o, "");
    if (!f) { PyErr_Clear(); cs_py_wrong(o, want, loc); }
    return f;
}
#endif

// ---------------------------------------------------------------- start-up

static void cs_on_segv(int sig, siginfo_t *si, void *ctx) {
    (void)sig; (void)ctx;
    char *a = (char *)si->si_addr;
    cs_stop_one(true);
    fflush(stdout);
    bool stack = a >= cs_stack_lo - 65536 && a < cs_stack_hi;
    cs_errf("%sstop:%s %s%s%s\n", CS_C_STOP, CS_C_RESET, CS_C_BOLD, stack ? "out of stack" : "internal error: the program touched memory it should not have", CS_C_RESET);
    if (stack) cs_stop_rest(NULL, CS_C_STOP, -1);
    _exit(70);
}
static void cs_rt_init(int argc, char **argv) {
    cs_argc = argc;
    cs_argv = argv;
    static char buf[1 << 16];
    setvbuf(stdout, buf, _IOFBF, sizeof buf);
    struct rlimit rl;
    char here;
    cs_stack_hi = &here + 65536;
    if (getrlimit(RLIMIT_STACK, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY) cs_stack_lo = cs_stack_hi - rl.rlim_cur - 65536;
    else cs_stack_lo = cs_stack_hi - ((size_t)1 << 30);
    static char alt[1 << 16];
    stack_t ss = { alt, 0, sizeof alt };
    sigaltstack(&ss, NULL);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = cs_on_segv;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
}
#endif
