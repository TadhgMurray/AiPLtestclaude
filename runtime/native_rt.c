// The run-time image for programs built by the native code generator.
//
// This file is compiled once, when the compiler itself is built, into a static
// executable (build/csafe_rt.bin) whose symbol table is kept. Building a CSafe
// program with `--backend native` copies that image, adds the program's code and
// data as new segments, and points `csn_prog` at them. Everything the generated
// code calls is an ordinary function here named csn_*; they wrap csafe_rt.h, so
// both code generators share one run-time library.
//
// Values are passed the System V way; anything bigger than a word is passed by
// pointer. Per-type behaviour (retain, release, equality, hashing, text form,
// ordering) is driven by csn_type tables the compiler writes (see src/x64_abi.h).
#ifdef CSN_DEBUG_ALLOC
// A checking build (make build/csafe_rt_debug.bin): every block comes from malloc,
// and with CSN_ALLOC_REPORT set the program says at exit how many are still alive.
#define CS_USE_MALLOC
#define _GNU_SOURCE
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
static long csn_live;               // counted atomically: tasks make and free blocks too
#define DBG_MAGIC 0x5AFE5AFE5AFE5AFEull
static void *dbg_malloc(size_t n) {
    unsigned long long *p = malloc(n + 16);
    if (!p) return NULL;
    p[0] = DBG_MAGIC; p[1] = n;
    __atomic_fetch_add(&csn_live, 1, __ATOMIC_RELAXED);
    return p + 2;
}
static void *dbg_calloc(size_t a, size_t b) { void *p = dbg_malloc(a * b); if (p) memset(p, 0, a * b); return p; }
static void dbg_free(void *q) {
    if (!q) return;
    unsigned long long *p = (unsigned long long *)q - 2;
    if (p[0] != DBG_MAGIC) { free(q); return; }        // a block the C library made (getline)
    p[0] = 0;
    memset(q, 0xdd, p[1]);
    __atomic_fetch_sub(&csn_live, 1, __ATOMIC_RELAXED);
    free(p);
}
static void *dbg_realloc(void *q, size_t n) {
    if (!q) return dbg_malloc(n);
    unsigned long long *p = (unsigned long long *)q - 2;
    void *r = dbg_malloc(n);
    memcpy(r, q, p[1] < n ? p[1] : n);
    dbg_free(q);
    return r;
}
static int dbg_memalign(void **out, size_t a, size_t n) { (void)a; *out = dbg_malloc(n); return *out ? 0 : 12; }
#define malloc dbg_malloc
#define calloc dbg_calloc
#define realloc dbg_realloc
#define free dbg_free
#define posix_memalign dbg_memalign
#endif
// Native programs always use the object header with a weak-cell field, and the
// image always has the pool of worker threads (CS_PARALLEL): parallel forms run on
// one worker per core, or on as many as CSAFE_THREADS says, exactly as in a program
// built through C. The pool starts at the first parallel form, so a program without
// one never makes a thread.
//
// What the generated code shares with this file while tasks run:
//   cs_par_active   not zero while tasks run, and from the program's first `spawn` to
//                   its end. Counts of users are then changed atomically, here
//                   (CS_RC_INC, CS_RC_DEC0) and in the generated code, which tests the
//                   flag before each change. A program without parallel code is
//                   generated without the tests.
//   cs_tr           the calls noted under `--trace`: one for each thread. The
//                   generated code reaches it through the thread pointer (%fs), at
//                   the offset the linker put in csn_tr_tpoff.
// Everything else the generated code writes to is in its own stack frame, in a block
// it owns, or in storage the checker gave to one task.
#define CS_WEAK 1
#define CS_PARALLEL 1
#define CS_PAR_STORAGE __attribute__((used))                // cs_par_active is a symbol of the image: the generated code reads it
#define CS_TRACE_STORAGE __attribute__((used)) __thread     // cs_tr too: the generated code writes to this thread's
#include "csafe_rt.h"
#include "../src/x64_abi.h"
// csn_tr_tpoff: where cs_tr is, counted from the thread pointer. The linker works it out.
__asm__(".pushsection .rodata\n"
        ".globl csn_tr_tpoff\n.type csn_tr_tpoff,@object\n.size csn_tr_tpoff,8\n"
        "csn_tr_tpoff: .quad cs_tr@tpoff\n"
        ".popsection\n");

#define CSN __attribute__((used, noinline))

typedef struct csn_type csn_type;
typedef struct { int64_t off; const csn_type *t; const char *name; } csn_field;
typedef struct { const char *name; int64_t nfields; const csn_field *fields; } csn_case;
struct csn_type {
    cs_tdesc td;
    int64_t kind;
    const csn_type *elem, *val;
    const char *name;
    int64_t nfields;
    const csn_field *fields;
    int64_t ncases;
    const csn_case *cases;
    void *cmpfn;
    const cs_class *cls;
    int64_t voff;
    int64_t objsize;
    void *showfn;
};
_Static_assert(sizeof(csn_type) == CSN_T_WORDS * 8, "csn_type layout");
_Static_assert(__builtin_offsetof(csn_type, kind) == CSN_T_KIND, "csn_type layout");
_Static_assert(__builtin_offsetof(csn_type, objsize) == CSN_T_OBJSIZE, "csn_type layout");
_Static_assert(__builtin_offsetof(csn_type, cmpfn) == CSN_T_CMPFN && __builtin_offsetof(csn_type, showfn) == CSN_T_SHOWFN, "csn_type layout");
_Static_assert(sizeof(cs_buf) == CSN_BUF_SIZE, "cs_buf layout");
_Static_assert(sizeof(cs_gen) == CSN_GEN_HDR, "cs_gen layout");
_Static_assert(__builtin_offsetof(cs_gen, state) == CSN_GEN_STATE, "cs_gen layout");
_Static_assert(sizeof(cs_closure) == CSN_CLO_HDR, "cs_closure layout");
_Static_assert(sizeof(cs_obj) == CSN_OBJ_HDR, "cs_obj layout");

// Filled in by the compiler in the finished executable. The initial values keep it
// in the file's data, where it can be patched.
struct { int64_t (*entry)(void); const cs_loc *locs; int64_t flags; } csn_prog __attribute__((used)) = { (int64_t (*)(void))1, (const cs_loc *)1, 2 };
_Static_assert(sizeof(csn_prog) == 8 * CSN_P_WORDS && __builtin_offsetof(cs_trace, at) == 8 && __builtin_offsetof(cs_trace, req) == CSN_TRACE_REQ && CS_TRACE_KEPT == CSN_TRACE_KEPT, "csn_prog and cs_trace layouts");

#ifdef CSN_DEBUG_ALLOC
static long csn_live_start;
static void csn_report(void) {
    if (getenv("CSN_ALLOC_REPORT")) fprintf(stderr, "csn: %ld blocks alive at exit\n", csn_live - csn_live_start);
}
#endif

int main(int argc, char **argv) {
    cs_rt_init(argc, argv);
    cs_locp = csn_prog.locs;
    cs_trace_on = (csn_prog.flags & CSN_F_TRACE) != 0;
    // Only code generated with the tests of cs_par_active may run on several threads. (A program
    // without the flag has no parallel form to run; this makes sure of it.)
    if (!(csn_prog.flags & CSN_F_THREADS)) cs_par_threads = 1;
#ifdef CSN_DEBUG_ALLOC
    csn_live_start = csn_live;
    atexit(csn_report);
#endif
    int64_t r = csn_prog.entry();
    cs_wait_tasks();            // `main` has returned: the tasks it spawned finish first
    fflush(stdout);
    return (int)r;
}

// ---------------------------------------------------------------- stops

CSN void csn_stop_arith(int64_t a, int64_t b, int loc, int code) { cs_stop_arith(loc, code, a, b); }
// a u64 product that does not fit: rdx:rax held all of it, rcx the right operand
CSN void csn_stop_mulu(uint64_t lo, uint64_t hi, uint64_t b, int loc, int swap) {
    cs_stop_arith(loc, CS_K_U64 | CS_OP_MUL << 3 | swap, (int64_t)(uint64_t)((((unsigned __int128)hi << 64) | lo) / b), (int64_t)b);
}
CSN void csn_stop_shift(int64_t n, int loc) { cs_stop_shift(n, loc); }
CSN void csn_stop_index(int64_t i, int64_t n, int loc, int what) { cs_stop_index(i, n, loc, what); }
CSN void csn_stop_index_end(int64_t k, int64_t n, int loc) { cs_stop_index(-k, n, loc, false); }
CSN void csn_unreachable(int loc) { cs_unreachable(loc); }
CSN void csn_stop_check(int loc, int kind) { cs_stop_check(loc, kind); }
CSN void csn_stop_requires(int loc, int from) { cs_stop_requires(loc, from); }
CSN void csn_stop_msg(int loc, cs_str *m) { cs_stopf(loc, "%.*s", (int)m->len, (const char *)m->d); }
CSN void csn_stop_fit(int64_t v, int is_unsigned, const char *ty, int loc) {
    cs_stop_fit(is_unsigned ? (__int128)(uint64_t)v : (__int128)v, ty, loc);
}
CSN double csn_f2i_check(double d, double lo, double hi, const char *ty, int loc) { return cs_f2i_check(trunc(d), lo, hi, ty, loc); }

// ---------------------------------------------------------------- memory

CSN void *csn_alloc(int64_t n) { return cs_small_alloc((size_t)n); }
CSN void *csn_alloc0(int64_t n) { return cs_small_alloc0((size_t)n); }
CSN void csn_str_free(cs_str *s) { cs_str_free(s); }
CSN void csn_list_free(cs_list *l, const cs_tdesc *td) { cs_list_free(l, td); }
CSN void csn_map_free(cs_map *m, const cs_tdesc *kd, const cs_tdesc *vd) { cs_map_free(m, kd, vd); }
// The drop function may leave one object it held in cs_obj_tail (see csn_obj_drop);
// that one is released here, by cs_obj_release's loop.
CSN void csn_obj_free(cs_obj *o) {
    size_t n = o->cls->size;
    cs_weak_gone(o);
    o->cls->drop(o);
    cs_small_free(o, n);
    cs_obj *tail = cs_obj_tail;
    cs_obj_tail = NULL;
    cs_obj_release(tail);
}
CSN void csn_clo_free(cs_closure *c) { if (c->drop) c->drop(c); cs_small_free(c, c->size); }
CSN void csn_gen_free(cs_gen *g) { g->drop(g); cs_small_free(g, g->size); }

CSN void csn_str_release(cs_str *s) { cs_str_release(s); }
CSN void csn_list_release(cs_list *l, const cs_tdesc *td) { cs_list_release(l, td); }
CSN void csn_map_release(cs_map *m, const cs_tdesc *kd, const cs_tdesc *vd) { cs_map_release(m, kd, vd); }
CSN void csn_obj_release(cs_obj *o) { cs_obj_release(o); }
CSN void csn_clo_release(cs_closure *c) { cs_clo_release(c); }
CSN void csn_gen_release(cs_gen *g) { cs_gen_release(g); }

// ---------------------------------------------------------------- Mutex, Atomic, counts

// Mutex<T> and Atomic<int> are the run-time library's own (cs_mutex, cs_atomic).
_Static_assert(__builtin_offsetof(cs_mutex, val) == CSN_MUTEX_VAL, "cs_mutex layout");
// any counted block: the count comes first
typedef struct { int64_t rc; } csn_counted;

// ---------------------------------------------------------------- generic per-type behaviour

static void g_release(const csn_type *t, void *p);
static void g_retain(const csn_type *t, void *p);
static void fields_release(const csn_field *f, int64_t n, char *base) {
    for (int64_t i = 0; i < n; i++) if (f[i].t->td.release) g_release(f[i].t, base + f[i].off);
}
static void fields_retain(const csn_field *f, int64_t n, char *base) {
    for (int64_t i = 0; i < n; i++) if (f[i].t->td.retain) g_retain(f[i].t, base + f[i].off);
}

static void g_retain(const csn_type *t, void *p) {
    switch (t->kind) {
    case CSN_STR: case CSN_LIST: case CSN_MAP: case CSN_SET: case CSN_FUNC: case CSN_STREAM: case CSN_CLASS: case CSN_BENUM: case CSN_OPTP:
    case CSN_MUTEX: case CSN_ATOMIC: case CSN_WEAK: case CSN_TASK: case CSN_CHAN: {
        csn_counted *o = *(csn_counted **)p;
        if (o && CS_RC(o) >= 0) CS_RC_INC(o);
        return;
    }
    case CSN_IFACE: { cs_obj *o = *(cs_obj **)p; cs_obj_retain(o); return; }
    case CSN_TUPLE: case CSN_STRUCT: case CSN_RECORD: fields_retain(t->fields, t->nfields, p); return;
    case CSN_OPTV: if (*(bool *)p && t->elem->td.retain) g_retain(t->elem, (char *)p + t->voff); return;
    case CSN_ARRAY:
        if (t->elem->td.retain) for (int64_t i = 0; i < t->nfields; i++) g_retain(t->elem, (char *)p + i * t->elem->td.size);
        return;
    default: return;
    }
}

// A long chain of linked cases (a list built from Cons cells) is released in a loop:
// the last field, when it is another boxed enum, is released after the block is freed.
static void benum_release(const csn_type *t, char *v) {
    for (;;) {
        csn_counted *o = (csn_counted *)v;
        if (!o || CS_RC(o) <= 0 || !CS_RC_DEC0(o)) return;
        int32_t tag = *(int32_t *)(v + CSN_BENUM_TAG);
        const csn_case *c = &t->cases[tag];
        int64_t n = c->nfields;
        const csn_type *nt = NULL;
        char *next = NULL;
        if (n > 0) {
            const csn_type *lt = c->fields[n - 1].t;
            if (lt->kind == CSN_OPTP) lt = lt->elem;
            if (lt->kind == CSN_BENUM) { nt = lt; next = *(char **)(v + c->fields[n - 1].off); n--; }
        }
        fields_release(c->fields, n, v);
        cs_small_free(v, (size_t)t->objsize);
        if (!nt) return;
        t = nt;
        v = next;
    }
}

static void g_release(const csn_type *t, void *p) {
    switch (t->kind) {
    case CSN_STR: cs_str_release(*(cs_str **)p); return;
    case CSN_LIST: cs_list_release(*(cs_list **)p, &t->elem->td); return;
    case CSN_MAP: cs_map_release(*(cs_map **)p, &t->elem->td, &t->val->td); return;
    case CSN_SET: cs_map_release(*(cs_map **)p, &t->elem->td, NULL); return;
    case CSN_FUNC: cs_clo_release(*(cs_closure **)p); return;
    case CSN_STREAM: cs_gen_release(*(cs_gen **)p); return;
    case CSN_CLASS: case CSN_IFACE: cs_obj_release(*(cs_obj **)p); return;
    case CSN_BENUM: benum_release(t, *(char **)p); return;
    case CSN_MUTEX: cs_mutex_release(*(cs_mutex **)p); return;
    case CSN_ATOMIC: cs_atomic_release(*(cs_atomic **)p); return;
    case CSN_TASK: cs_task_release(*(cs_task **)p); return;
    case CSN_CHAN: cs_chan_release(*(cs_chan **)p); return;
    case CSN_WEAK: cs_weak_release(*(cs_weak **)p); return;
    case CSN_OPTP: if (t->elem->td.release) g_release(t->elem, p); return;
    case CSN_TUPLE: case CSN_STRUCT: case CSN_RECORD: fields_release(t->fields, t->nfields, p); return;
    case CSN_OPTV: if (*(bool *)p && t->elem->td.release) g_release(t->elem, (char *)p + t->voff); return;
    case CSN_ARRAY:
        if (t->elem->td.release) for (int64_t i = 0; i < t->nfields; i++) g_release(t->elem, (char *)p + i * t->elem->td.size);
        return;
    default: return;
    }
}

static int64_t ival(const csn_type *t, const void *p) {
    switch (t->kind) {
    case CSN_BOOL: case CSN_U8: return *(const uint8_t *)p;
    case CSN_I8: return *(const int8_t *)p;
    case CSN_I16: return *(const int16_t *)p;
    case CSN_U16: return *(const uint16_t *)p;
    case CSN_I32: case CSN_ENUM: return *(const int32_t *)p;
    case CSN_U32: case CSN_CHAR: return *(const uint32_t *)p;
    default: return *(const int64_t *)p;
    }
}
static double fval(const csn_type *t, const void *p) { return t->kind == CSN_F32 ? (double)*(const float *)p : *(const double *)p; }

static bool g_eq(const csn_type *t, const void *a, const void *b);
static bool fields_eq(const csn_field *f, int64_t n, const char *a, const char *b) {
    for (int64_t i = 0; i < n; i++) if (!g_eq(f[i].t, a + f[i].off, b + f[i].off)) return false;
    return true;
}
static bool g_eq(const csn_type *t, const void *a, const void *b) {
    switch (t->kind) {
    case CSN_F64: case CSN_F32: return fval(t, a) == fval(t, b);
    case CSN_U64: return *(const uint64_t *)a == *(const uint64_t *)b;
    case CSN_STR: return cs_str_eq(*(cs_str **)a, *(cs_str **)b);
    case CSN_LIST: return cs_list_eq(*(cs_list **)a, *(cs_list **)b, &t->elem->td);
    case CSN_MAP: return cs_map_eq(*(cs_map **)a, *(cs_map **)b, &t->elem->td, &t->val->td);
    case CSN_SET: return cs_map_eq(*(cs_map **)a, *(cs_map **)b, &t->elem->td, NULL);
    case CSN_FUNC: case CSN_STREAM: case CSN_CLASS: case CSN_IFACE: case CSN_MUTEX: case CSN_ATOMIC: case CSN_WEAK: case CSN_TASK: case CSN_CHAN:
        return *(void **)a == *(void **)b;
    case CSN_RANGE: return ((const int64_t *)a)[0] == ((const int64_t *)b)[0] && ((const int64_t *)a)[1] == ((const int64_t *)b)[1];
    case CSN_TUPLE: case CSN_STRUCT: case CSN_RECORD: return fields_eq(t->fields, t->nfields, a, b);
    case CSN_ARRAY:
        for (int64_t i = 0; i < t->nfields; i++)
            if (!g_eq(t->elem, (const char *)a + i * t->elem->td.size, (const char *)b + i * t->elem->td.size)) return false;
        return true;
    case CSN_OPTP: {
        void *x = *(void **)a, *y = *(void **)b;
        if (!x || !y) return x == y;
        return g_eq(t->elem, a, b);
    }
    case CSN_OPTV: {
        bool x = *(const bool *)a, y = *(const bool *)b;
        if (!x || !y) return x == y;
        return g_eq(t->elem, (const char *)a + t->voff, (const char *)b + t->voff);
    }
    case CSN_BENUM: {
        const char *x = *(char **)a, *y = *(char **)b;
        if (x == y) return true;
        int32_t tx = *(const int32_t *)(x + CSN_BENUM_TAG), ty = *(const int32_t *)(y + CSN_BENUM_TAG);
        if (tx != ty) return false;
        return fields_eq(t->cases[tx].fields, t->cases[tx].nfields, x, y);
    }
    default: return ival(t, a) == ival(t, b);
    }
}

static uint64_t g_hash(const csn_type *t, const void *a) {
    switch (t->kind) {
    case CSN_F64: case CSN_F32: {
        double d = fval(t, a);
        if (d == 0) d = 0;
        uint64_t u;
        memcpy(&u, &d, 8);
        return cs_hash_u64(u);
    }
    case CSN_STR: return cs_str_hash(*(cs_str **)a);
    case CSN_LIST: return cs_list_hash(*(cs_list **)a, &t->elem->td);
    case CSN_MAP: return cs_map_hash(*(cs_map **)a, &t->elem->td, &t->val->td);
    case CSN_SET: return cs_map_hash(*(cs_map **)a, &t->elem->td, NULL);
    case CSN_FUNC: case CSN_STREAM: case CSN_CLASS: case CSN_IFACE: case CSN_MUTEX: case CSN_ATOMIC: case CSN_WEAK: case CSN_TASK: case CSN_CHAN:
        return cs_hash_u64((uint64_t)(uintptr_t) * (void **)a);
    case CSN_RANGE: return cs_hash_u64((uint64_t)((const int64_t *)a)[0] * 31u + (uint64_t)((const int64_t *)a)[1]);
    case CSN_TUPLE: case CSN_STRUCT: case CSN_RECORD: {
        uint64_t h = 0x9e3779b97f4a7c15ull;
        for (int64_t i = 0; i < t->nfields; i++) h = cs_hash_u64(h ^ g_hash(t->fields[i].t, (const char *)a + t->fields[i].off));
        return h;
    }
    case CSN_ARRAY: {
        uint64_t h = 0x9e3779b97f4a7c15ull;
        for (int64_t i = 0; i < t->nfields; i++) h = cs_hash_u64(h ^ g_hash(t->elem, (const char *)a + i * t->elem->td.size));
        return h;
    }
    case CSN_OPTP: return *(void **)a ? g_hash(t->elem, a) : 7;
    case CSN_OPTV: return *(const bool *)a ? g_hash(t->elem, (const char *)a + t->voff) : 7;
    case CSN_BENUM: {
        const char *v = *(char **)a;
        int32_t tag = *(const int32_t *)(v + CSN_BENUM_TAG);
        uint64_t h = cs_hash_u64((uint64_t)tag + 1);
        const csn_case *c = &t->cases[tag];
        for (int64_t i = 0; i < c->nfields; i++) h = cs_hash_u64(h ^ g_hash(c->fields[i].t, v + c->fields[i].off));
        return h;
    }
    default: return cs_hash_u64((uint64_t)ival(t, a));
    }
}

static void g_show(const csn_type *t, cs_buf *b, const void *a, bool q);
static void show_fields(cs_buf *b, const csn_field *f, int64_t n, const char *base, bool names) {
    for (int64_t i = 0; i < n; i++) {
        if (i) cs_buf_puts(b, ", ");
        if (names) { cs_buf_puts(b, f[i].name); cs_buf_puts(b, ": "); }
        g_show(f[i].t, b, base + f[i].off, true);
    }
}
// A type that lists `Printable` gives its own text: the program's function for it takes the
// value (which it owns: a struct by the address of a copy) and gives a string.
static void show_own(const csn_type *t, cs_buf *b, const void *a) {
    cs_str *s;
    if (t->kind == CSN_STRUCT) {
        int64_t n = t->td.size;
        char x[n ? n : 1];
        memcpy(x, a, (size_t)n);
        g_retain(t, x);
        s = ((cs_str *(*)(void *))t->showfn)(x);
    } else if (t->kind == CSN_ENUM) {
        s = ((cs_str *(*)(int64_t))t->showfn)(*(const int32_t *)a);
    } else {
        g_retain(t, (void *)a);
        s = ((cs_str *(*)(void *))t->showfn)(*(void **)a);
    }
    cs_show_str(b, s, false);
    cs_str_release(s);
}
static void g_show(const csn_type *t, cs_buf *b, const void *a, bool q) {
    if (t->showfn && t->kind != CSN_CLASS) { show_own(t, b, a); return; }
    switch (t->kind) {
    case CSN_BOOL: cs_show_bool(b, *(const bool *)a); return;
    case CSN_U64: cs_show_u64(b, *(const uint64_t *)a); return;
    case CSN_F64: case CSN_F32: cs_show_float(b, fval(t, a)); return;
    case CSN_CHAR: cs_show_char(b, *(const uint32_t *)a, q); return;
    case CSN_STR: cs_show_str(b, *(cs_str **)a, q); return;
    case CSN_LIST: cs_list_show(b, *(cs_list **)a, &t->elem->td); return;
    case CSN_MAP: cs_map_show(b, *(cs_map **)a, &t->elem->td, &t->val->td); return;
    case CSN_SET: cs_map_show(b, *(cs_map **)a, &t->elem->td, NULL); return;
    case CSN_FUNC: cs_buf_puts(b, "<function>"); return;
    case CSN_STREAM: cs_buf_puts(b, "<stream>"); return;
    case CSN_MUTEX: cs_buf_puts(b, "<mutex>"); return;
    case CSN_ATOMIC: cs_buf_puts(b, "<atomic>"); return;
    case CSN_TASK: cs_buf_puts(b, "<task>"); return;
    case CSN_CHAN: cs_buf_puts(b, "<channel>"); return;
    case CSN_WEAK: { cs_weak *w = *(cs_weak **)a; cs_buf_puts(b, w && w->obj ? "<weak>" : "none"); return; }
    case CSN_RANGE: cs_show_int(b, ((const int64_t *)a)[0]); cs_buf_puts(b, ".."); cs_show_int(b, ((const int64_t *)a)[1]); return;
    case CSN_TUPLE: cs_buf_putc(b, '('); show_fields(b, t->fields, t->nfields, a, false); cs_buf_putc(b, ')'); return;
    case CSN_STRUCT: cs_buf_puts(b, t->name); cs_buf_putc(b, '{'); show_fields(b, t->fields, t->nfields, a, true); cs_buf_putc(b, '}'); return;
    case CSN_ARRAY:
        cs_buf_putc(b, '[');
        for (int64_t i = 0; i < t->nfields; i++) {
            if (i) cs_buf_puts(b, ", ");
            g_show(t->elem, b, (const char *)a + i * t->elem->td.size, true);
        }
        cs_buf_putc(b, ']');
        return;
    case CSN_OPTP: if (!*(void **)a) cs_buf_puts(b, "none"); else g_show(t->elem, b, a, q); return;
    case CSN_OPTV: if (!*(const bool *)a) cs_buf_puts(b, "none"); else g_show(t->elem, b, (const char *)a + t->voff, q); return;
    case CSN_CLASS: case CSN_IFACE: { cs_obj *o = *(cs_obj **)a; o->cls->show(b, o); return; }
    case CSN_ENUM: cs_buf_puts(b, t->cases[*(const int32_t *)a].name); return;
    case CSN_BENUM: {
        const char *v = *(char **)a;
        const csn_case *c = &t->cases[*(const int32_t *)(v + CSN_BENUM_TAG)];
        cs_buf_puts(b, c->name);
        if (c->nfields) { cs_buf_putc(b, '('); show_fields(b, c->fields, c->nfields, v, false); cs_buf_putc(b, ')'); }
        return;
    }
    default: cs_show_int(b, ival(t, a)); return;
    }
}

static int sign64(int64_t r) { return (r > 0) - (r < 0); }
static int g_cmp(const csn_type *t, const void *a, const void *b) {
    switch (t->kind) {
    case CSN_F64: case CSN_F32: { double x = fval(t, a), y = fval(t, b); return (x > y) - (x < y); }
    case CSN_U64: { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return (x > y) - (x < y); }
    case CSN_STR: return cs_str_cmp(*(cs_str **)a, *(cs_str **)b);
    case CSN_LIST: return cs_list_cmp(*(cs_list **)a, *(cs_list **)b, &t->elem->td);
    case CSN_TUPLE:
        for (int64_t i = 0; i < t->nfields; i++) {
            int c = g_cmp(t->fields[i].t, (const char *)a + t->fields[i].off, (const char *)b + t->fields[i].off);
            if (c) return c;
        }
        return 0;
    case CSN_ARRAY:
        for (int64_t i = 0; i < t->nfields; i++) {
            int c = g_cmp(t->elem, (const char *)a + i * t->elem->td.size, (const char *)b + i * t->elem->td.size);
            if (c) return c;
        }
        return 0;
    // A type that lists `Ordered`: the program's function for it takes the two values, which it owns.
    case CSN_STRUCT: {
        int64_t n = t->td.size;
        char x[n ? n : 1], y[n ? n : 1];
        memcpy(x, a, (size_t)n);
        memcpy(y, b, (size_t)n);
        g_retain(t, x);
        g_retain(t, y);
        return sign64(((int64_t (*)(void *, void *))t->cmpfn)(x, y));
    }
    case CSN_CLASS: case CSN_BENUM:
        g_retain(t, (void *)a);
        g_retain(t, (void *)b);
        return sign64(((int64_t (*)(void *, void *))t->cmpfn)(*(void **)a, *(void **)b));
    case CSN_ENUM:
        return sign64(((int64_t (*)(int64_t, int64_t))t->cmpfn)(*(const int32_t *)a, *(const int32_t *)b));
    default: { int64_t x = ival(t, a), y = ival(t, b); return (x > y) - (x < y); }
    }
}

CSN void csn_g_retain(const csn_type *t, void *p) { g_retain(t, p); }
CSN void csn_g_release(const csn_type *t, void *p) { g_release(t, p); }
CSN bool csn_g_eq(const csn_type *t, const void *a, const void *b) { return g_eq(t, a, b); }
CSN uint64_t csn_g_hash(const csn_type *t, const void *a) { return g_hash(t, a); }
CSN void csn_g_show(const csn_type *t, cs_buf *b, const void *a, bool q) { g_show(t, b, a, q); }
// one value of a failed condition, for the note of the stop that follows (cs_note_val)
CSN void csn_note_val(const char *label, const csn_type *t, const void *a) {
    cs_buf b = {0};
    g_show(t, &b, a, true);
    cs_note_add(label, b.p ? b.p : "", b.len);
    cs_buf_free(&b);
}
CSN int csn_g_cmp(const csn_type *t, const void *a, const void *b) { return g_cmp(t, a, b); }
// The entries of the type table of `string` (x64_types.c emit_td): straight to the string
// functions, where the general ones above would first look at the kind of the type.
CSN void csn_str_tretain(void *p) { cs_str_retain(*(cs_str **)p); }
CSN void csn_str_trelease(void *p) { cs_str_release(*(cs_str **)p); }
CSN bool csn_str_teq(const void *a, const void *b) { return cs_str_eq(*(cs_str *const *)a, *(cs_str *const *)b); }
CSN uint64_t csn_str_thash(const void *a) { return cs_str_hash(*(cs_str *const *)a); }
CSN int csn_str_tcmp(const void *a, const void *b) { return cs_str_cmp(*(cs_str *const *)a, *(cs_str *const *)b); }
// a record's fields, at their offsets from `p` (class objects, closures, boxes)
CSN void csn_rec_drop(const csn_type *t, void *p) { fields_release(t->fields, t->nfields, p); }
// A class object's fields. The last field that holds another object is left in
// cs_obj_tail for cs_obj_release's loop, as the C code generator's drop functions do,
// so that a long chain of objects is not released by a call per link.
CSN void csn_obj_drop(const csn_type *t, void *p) {
    int64_t tail = -1;
    for (int64_t i = 0; i < t->nfields; i++) {
        const csn_type *ft = t->fields[i].t;
        if (ft->kind == CSN_CLASS || (ft->kind == CSN_OPTP && ft->elem->kind == CSN_CLASS)) tail = i;
    }
    for (int64_t i = 0; i < t->nfields; i++)
        if (i != tail && t->fields[i].t->td.release) g_release(t->fields[i].t, (char *)p + t->fields[i].off);
    if (tail >= 0) cs_obj_tail = *(cs_obj **)((char *)p + t->fields[tail].off);
}
CSN void csn_obj_show(const csn_type *t, cs_buf *b, void *o) {
    if (t->showfn) { show_own(t, b, &o); return; }
    cs_buf_puts(b, t->name);
    cs_buf_putc(b, '{');
    show_fields(b, t->fields, t->nfields, o, true);
    cs_buf_putc(b, '}');
}
CSN void csn_box_show(const csn_type *t, cs_buf *b, void *o) { g_show(t, b, (char *)o + CSN_OBJ_HDR, true); }
CSN void csn_benum_release(const csn_type *t, void *v) { benum_release(t, v); }

// (the count of a Mutex or an Atomic has reached zero in the generated code: what cs_mutex_release and cs_atomic_release do then)
CSN void csn_mutex_free(cs_mutex *m) { if (m->td->release) m->td->release(m->val); pthread_mutex_destroy(&m->mu); free(m); }
CSN void csn_atomic_free(cs_atomic *a) { free(a); }
CSN void csn_weak_free(cs_weak *w) { cs_small_free(w, sizeof *w); }
CSN cs_mutex *csn_mutex_new(const cs_tdesc *td, const void *value) { return cs_mutex_new(td, value); }
CSN void csn_mutex_lock(cs_mutex *m, int loc) { cs_mutex_lock(m, loc); }
CSN void csn_mutex_unlock(cs_mutex *m) { cs_mutex_unlock(m); }
CSN cs_atomic *csn_atomic_new(int64_t v) { return cs_atomic_new(v); }
CSN int64_t csn_atomic_add(cs_atomic *a, int64_t n) { return cs_atomic_add(a, n); }
CSN int64_t csn_atomic_get(cs_atomic *a) { return cs_atomic_get(a); }
CSN void csn_atomic_set(cs_atomic *a, int64_t v) { cs_atomic_set(a, v); }
CSN cs_weak *csn_weak_of(cs_obj *o) { return cs_weak_of(o); }

// ---------------------------------------------------------------- spawn, Task, Channel

CSN void csn_spawn(cs_closure *run, int loc) { cs_spawn_task(run, loc); }
CSN cs_task *csn_task_new(const cs_tdesc *td) { return cs_task_new(td); }
CSN void csn_task_put(cs_task *t, const void *value) { cs_task_put(t, value); }
CSN void csn_task_join(cs_task *t, void *out, int loc) { cs_task_join(t, out, loc); }
CSN void csn_task_free(cs_task *t) { cs_task_free(t); }
CSN cs_chan *csn_chan_new(int64_t cap, const cs_tdesc *td, int loc) { return cs_chan_new(cap, td, loc); }
CSN void csn_chan_send(cs_chan *c, const void *value, int loc) { cs_chan_send(c, value, loc); }
CSN bool csn_chan_receive(cs_chan *c, void *out, int wait, int loc) { return cs_chan_receive(c, out, wait != 0, loc); }
CSN void csn_chan_close(cs_chan *c, int loc) { cs_chan_close(c, loc); }
CSN void csn_chan_free(cs_chan *c) { cs_chan_free(c); }
CSN cs_obj *csn_weak_get(cs_weak *w) { return cs_weak_get(w); }

// ---------------------------------------------------------------- parallel code (on the pool of worker threads)

CSN void csn_parallel_for(int64_t n, cs_closure *task) { cs_parallel_for(n, task); }
CSN void csn_parallel_run(cs_list *tasks) { cs_parallel_run(tasks); }
CSN int64_t csn_par_chunks(int64_t n) { return cs_par_chunks(n); }
CSN int64_t csn_stripe(int64_t i, int64_t d, int64_t w, int loc) { return cs_stripe(i, d, w, loc); }
CSN void csn_list_extend(cs_list **pl, cs_list *b, const cs_tdesc *td) { cs_list_extend(pl, b, td); }

// ---------------------------------------------------------------- strings

CSN cs_str *csn_str_new(const void *p, int64_t n) { return cs_str_new(p, n); }
CSN cs_str *csn_str_concat(cs_str *a, cs_str *b) { return cs_str_concat(a, b); }
CSN cs_str *csn_str_append(cs_str *a, cs_str *b) { return cs_str_append(a, b); }
CSN bool csn_str_eq(cs_str *a, cs_str *b) { return cs_str_eq(a, b); }
CSN int csn_str_cmp(cs_str *a, cs_str *b) { return cs_str_cmp(a, b); }
CSN bool csn_str_contains(cs_str *a, cs_str *b) { return cs_str_contains(a, b); }
CSN uint32_t csn_str_decode(cs_str *s, int64_t i) { return cs_str_decode(s, i); }
CSN int64_t csn_str_charlen(cs_str *s, int64_t i) { return cs_str_charlen(s, i); }
CSN cs_str *csn_str_from_list(cs_list *l) { return cs_str_new(l->data, l->len); }
CSN cs_list *csn_str_bytes(cs_str *s, const cs_tdesc *td) {
    cs_list *l = cs_list_new(td, s->len);
    if (s->len) memcpy(l->data, s->d, (size_t)s->len);
    l->len = s->len;
    return l;
}
CSN cs_str *csn_str_from_char(uint32_t c) { return cs_str_from_char(c); }
CSN cs_str *csn_str_slice(cs_str *s, int64_t a, int64_t b, int loc, int checked) { return cs_str_slice(s, a, b, loc, checked != 0); }

// ---------------------------------------------------------------- lists

CSN cs_list *csn_list_new(const cs_tdesc *td, int64_t cap) { return cs_list_new(td, cap); }
CSN void csn_list_unique(cs_list **pl, const cs_tdesc *td) { cs_list_unique(pl, td); }
CSN void *csn_list_push_slot(cs_list **pl, const cs_tdesc *td) { return cs_list_push_slot(pl, td); }
CSN void csn_list_pop(cs_list **pl, const cs_tdesc *td, void *out, int loc) { cs_list_pop(pl, td, out, loc); }
CSN void *csn_list_insert_slot(cs_list **pl, const cs_tdesc *td, int64_t i, int loc) { return cs_list_insert_slot(pl, td, i, loc); }
CSN void csn_list_remove_at(cs_list **pl, const cs_tdesc *td, int64_t i, void *out, int loc) { cs_list_remove_at(pl, td, i, out, loc); }
CSN void csn_list_clear(cs_list **pl, const cs_tdesc *td) { cs_list_clear(pl, td); }
CSN cs_list *csn_list_concat(cs_list *a, cs_list *b, const cs_tdesc *td) { return cs_list_concat(a, b, td); }
CSN cs_list *csn_list_repeat(cs_list *a, int64_t k, const cs_tdesc *td, int loc) { return cs_list_repeat(a, k, td, loc); }
CSN bool csn_list_contains(cs_list *a, const void *v, const cs_tdesc *td) { return cs_list_contains(a, v, td); }
CSN cs_list *csn_list_slice(cs_list *a, int64_t lo, int64_t hi, const cs_tdesc *td, int loc, int checked) { return cs_list_slice(a, lo, hi, td, loc, checked != 0); }

// ---------------------------------------------------------------- maps and sets

CSN cs_map *csn_map_new(void) { return cs_map_new(); }
CSN void csn_map_unique(cs_map **pm, const cs_tdesc *kd, const cs_tdesc *vd) { cs_map_unique(pm, kd, vd); }
CSN void *csn_map_get(cs_map *m, const void *key, const cs_tdesc *kd, const cs_tdesc *vd, int loc) { return cs_map_get(m, key, kd, vd, loc); }
CSN void *csn_map_find(cs_map *m, const void *key, const cs_tdesc *kd, const cs_tdesc *vd) { return cs_map_find(m, key, kd, vd); }
CSN void *csn_map_put(cs_map **pm, const void *key, const cs_tdesc *kd, const cs_tdesc *vd, bool *existed) { return cs_map_put(pm, key, kd, vd, existed); }
CSN void *csn_map_add(cs_map **pm, const void *key, const cs_tdesc *kd, const cs_tdesc *vd) { return cs_map_add(pm, key, kd, vd); }
CSN void csn_map_remove(cs_map **pm, const void *key, const cs_tdesc *kd, const cs_tdesc *vd) { cs_map_remove(pm, key, kd, vd); }
CSN void csn_map_clear(cs_map **pm, const cs_tdesc *kd, const cs_tdesc *vd) { cs_map_clear(pm, kd, vd); }
CSN bool csn_map_has(cs_map *m, const void *key, const cs_tdesc *kd, const cs_tdesc *vd) { return cs_map_has(m, key, kd, vd); }
CSN bool csn_map_live(cs_map *m, int64_t i, const cs_tdesc *kd, const cs_tdesc *vd) { return cs_map_live(m, i, kd, vd); }
CSN void *csn_map_key_at(cs_map *m, int64_t i, const cs_tdesc *kd, const cs_tdesc *vd) { return cs_map_key_at(m, i, kd, vd); }
CSN void *csn_map_val_at(cs_map *m, int64_t i, const cs_tdesc *kd, const cs_tdesc *vd) { return cs_map_val_at(m, i, kd, vd); }

// ---------------------------------------------------------------- streams, objects

CSN cs_gen *csn_gen_new(int64_t size, bool (*resume)(cs_gen *, void *), void (*drop)(cs_gen *)) { return cs_gen_new((size_t)size, resume, drop); }
CSN bool csn_gen_next(cs_gen *g, void *out, int loc) { return cs_gen_next(g, out, loc); }
CSN bool csn_obj_is(cs_obj *o, const cs_class *c) { return cs_obj_is(o, c); }
CSN const void *const *csn_find_itab(const cs_class *c, int id) { return cs_find_itab(c, id); }

// ---------------------------------------------------------------- text building

CSN void csn_buf_put(cs_buf *b, const char *s, int64_t n) { cs_buf_put(b, s, n); }
CSN void csn_show_hex(cs_buf *b, uint64_t v) { cs_show_hex(b, v); }
CSN void csn_show_int(cs_buf *b, int64_t v) { cs_show_int(b, v); }
CSN void csn_show_text(cs_buf *b, cs_str *s) { cs_buf_put(b, (const char *)s->d, s->len); }
CSN void csn_show_fixed(cs_buf *b, double d, int prec) { cs_show_fixed(b, d, prec); }
CSN void csn_pad(cs_buf *b, int64_t start, int64_t width, int left) { cs_pad(b, start, width, left != 0); }
CSN cs_str *csn_buf_take(cs_buf *b) { return cs_buf_take(b); }

// ---------------------------------------------------------------- the outside world

CSN void csn_print(cs_str *s, int newline) { cs_print(s, newline != 0); }
CSN cs_str *csn_read_line(void) { return cs_read_line(); }
CSN void csn_eprint(cs_str *s) { cs_eprint(s); }
CSN cs_str *csn_read_all(void) { return cs_read_all(); }
CSN bool csn_parse_int(cs_str *s, int64_t *out) { return cs_parse_int(s, out); }
CSN bool csn_parse_float(cs_str *s, double *out) { return cs_parse_float(s, out); }
CSN void csn_exit(int64_t code) { cs_exit(code); }
CSN cs_list *csn_args(const cs_tdesc *td) { return cs_args(td); }
CSN double csn_clock(void) { return cs_clock(); }
CSN double csn_random(void) { return cs_random(); }
CSN double csn_now(void) { return cs_now(); }
CSN void csn_sleep(double s) { cs_sleep(s); }
CSN void csn_seed(int64_t n) { cs_seed(n); }
CSN cs_list *csn_list_dir(cs_str *path, const cs_tdesc *td) { return cs_list_dir(path, td); }
CSN bool csn_append_file(cs_str *path, cs_str *text) { return cs_append_file(path, text); }
CSN bool csn_file_exists(cs_str *path) { return cs_file_exists(path); }
CSN bool csn_remove_file(cs_str *path) { return cs_remove_file(path); }
CSN cs_str *csn_env(cs_str *name) { return cs_env(name); }
CSN cs_str *csn_read_file(cs_str *path) { return cs_read_file(path); }
CSN bool csn_write_file(cs_str *path, cs_str *text) { return cs_write_file(path, text); }
CSN int64_t csn_fd_open(cs_str *path, cs_str *mode) { return cs_fd_open(path, mode); }
CSN cs_list *csn_fd_read(int64_t fd, int64_t n, const cs_tdesc *td) { return cs_fd_read(fd, n, td); }
CSN bool csn_fd_write(int64_t fd, cs_list *data) { return cs_fd_write(fd, data); }
CSN bool csn_fd_write_text(int64_t fd, cs_str *text) { return cs_fd_write_text(fd, text); }
CSN int64_t csn_fd_seek(int64_t fd, int64_t pos) { return cs_fd_seek(fd, pos); }
CSN int64_t csn_fd_tell(int64_t fd) { return cs_fd_tell(fd); }
CSN bool csn_fd_sync(int64_t fd) { return cs_fd_sync(fd); }
CSN bool csn_fd_close(int64_t fd) { return cs_fd_close(fd); }
CSN cs_str *csn_os_error(void) { return cs_os_error(); }
CSN bool csn_make_dir(cs_str *path) { return cs_make_dir(path); }
CSN cs_list *csn_proc_run(cs_str *prog, cs_list *args, cs_str *input, const cs_tdesc *td) { return cs_proc_run(prog, args, input, td); }
CSN cs_list *csn_proc_start(cs_str *prog, cs_list *args, const cs_tdesc *td) { return cs_proc_start(prog, args, td); }
CSN int64_t csn_proc_wait(int64_t pid) { return cs_proc_wait(pid); }

// the C math functions the standard library reaches (cmath_tab in check_call.c)
#define M1(f) CSN double csn_m_##f(double a) { return f(a); }
#define M2(f) CSN double csn_m_##f(double a, double b) { return f(a, b); }
M1(sqrt) M1(sin) M1(cos) M1(tan) M1(asin) M1(acos) M1(atan) M1(exp) M1(log) M1(log2) M1(log10)
M1(floor) M1(ceil) M1(round) M1(trunc) M1(fabs) M2(pow) M2(atan2) M2(fmod)
