// The prover. It walks each function keeping a set of facts known to be true
// (linear inequalities over whole-number values and lengths), and uses them to
// show that obligations always hold. A proved obligation is not tested at run
// time. See SPEC.md section 11.
//
// Soundness rule: a fact is only ever recorded when it is certainly true on
// every execution reaching that point; when in doubt the prover forgets.
#include "core.h"

bool opt_strict, opt_checked, opt_no_prove, opt_whole_library;

typedef __int128 i128;

// ---------------------------------------------------------------- linear expressions

#define MAXT 8
typedef struct { int n; int sym[MAXT]; int64_t coef[MAXT]; i128 c; } Lin;   // sum(coef*sym) + c
#define CMAX ((int64_t)1 << 60)
#define KMAX ((i128)1 << 100)

static Lin lin_const(i128 c) { Lin l; memset(&l, 0, sizeof l); l.c = c; return l; }
static Lin lin_sym(int s) { Lin l = lin_const(0); l.n = 1; l.sym[0] = s; l.coef[0] = 1; return l; }

// out = a + k*b. False if the result does not fit (too many terms or too large).
static bool lin_addmul(Lin *out, const Lin *a, const Lin *b, i128 k) {
    Lin r = lin_const(0);
    int i = 0, j = 0;
    while (i < a->n || j < b->n) {
        int s;
        i128 c;
        if (j >= b->n || (i < a->n && a->sym[i] < b->sym[j])) { s = a->sym[i]; c = a->coef[i]; i++; }
        else if (i >= a->n || b->sym[j] < a->sym[i]) { s = b->sym[j]; c = k * b->coef[j]; j++; }
        else { s = a->sym[i]; c = a->coef[i] + k * b->coef[j]; i++; j++; }
        if (c == 0) continue;
        if (c > CMAX || c < -CMAX || r.n >= MAXT) return false;
        r.sym[r.n] = s;
        r.coef[r.n] = (int64_t)c;
        r.n++;
    }
    r.c = a->c + k * b->c;
    if (r.c > KMAX || r.c < -KMAX) return false;
    *out = r;
    return true;
}
static bool lin_scale(Lin *out, const Lin *a, i128 k) {
    Lin z = lin_const(0);
    return lin_addmul(out, &z, a, k);
}
static bool lin_same(const Lin *a, const Lin *b) {
    if (a->n != b->n || a->c != b->c) return false;
    for (int i = 0; i < a->n; i++) if (a->sym[i] != b->sym[i] || a->coef[i] != b->coef[i]) return false;
    return true;
}
static bool lin_has_sym(const Lin *a, int s) {
    for (int i = 0; i < a->n; i++) if (a->sym[i] == s) return true;
    return false;
}

// ---------------------------------------------------------------- deciding: do these inequalities contradict?

typedef struct { Lin *v; int n, cap; } LinVec;
static void lv_push(LinVec *v, Lin l) {
    if (v->n == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 32;
        v->v = realloc(v->v, sizeof(Lin) * (size_t)v->cap);
        if (!v->v) fatal("out of memory");
    }
    v->v[v->n++] = l;
}

static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { i128 t = a % b; a = b; b = t; }
    return a;
}
static i128 floordiv(i128 a, i128 b) {      // b > 0
    i128 q = a / b;
    if (a % b != 0 && a < 0) q--;
    return q;
}

// Each row means row >= 0 over whole numbers. Fourier-Motzkin elimination with
// rounding; returns true only when the rows certainly cannot all hold.
static bool fm_unsat(LinVec *w) {
    for (int round = 0; round < 80; round++) {
        int m = 0;
        for (int i = 0; i < w->n; i++) {
            Lin l = w->v[i];
            if (l.n == 0) { if (l.c < 0) return true; continue; }
            i128 g = 0;
            for (int k = 0; k < l.n; k++) g = gcd128(g, l.coef[k]);
            if (g > 1) { for (int k = 0; k < l.n; k++) l.coef[k] = (int64_t)(l.coef[k] / g); l.c = floordiv(l.c, g); }
            bool dup = false;
            for (int j = 0; j < m; j++) {
                Lin *o = &w->v[j];
                if (o->n != l.n) continue;
                bool same = true;
                for (int k = 0; k < l.n; k++) if (o->sym[k] != l.sym[k] || o->coef[k] != l.coef[k]) { same = false; break; }
                if (same) { if (l.c < o->c) o->c = l.c; dup = true; break; }
            }
            if (!dup) w->v[m++] = l;
        }
        w->n = m;
        if (m == 0) return false;
        // choose the symbol that creates the fewest new rows
        int best = -1;
        long bestcost = 0;
        {
            int syms[512], pos[512], neg[512], ns = 0;
            for (int i = 0; i < m; i++) {
                for (int k = 0; k < w->v[i].n; k++) {
                    int s = w->v[i].sym[k], at = -1;
                    for (int q = 0; q < ns; q++) if (syms[q] == s) { at = q; break; }
                    if (at < 0) {
                        if (ns == 512) continue;
                        at = ns++;
                        syms[at] = s;
                        pos[at] = neg[at] = 0;
                    }
                    if (w->v[i].coef[k] > 0) pos[at]++; else neg[at]++;
                }
            }
            for (int q = 0; q < ns; q++) {
                long cost = (long)pos[q] * neg[q] - pos[q] - neg[q];
                if (best < 0 || cost < bestcost) { best = syms[q]; bestcost = cost; }
            }
        }
        if (best < 0) return false;
        LinVec nw = {0};
        for (int i = 0; i < m; i++) if (!lin_has_sym(&w->v[i], best)) lv_push(&nw, w->v[i]);
        for (int i = 0; i < m; i++) {
            Lin *p = &w->v[i];
            int64_t cp = 0;
            for (int q = 0; q < p->n; q++) if (p->sym[q] == best) cp = p->coef[q];
            if (cp <= 0) continue;
            for (int j = 0; j < m; j++) {
                Lin *ng = &w->v[j];
                int64_t cn = 0;
                for (int q = 0; q < ng->n; q++) if (ng->sym[q] == best) cn = ng->coef[q];
                if (cn >= 0) continue;
                Lin a, r;
                if (!lin_scale(&a, p, -(i128)cn)) continue;
                if (!lin_addmul(&r, &a, ng, cp)) continue;
                lv_push(&nw, r);
                if (nw.n > 900) { free(nw.v); return false; }
            }
        }
        free(w->v);
        *w = nw;
    }
    return false;
}

// ---------------------------------------------------------------- what is known at a point in the program

typedef struct FactNode { Lin l; struct FactNode *next; int depth; } FactNode;
typedef struct { CVar *root; int nf; int f[3]; } Key;
typedef struct { Key key; Lin val; bool is_len; bool heap; } Bind;
#define ASCII_F (-4)       // a key's last part: "the text here is ASCII" (see is_ascii)
// What is known only once an optional is known to hold a value (or to hold none):
// "if sym >= 1 then l >= 0" (`when_has`), or "if sym <= 0 then l >= 0".
typedef struct CondNode { int sym; bool when_has; Lin l; struct CondNode *next; } CondNode;
typedef struct { bool has; Lin lin; } Val;
// A `forall (i in lo..hi) c` known to hold, about lists that cannot change: what it says of
// one element is worked out where that element is read (see quant_learn).
#define QVARS 8
typedef struct QuantNode { CExpr *q; Val lo, hi; CVar *vars[QVARS]; int nvars; struct QuantNode *next; } QuantNode;
// A key the map at the place `map` is known to hold (reading a missing key stops, SPEC 4.5):
// MEM_LIT  the constant `lit` written in the program (`"ada"`, `(0, 0)`);
// MEM_VAR  the value the local variable `var` holds now;
// MEM_ELEMS every element of the list the local variable `var` holds now;
// MEM_SUB  every key of the map the local variable `var` holds now (one map is a copy of the other).
// An entry goes when the map may lose a key (anything but adding one: `m[k] = v` keeps it),
// and when `var` may change in any way.
enum { MEM_LIT, MEM_VAR, MEM_ELEMS, MEM_SUB };
typedef struct { Key map; bool heap; int kind; CExpr *lit; CVar *var; } Mem;
typedef struct {
    FactNode *facts;       // each: l >= 0
    FactNode *diseq;       // each: l != 0
    CondNode *conds;       // newest first; states share the older part of the list
    QuantNode *quants;     // the same
    Bind *env;
    int nenv, capenv;
    Mem *mem;
    int nmem, capmem;
    bool dead;             // this point cannot be reached
} State;

static int nsyms = 1;
static int fresh_sym(void) { return nsyms++; }

static const i128 LEN_MAX = (i128)1 << 48;

static State st_copy(const State *s) {
    State r = *s;
    r.capenv = s->nenv + 8;
    r.env = xalloc(sizeof(Bind) * (size_t)r.capenv);
    if (s->nenv) memcpy(r.env, s->env, sizeof(Bind) * (size_t)s->nenv);
    r.capmem = s->nmem + 4;
    r.mem = xalloc(sizeof(Mem) * (size_t)r.capmem);
    if (s->nmem) memcpy(r.mem, s->mem, sizeof(Mem) * (size_t)s->nmem);
    return r;
}
static void add_fact(State *st, Lin l) {
    if (l.n == 0) { if (l.c < 0) st->dead = true; return; }
    FactNode *n = xalloc(sizeof *n);
    n->l = l;
    n->next = st->facts;
    n->depth = st->facts ? st->facts->depth + 1 : 1;
    st->facts = n;
}
static void add_diseq(State *st, Lin l) {
    if (l.n == 0) { if (l.c == 0) st->dead = true; return; }
    FactNode *n = xalloc(sizeof *n);
    n->l = l;
    n->next = st->diseq;
    n->depth = st->diseq ? st->diseq->depth + 1 : 1;
    st->diseq = n;
}
// a - b >= k
static void add_ge(State *st, const Lin *a, const Lin *b, i128 k) {
    Lin d;
    if (!lin_addmul(&d, a, b, -1)) return;
    d.c -= k;
    add_fact(st, d);
}

static bool key_same(const Key *a, const Key *b) {
    if (a->root != b->root || a->nf != b->nf) return false;
    for (int i = 0; i < a->nf; i++) if (a->f[i] != b->f[i]) return false;
    return true;
}
static bool key_under(const Key *k, const Key *prefix) {
    if (k->root != prefix->root || k->nf < prefix->nf) return false;
    for (int i = 0; i < prefix->nf; i++) if (k->f[i] != prefix->f[i]) return false;
    return true;
}
static Bind *bind_find(State *st, const Key *k) {
    for (int i = 0; i < st->nenv; i++) if (key_same(&st->env[i].key, k)) return &st->env[i];
    return NULL;
}
static void bind_set(State *st, const Key *k, Lin val, bool is_len, bool heap) {
    Bind *b = bind_find(st, k);
    if (!b) {
        if (st->nenv == st->capenv) {
            int nc = st->capenv ? st->capenv * 2 : 16;
            Bind *ne = xalloc(sizeof(Bind) * (size_t)nc);
            if (st->nenv) memcpy(ne, st->env, sizeof(Bind) * (size_t)st->nenv);
            st->env = ne;
            st->capenv = nc;
        }
        b = &st->env[st->nenv++];
        b->key = *k;
    }
    b->val = val;
    b->is_len = is_len;
    b->heap = heap;
}
// Drops the keys known of maps for which `drop` says so.
#define MEM_FILTER(st, drop) do { int m_ = 0; for (int i_ = 0; i_ < (st)->nmem; i_++) { Mem *x = &(st)->mem[i_]; if (!(drop)) (st)->mem[m_++] = *x; } (st)->nmem = m_; } while (0)
static void forget_under(State *st, const Key *prefix) {
    int m = 0;
    for (int i = 0; i < st->nenv; i++) if (!key_under(&st->env[i].key, prefix)) st->env[m++] = st->env[i];
    st->nenv = m;
    MEM_FILTER(st, key_under(&x->map, prefix) || x->var == prefix->root);
}
static void forget_root(State *st, CVar *root) {
    int m = 0;
    for (int i = 0; i < st->nenv; i++) if (st->env[i].key.root != root) st->env[m++] = st->env[i];
    st->nenv = m;
    MEM_FILTER(st, x->map.root == root || x->var == root);
}
static bool mem_same(const Mem *a, const Mem *b);
static void mem_add(State *st, const Key *map, bool heap, int kind, CExpr *lit, CVar *var, int depth);
// The variable may have changed in any way, also only in an element: what is known through it goes.
static void mem_var_changed(State *st, CVar *v) {
    if (v) MEM_FILTER(st, x->var == v);
}
// Anything reachable through an object may have been changed by code we did not follow.
static void clobber_heap(State *st) {
    int m = 0;
    for (int i = 0; i < st->nenv; i++) if (!st->env[i].heap) st->env[m++] = st->env[i];
    st->nenv = m;
    MEM_FILTER(st, x->heap);
}

// Does this path go through field `idx` of an object that could be of class `cls`?
static bool key_mentions_field(const Key *k, Type *cls, int idx) {
    Type *t = k->root->type;
    for (int i = 0; i < k->nf; i++) {
        int f = k->f[i];
        if (!t) return true;
        if (f == -3 || f == ASCII_F) continue;      // "holds a value", "is ASCII": not a field
        if (f == -2) { if (t->kind == TY_OPT) t = t->elem; continue; }
        while (t->kind == TY_OPT) t = t->elem;
        if (f >= 1000) {
            if (t->kind != TY_TUPLE || f - 1000 >= t->nargs) return true;
            t = t->args[f - 1000];
            continue;
        }
        if (t->kind != TY_CLASS && t->kind != TY_STRUCT) return true;
        if (t->kind == TY_CLASS && f == idx && (class_is_subclass(t, cls) || class_is_subclass(cls, t))) return true;
        TypeInfo *ti = type_info(t);
        if (f < 0 || f >= ti->nfields) return true;
        t = ti->fields[f].type;
    }
    return false;
}

// Field `idx` of objects that could be of class `cls` may have been written: what is known through it goes.
static void forget_field(State *st, Type *cls, int idx) {
    int m = 0;
    for (int i = 0; i < st->nenv; i++)
        if (!(st->env[i].heap && key_mentions_field(&st->env[i].key, cls, idx))) st->env[m++] = st->env[i];
    st->nenv = m;
    MEM_FILTER(st, x->heap && key_mentions_field(&x->map, cls, idx));
}

// A place reached through an object was changed. Other names for the same object now
// read differently, but only in that field: fields of other names, and other classes,
// are as they were.
static void clobber_written(State *st, CExpr *place) {
    for (CExpr *q = place; q; ) {
        switch (q->kind) {
        case CE_FIELD:
            if (q->a->type->kind == TY_CLASS) {
                forget_field(st, q->a->type, q->index);
                return;
            }
            q = q->a;
            break;
        case CE_INDEX: case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET: case CE_UPCAST: case CE_DOWNCAST:
            q = q->a;
            break;
        default:
            q = NULL;
            break;
        }
    }
    clobber_heap(st);
}

// The one function a call runs: a direct call, or a method that nothing overrides.
static bool call_is_direct(CExpr *e) {
    return e->fn && (e->kind == CE_CALL || (e->kind == CE_CALL_VIRT && !e->fn->has_overrides));
}
// Can running this function change a field of any object? (Worked out for the whole program beforehand.)
static bool call_changes_objects(CExpr *e) {
    Func *f = e->fn;
    if (!effects_known || !f || (e->kind != CE_CALL && e->kind != CE_CALL_VIRT)) return true;
    if (f->effects & EFF_HEAP) return true;
    if (e->kind == CE_CALL || !f->has_overrides) return false;
    // a call through the class's method table lands in this method or in one that overrides it
    for (int i = 0; i < all_funcs.len; i++) {
        Func *g = all_funcs.data[i];
        if (!(g->effects & EFF_HEAP)) continue;
        for (Func *o = g->overridden; o; o = o->overridden) if (o == f) return true;
    }
    return false;
}

static bool int_like(Type *t) { return type_is_int(t) || t->kind == TY_CHAR; }
static bool seq_like(Type *t) { return t->kind == TY_LIST || t->kind == TY_STRING; }

static bool type_range(Type *t, i128 *lo, i128 *hi) {
    switch (t->kind) {
    case TY_I8: *lo = -128; *hi = 127; return true;
    case TY_I16: *lo = -32768; *hi = 32767; return true;
    case TY_I32: *lo = INT32_MIN; *hi = INT32_MAX; return true;
    case TY_U8: *lo = 0; *hi = 255; return true;
    case TY_U16: *lo = 0; *hi = 65535; return true;
    case TY_U32: *lo = 0; *hi = UINT32_MAX; return true;
    case TY_U64: *lo = 0; *hi = ((i128)1 << 64) - 1; return true;
    case TY_CHAR: *lo = 0; *hi = 0x10FFFF; return true;
    case TY_INT: *lo = INT64_MIN; *hi = INT64_MAX; return true;
    default: return false;
    }
}

static void assume_type(State *st, Type *t, const void *key, bool heap, Val v);
static void binding_facts(State *st, const Key *k, bool heap);
static const Val NOVAL = { false, { 0 } };

// A new unknown value of type t, with what its type alone guarantees.
static Val fresh_val(State *st, Type *t) {
    Val v = { false, lin_const(0) };
    if (int_like(t)) {
        v.has = true;
        v.lin = lin_sym(fresh_sym());
        i128 lo, hi;
        if (type_range(t, &lo, &hi)) {
            Lin a = v.lin; a.c -= lo; add_fact(st, a);
            Lin b; lin_scale(&b, &v.lin, -1); b.c += hi; add_fact(st, b);
        }
    } else if (seq_like(t)) {
        v.has = true;
        v.lin = lin_sym(fresh_sym());
        add_fact(st, v.lin);
        Lin b; lin_scale(&b, &v.lin, -1); b.c += LEN_MAX; add_fact(st, b);
    }
    if (t->cdecl && v.has) assume_type(st, t, NULL, false, v);
    return v;
}

// ---------------------------------------------------------------- asking: does the state guarantee g >= 0 ?

static long nqueries;

static bool entails_raw(State *st, const Lin *goal, bool use_diseq) {
    if (st->dead) return true;
    if (goal->n == 0) return goal->c >= 0;
    nqueries++;
    Lin neg;
    if (!lin_scale(&neg, goal, -1)) return false;
    neg.c -= 1;
    // gather the facts connected to the goal through shared symbols
    int rel[256], nrel = 0;
    for (int i = 0; i < neg.n && nrel < 256; i++) rel[nrel++] = neg.sym[i];
    LinVec w = {0};
    lv_push(&w, neg);
    int nf = 0;
    for (FactNode *f = st->facts; f; f = f->next) nf++;
    bool *used = calloc((size_t)nf + 1, 1);
    for (int pass = 0; pass < 5; pass++) {
        bool grew = false;
        int idx = 0;
        for (FactNode *f = st->facts; f; f = f->next, idx++) {
            if (used[idx] || w.n > 220) continue;
            bool hit = false;
            for (int k = 0; k < f->l.n && !hit; k++)
                for (int r = 0; r < nrel; r++) if (rel[r] == f->l.sym[k]) { hit = true; break; }
            if (!hit) continue;
            used[idx] = true;
            lv_push(&w, f->l);
            grew = true;
            for (int k = 0; k < f->l.n; k++) {
                bool known = false;
                for (int r = 0; r < nrel; r++) if (rel[r] == f->l.sym[k]) { known = true; break; }
                if (!known && nrel < 256) rel[nrel++] = f->l.sym[k];
            }
        }
        if (!grew) break;
    }
    free(used);
    if (use_diseq) {
        int tried = 0;
        for (FactNode *d = st->diseq; d && tried < 6; d = d->next) {
            bool hit = false;
            for (int k = 0; k < d->l.n && !hit; k++)
                for (int r = 0; r < nrel; r++) if (rel[r] == d->l.sym[k]) { hit = true; break; }
            if (!hit) continue;
            tried++;
            // t != 0 together with t >= 0 gives t >= 1 (and likewise below zero)
            Lin m;
            lin_scale(&m, &d->l, -1);
            if (entails_raw(st, &d->l, false)) { Lin t = d->l; t.c -= 1; lv_push(&w, t); }
            else if (entails_raw(st, &m, false)) { m.c -= 1; lv_push(&w, m); }
        }
    }
    bool r = fm_unsat(&w);
    free(w.v);
    return r;
}
// ---------------------------------------------------------------- asking Z3 what the method above cannot settle

// Fourier-Motzkin works over fractions, rounding where it can, and treats a product as a
// name of its own: it misses facts that hold only for whole numbers (`2*i + 1 != 2*j`) and
// facts about products. When an obligation is not proved that way, the same question is
// put to Z3, if it is installed (z3.c): the facts known here about the values in the
// question, the product each product's name stands for, and the negation of the goal, over
// whole numbers. Only `unsat` proves the obligation. Z3 sees nothing the prover does not
// already hold to be true, so a proof from it rests on the same facts as one found here.
//
// Only the questions an obligation asks are put to it, and only where the obligation is
// recorded (z3_arm > 0, see Z3_TRY): never the questions asked to join branches, to find
// what holds through a loop, or about products, which are many and mostly have the answer no.

// What a product's name stands for (see `product`), kept for the whole compile; in the
// order the names were made, so sorted by name.
typedef struct { int sym; Lin a, b; } ProdDef;
static VEC(ProdDef) prod_defs;

static const ProdDef *prod_def(int sym) {
    int lo = 0, hi = prod_defs.len - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (prod_defs.data[mid].sym == sym) return &prod_defs.data[mid];
        if (prod_defs.data[mid].sym < sym) lo = mid + 1; else hi = mid - 1;
    }
    return NULL;
}

static int z3_arm;          // > 0: a question the method above fails is put to Z3
static long z3_hits;        // questions Z3 has settled
static bool z3_by;          // the obligation about to be recorded was proved with Z3's help

// The values a question is about, each with the name Z3 knows it by (its place in `order`).
typedef struct { int *keys, *vals, cap; int *order, n, ocap; } SymMap;
static int sm_find(SymMap *m, int sym) {
    if (!m->cap) return -1;
    for (int i = (int)(((unsigned)sym * 2654435761u) & (unsigned)(m->cap - 1)); ; i = (i + 1) & (m->cap - 1)) {
        if (m->keys[i] == 0) return -1;
        if (m->keys[i] == sym + 1) return m->vals[i];
    }
}
static void sm_add(SymMap *m, int sym) {
    if (sm_find(m, sym) >= 0) return;
    if (2 * (m->n + 1) > m->cap) {
        int old = m->cap, *ok = m->keys, *ov = m->vals;
        m->cap = m->cap ? m->cap * 2 : 64;
        m->keys = calloc((size_t)m->cap, sizeof(int));
        m->vals = calloc((size_t)m->cap, sizeof(int));
        if (!m->keys || !m->vals) fatal("out of memory");
        for (int i = 0; i < old; i++) {
            if (!ok[i]) continue;
            int j = (int)(((unsigned)(ok[i] - 1) * 2654435761u) & (unsigned)(m->cap - 1));
            while (m->keys[j]) j = (j + 1) & (m->cap - 1);
            m->keys[j] = ok[i];
            m->vals[j] = ov[i];
        }
        free(ok);
        free(ov);
    }
    int j = (int)(((unsigned)sym * 2654435761u) & (unsigned)(m->cap - 1));
    while (m->keys[j]) j = (j + 1) & (m->cap - 1);
    m->keys[j] = sym + 1;
    m->vals[j] = m->n;
    if (m->n == m->ocap) {
        m->ocap = m->ocap ? 2 * m->ocap : 64;
        m->order = realloc(m->order, sizeof(int) * (size_t)m->ocap);
        if (!m->order) fatal("out of memory");
    }
    m->order[m->n++] = sym;
}
static bool sm_touches(SymMap *m, const Lin *l) {
    for (int i = 0; i < l->n; i++) if (sm_find(m, l->sym[i]) >= 0) return true;
    return false;
}
static void sm_add_lin(SymMap *m, const Lin *l) {
    for (int i = 0; i < l->n; i++) sm_add(m, l->sym[i]);
}

static void smt_num(SB *b, i128 v) {
    char buf[48];
    int n = 0;
    bool neg = v < 0;
    unsigned __int128 u = neg ? -(unsigned __int128)v : (unsigned __int128)v;
    do { buf[n++] = (char)('0' + (int)(u % 10)); u /= 10; } while (u);
    if (neg) sb_puts(b, "(- ");
    while (n) sb_putc(b, buf[--n]);
    if (neg) sb_putc(b, ')');
}
static void smt_lin(SB *b, SymMap *m, const Lin *l) {
    if (l->n == 1 && l->coef[0] == 1 && l->c == 0) { sb_printf(b, "v%d", sm_find(m, l->sym[0])); return; }
    if (l->n == 0) { smt_num(b, l->c); return; }
    sb_puts(b, "(+");
    for (int i = 0; i < l->n; i++) {
        if (l->coef[i] == 1) sb_printf(b, " v%d", sm_find(m, l->sym[i]));
        else { sb_puts(b, " (* "); smt_num(b, l->coef[i]); sb_printf(b, " v%d)", sm_find(m, l->sym[i])); }
    }
    sb_putc(b, ' ');
    smt_num(b, l->c);
    sb_putc(b, ')');
}

#define Z3_MAX_FACTS 400        // a question is cut off here (fewer facts can only make Z3 say no)

// Do the facts known here give `goal >= 0` (`goal != 0` with `ne`) over whole numbers? Asks Z3.
static bool z3_ask(State *st, const Lin *goal, bool ne) {
    if (st->dead || goal->n == 0 || !z3_ready()) return false;
    // the facts connected to the goal through the values they share, directly or through
    // other facts, or through the factors of a product
    SymMap m = {0};
    sm_add_lin(&m, goal);
    int nf = 0, nd = 0, nc = 0, taken = 0, expanded = 0;
    for (FactNode *f = st->facts; f; f = f->next) nf++;
    for (FactNode *f = st->diseq; f; f = f->next) nd++;
    for (CondNode *c = st->conds; c; c = c->next) nc++;
    char *use = calloc((size_t)(nf + nd + nc) + 1, 1);
    if (!use) fatal("out of memory");
    for (bool grew = true; grew && taken < Z3_MAX_FACTS; ) {
        grew = false;
        int i = 0;
        for (FactNode *f = st->facts; f && taken < Z3_MAX_FACTS; f = f->next, i++)
            if (!use[i] && sm_touches(&m, &f->l)) { use[i] = 1; sm_add_lin(&m, &f->l); taken++; grew = true; }
        i = nf;
        for (FactNode *f = st->diseq; f && taken < Z3_MAX_FACTS; f = f->next, i++)
            if (!use[i] && sm_touches(&m, &f->l)) { use[i] = 1; sm_add_lin(&m, &f->l); taken++; grew = true; }
        i = nf + nd;
        for (CondNode *c = st->conds; c && taken < Z3_MAX_FACTS; c = c->next, i++)
            if (!use[i] && (sm_find(&m, c->sym) >= 0 || sm_touches(&m, &c->l))) { use[i] = 1; sm_add(&m, c->sym); sm_add_lin(&m, &c->l); taken++; grew = true; }
        // a product goes with its factors both ways: `i * w` with `h * w` when `i < h` is known
        for (int k = 0; k < prod_defs.len; k++) {
            const ProdDef *p = &prod_defs.data[k];
            if (sm_find(&m, p->sym) < 0 && (sm_touches(&m, &p->a) || sm_touches(&m, &p->b))) { sm_add(&m, p->sym); grew = true; }
        }
        for (; expanded < m.n; expanded++) {
            const ProdDef *p = prod_def(m.order[expanded]);
            if (p) { sm_add_lin(&m, &p->a); sm_add_lin(&m, &p->b); grew = true; }
        }
    }
    SB q = {0};
    for (int k = 0; k < m.n; k++) sb_printf(&q, "(declare-const v%d Int)\n", k);
    int i = 0;
    for (FactNode *f = st->facts; f; f = f->next, i++)
        if (use[i]) { sb_puts(&q, "(assert (>= "); smt_lin(&q, &m, &f->l); sb_puts(&q, " 0))\n"); }
    i = nf;
    for (FactNode *f = st->diseq; f; f = f->next, i++)
        if (use[i]) { sb_puts(&q, "(assert (not (= "); smt_lin(&q, &m, &f->l); sb_puts(&q, " 0)))\n"); }
    i = nf + nd;
    for (CondNode *c = st->conds; c; c = c->next, i++)
        if (use[i]) { sb_printf(&q, "(assert (=> (%s v%d %s) (>= ", c->when_has ? ">=" : "<=", sm_find(&m, c->sym), c->when_has ? "1" : "0"); smt_lin(&q, &m, &c->l); sb_puts(&q, " 0)))\n"); }
    for (int k = 0; k < m.n; k++) {
        const ProdDef *p = prod_def(m.order[k]);
        if (!p) continue;
        sb_printf(&q, "(assert (= v%d (* ", k);
        smt_lin(&q, &m, &p->a);
        sb_putc(&q, ' ');
        smt_lin(&q, &m, &p->b);
        sb_puts(&q, ")))\n");
    }
    sb_puts(&q, ne ? "(assert (= " : "(assert (< ");
    smt_lin(&q, &m, goal);
    sb_puts(&q, " 0))\n");
    bool r = z3_unsat(sb_str(&q));
    free(q.data);
    free(use);
    free(m.keys);
    free(m.vals);
    free(m.order);
    if (r) z3_hits++;
    return r;
}

// `ok` worked out for an obligation that is recorded here: first by the method above alone,
// and only if that fails (and `on`), once more with the questions it cannot settle put to Z3.
// Afterwards z3_by says whether Z3 settled one. Z3_TRY does this for an expression,
// Z3_REPEAT for a block that sets `ok` (it runs the block a second time, so the block must
// start from nothing each time and must not leave by `break` or `return`).
typedef struct { bool on; int arm; long mark; } Z3Frame;
static Z3Frame z3_frames[16];
static int z3_depth;
static bool z3_first(bool on) {
    if (z3_depth == 16) fatal("internal error: Z3 questions nested too deeply");
    Z3Frame *f = &z3_frames[z3_depth++];
    f->on = on && !opt_no_z3;
    f->arm = z3_arm;
    z3_arm = 0;             // the first time, the method above alone
    z3_by = false;
    return true;
}
static bool z3_keep(void) {
    z3_arm = z3_frames[--z3_depth].arm;
    z3_by = false;
    return true;
}
static bool z3_again(void) {
    Z3Frame *f = &z3_frames[z3_depth - 1];
    if (!f->on || !z3_ready()) { z3_arm = f->arm; z3_depth--; z3_by = false; return false; }
    f->mark = z3_hits;
    z3_arm = 1;
    return true;
}
static bool z3_done(bool ok) {
    Z3Frame *f = &z3_frames[--z3_depth];
    z3_arm = f->arm;
    z3_by = ok && z3_hits > f->mark;
    return ok;
}
static bool z3_step(int pass, bool ok) {
    if (pass == 1) return ok ? !z3_keep() : z3_again();
    z3_done(ok);
    return false;
}
#define Z3_TRY(on, expr) (z3_first(on), (expr) ? z3_keep() : z3_again() ? z3_done(expr) : false)
#define Z3_REPEAT(on, ok) for (int z3_pass_ = (z3_first(on), 0); z3_pass_ == 0 || z3_step(z3_pass_, ok); z3_pass_++)
#define Z3_QUIET_BEGIN int z3_saved_arm_ = z3_arm; z3_arm = 0;
#define Z3_QUIET_END z3_arm = z3_saved_arm_;

// The last question the facts could not answer: `goal >= 0`, or `goal != 0`. It is kept
// from the question to the obligation it was asked for, so that a message about the
// obligation can say what was missing. Finishing any expression forgets it.
typedef struct { bool set, ne; Lin goal; State *st; } Missing;
static Missing missing;

static bool entails(State *st, const Lin *goal) {
    if (entails_raw(st, goal, true)) return true;
    if (z3_arm && z3_ask(st, goal, false)) return true;
    missing.set = true;
    missing.ne = false;
    missing.goal = *goal;
    missing.st = st;
    return false;
}

// a - b >= k ?
static bool ent_ge(State *st, const Lin *a, const Lin *b, i128 k) {
    Lin d;
    if (!lin_addmul(&d, a, b, -1)) return false;
    d.c -= k;
    return entails(st, &d);
}
static bool ent_ge_c(State *st, const Lin *a, i128 k) { Lin z = lin_const(0); return ent_ge(st, a, &z, k); }
static bool ent_le_c(State *st, const Lin *a, i128 k) { Lin z = lin_const(k); return ent_ge(st, &z, a, 0); }

static bool prove_ne0(State *st, const Lin *d) {
    if (st->dead) return true;
    if (d->n == 0) return d->c != 0;
    Lin m;
    if (!lin_scale(&m, d, -1)) return false;
    for (FactNode *q = st->diseq; q; q = q->next) if (lin_same(&q->l, d) || lin_same(&q->l, &m)) return true;
    Z3_QUIET_BEGIN          // (one question to Z3 below, not one for each sign)
    bool sign = ent_ge_c(st, d, 1) || ent_ge_c(st, &m, 1);
    Z3_QUIET_END
    if (sign) return true;
    if (z3_arm && z3_ask(st, d, true)) return true;
    missing.set = true;
    missing.ne = true;
    missing.goal = *d;
    missing.st = st;
    return false;
}

// ---------------------------------------------------------------- joining two ways of getting here

static FactNode *common_tail(FactNode *a, FactNode *b) {
    while (a && b && a != b) {
        if (a->depth > b->depth) a = a->next;
        else if (b->depth > a->depth) b = b->next;
        else { a = a->next; b = b->next; }
    }
    return (a == b) ? a : NULL;
}

#define JOIN_PAIRS 8        // values that differ are compared pairwise only among the first few (the cost grows with the square)
static bool lin_shares(const Lin *x, const Lin *y) {
    for (int i = 0; i < x->n; i++) for (int k = 0; k < y->n; k++) if (x->sym[i] == y->sym[k]) return true;
    return false;
}
// The numbers a value is known to lie between, read off the facts that are about it
// alone: those with the same names as the value, each as many times (`p + by <= 100`
// for the value `p + by + 1`). Used where two ways of getting here give different
// values: the wider of the two ranges holds for both.
static int lin_dir(const Lin *f, const Lin *v) {        // +1: the same names; -1: each negated; 0: neither
    if (f->n != v->n || f->n == 0) return 0;
    int dir = f->coef[0] == v->coef[0] ? 1 : f->coef[0] == -v->coef[0] ? -1 : 0;
    for (int i = 0; i < f->n && dir; i++)
        if (f->sym[i] != v->sym[i] || f->coef[i] != dir * v->coef[i]) dir = 0;
    return dir;
}
static void const_bounds(State *st, const Lin *v, bool *has_lo, i128 *lo, bool *has_hi, i128 *hi) {
    *has_lo = *has_hi = false;
    if (v->n == 0) { *has_lo = *has_hi = true; *lo = *hi = v->c; return; }
    int budget = 400;
    for (FactNode *f = st->facts; f && budget > 0; f = f->next, budget--) {
        int dir = lin_dir(&f->l, v);
        // the fact is `names + c >= 0` or `c - names >= 0`, and the value is `names + v->c`
        if (dir == 1) { i128 b = v->c - f->l.c; if (!*has_lo || b > *lo) { *has_lo = true; *lo = b; } }
        else if (dir == -1) { i128 b = v->c + f->l.c; if (!*has_hi || b < *hi) { *has_hi = true; *hi = b; } }
    }
}

static void join_node(State *out, State *a, State *b);
static void join(State *out, State *a, State *b) {
    Z3_QUIET_BEGIN
    join_node(out, a, b);
    Z3_QUIET_END
}
static void join_node(State *out, State *a, State *b) {
    if (a->dead) { *out = st_copy(b); return; }
    if (b->dead) { *out = st_copy(a); return; }
    State r;
    memset(&r, 0, sizeof r);
    // bindings: keep what agrees; give a new symbol to what differs
    typedef struct { int sym; Lin va, vb; } Diff;
    Diff diffs[24];
    int ndiff = 0;
    for (int i = 0; i < a->nenv; i++) {
        Bind *ba = &a->env[i];
        Bind *bb = bind_find(b, &ba->key);
        if (!bb || bb->is_len != ba->is_len) continue;
        if (lin_same(&ba->val, &bb->val)) { bind_set(&r, &ba->key, ba->val, ba->is_len, ba->heap || bb->heap); continue; }
        if (ndiff >= 24) continue;
        int s = fresh_sym();
        diffs[ndiff++] = (Diff){ s, ba->val, bb->val };
        bind_set(&r, &ba->key, lin_sym(s), ba->is_len, ba->heap || bb->heap);
    }
    int ndiff_keys = ndiff;
    // keys of maps: those known on both ways
    for (int i = 0; i < a->nmem; i++)
        for (int j = 0; j < b->nmem; j++)
            if (mem_same(&a->mem[i], &b->mem[j])) { mem_add(&r, &a->mem[i].map, a->mem[i].heap, a->mem[i].kind, a->mem[i].lit, a->mem[i].var, 3); break; }
    // facts: everything from before the split, plus whatever each side learned that the other also guarantees
    FactNode *ct = common_tail(a->facts, b->facts);
    r.facts = ct;
    int budget = 30;
    for (FactNode *f = a->facts; f && f != ct && budget > 0; f = f->next, budget--)
        if (entails(b, &f->l)) add_fact(&r, f->l);
    budget = 30;
    for (FactNode *f = b->facts; f && f != ct && budget > 0; f = f->next, budget--)
        if (entails(a, &f->l)) add_fact(&r, f->l);
    FactNode *dt = common_tail(a->diseq, b->diseq);
    r.diseq = dt;
    for (FactNode *f = a->diseq; f && f != dt; f = f->next)
        for (FactNode *g = b->diseq; g && g != dt; g = g->next)
            if (lin_same(&f->l, &g->l)) { add_diseq(&r, f->l); break; }
    // what can be said about each value that differs: compare it with the values that agree
    Lin others[14];
    int nothers = 0;
    others[nothers++] = lin_const(0);
    for (int i = 0; i < r.nenv && nothers < 14; i++) {
        bool is_diff = false;
        for (int k = 0; k < ndiff; k++) if (r.env[i].val.n == 1 && r.env[i].val.sym[0] == diffs[k].sym) is_diff = true;
        if (!is_diff) others[nothers++] = r.env[i].val;
    }
    for (int k = 0; k < ndiff; k++) {
        Lin s = lin_sym(diffs[k].sym);
        for (int side = 0; side < 2 + nothers; side++) {
            Lin u = side == 0 ? diffs[k].va : side == 1 ? diffs[k].vb : others[side - 2];
            // s >= u ?
            if (ent_ge(a, &diffs[k].va, &u, 0) && ent_ge(b, &diffs[k].vb, &u, 0)) add_ge(&r, &s, &u, 0);
            // s <= u ?
            if (ent_ge(a, &u, &diffs[k].va, 0) && ent_ge(b, &u, &diffs[k].vb, 0)) add_ge(&r, &u, &s, 0);
            if (side >= 2) {
                if (ent_ge(a, &diffs[k].va, &u, 1) && ent_ge(b, &diffs[k].vb, &u, 1)) add_ge(&r, &s, &u, 1);
                if (ent_ge(a, &u, &diffs[k].va, 1) && ent_ge(b, &u, &diffs[k].vb, 1)) add_ge(&r, &u, &s, 1);
            }
        }
    }
    // ... and with plain numbers: after `x > 100 ? 100 : x < 0 ? 0 : x` neither side's value is
    // the other's bound, but each side has a range, and the value lies in the wider of the two.
    for (int k = 0; k < ndiff; k++) {
        Lin s = lin_sym(diffs[k].sym);
        bool la, ha, lb, hb;
        i128 loa, hia, lob, hib;
        const_bounds(a, &diffs[k].va, &la, &loa, &ha, &hia);
        const_bounds(b, &diffs[k].vb, &lb, &lob, &hb, &hib);
        if (la && lb) {
            Lin c = lin_const(loa < lob ? loa : lob), d;
            if (lin_addmul(&d, &s, &c, -1) && !entails_raw(&r, &d, false)) add_fact(&r, d);
        }
        if (ha && hb) {
            Lin c = lin_const(hia > hib ? hia : hib), d;
            if (lin_addmul(&d, &c, &s, -1) && !entails_raw(&r, &d, false)) add_fact(&r, d);
        }
    }
    // Two values that both differ are compared with each other as well: `lo <= hi` holds after
    // `if (c) { lo = mid + 1; } else { hi = mid; }` because it holds at the end of each branch, although
    // neither value is the same on both sides. Sound: the new symbols stand for "the value on whichever
    // path was taken", and a relation is kept only when each path, with its own values, guarantees it.
    int npair = ndiff < JOIN_PAIRS ? ndiff : JOIN_PAIRS;
    for (int k = 0; k < npair; k++) {
        for (int j = k + 1; j < npair; j++) {
            Lin sk = lin_sym(diffs[k].sym), sj = lin_sym(diffs[j].sym), da, db;
            if (!lin_addmul(&da, &diffs[k].va, &diffs[j].va, -1) || !lin_addmul(&db, &diffs[k].vb, &diffs[j].vb, -1)) continue;
            if (da.n == 0 && db.n == 0) {
                // a known distance on each side: the distance afterwards lies between the two
                add_ge(&r, &sk, &sj, da.c < db.c ? da.c : db.c);
                add_ge(&r, &sj, &sk, da.c < db.c ? -db.c : -da.c);
                continue;
            }
            if (ent_ge(a, &diffs[k].va, &diffs[j].va, 1) && ent_ge(b, &diffs[k].vb, &diffs[j].vb, 1)) add_ge(&r, &sk, &sj, 1);
            else if (ent_ge(a, &diffs[k].va, &diffs[j].va, 0) && ent_ge(b, &diffs[k].vb, &diffs[j].vb, 0)) add_ge(&r, &sk, &sj, 0);
            if (ent_ge(a, &diffs[j].va, &diffs[k].va, 1) && ent_ge(b, &diffs[j].vb, &diffs[k].vb, 1)) add_ge(&r, &sj, &sk, 1);
            else if (ent_ge(a, &diffs[j].va, &diffs[k].va, 0) && ent_ge(b, &diffs[j].vb, &diffs[k].vb, 0)) add_ge(&r, &sj, &sk, 0);
            // The distance between the two, against a value that did not change: after
            // `if (c) { lo = mid + 1; } else { hi = mid; }`, `hi - lo` is below what it was when the
            // pass began (the value a `decreases` kept). Asked only of unchanged values that share a
            // name with the distance on one side. Sound for the same reason: kept only when each
            // path, with its own values, guarantees it.
            Lin dk, dj, na, nb;
            if (!lin_addmul(&dk, &sk, &sj, -1) || !lin_scale(&dj, &dk, -1) || !lin_scale(&na, &da, -1) || !lin_scale(&nb, &db, -1)) continue;
            for (int o = 1; o < nothers; o++) {
                const Lin *u = &others[o];
                if (u->n == 0 || (!lin_shares(u, &da) && !lin_shares(u, &db))) continue;
                if (ent_ge(a, u, &da, 1) && ent_ge(b, u, &db, 1)) add_ge(&r, u, &dk, 1);
                else if (ent_ge(a, u, &da, 0) && ent_ge(b, u, &db, 0)) add_ge(&r, u, &dk, 0);
                if (ent_ge(a, u, &na, 1) && ent_ge(b, u, &nb, 1)) add_ge(&r, u, &dj, 1);
                else if (ent_ge(a, u, &na, 0) && ent_ge(b, u, &nb, 0)) add_ge(&r, u, &dj, 0);
            }
        }
    }
    // what depends on an optional: only what both sides learned (the part of the list they share)
    for (CondNode *x = a->conds; x && !r.conds; x = x->next)
        for (CondNode *y = b->conds; y; y = y->next) if (x == y) { r.conds = x; break; }
    for (QuantNode *x = a->quants; x && !r.quants; x = x->next)
        for (QuantNode *y = b->quants; y; y = y->next) if (x == y) { r.quants = x; break; }
    // a value that differs between the two ways still meets the conditions of its type
    if (ndiff_keys) {
        int n = r.nenv;
        Key *ks = xalloc(sizeof(Key) * (size_t)(n + 1));
        bool *hs = xalloc(sizeof(bool) * (size_t)(n + 1));
        for (int i = 0; i < n; i++) { ks[i] = r.env[i].key; hs[i] = r.env[i].heap; }
        for (int i = 0; i < n; i++) {
            Bind *bi = bind_find(&r, &ks[i]);
            if (!bi) continue;
            for (int k = 0; k < ndiff; k++)
                if (bi->val.n == 1 && bi->val.sym[0] == diffs[k].sym && bi->val.coef[0] == 1 && bi->val.c == 0) { binding_facts(&r, &ks[i], hs[i]); break; }
        }
    }
    *out = r;
}

// ---------------------------------------------------------------- products of two unknown values

// x*y is not linear, so each distinct product gets a symbol of its own. What makes
// that useful is comparing products that share a factor: if x <= y and c >= 0 then
// x*c <= y*c. That is exactly what indexing a table as row*width + column needs.
typedef struct { Lin a, b; int sym; } Prod;
static VEC(Prod) prods;

static Val product(State *st, const Lin *a, const Lin *b) {
    Val r = { true, lin_const(0) };
    int at = -1;
    for (int i = 0; i < prods.len; i++) {
        Prod *q = &prods.data[i];
        if ((lin_same(&q->a, a) && lin_same(&q->b, b)) || (lin_same(&q->a, b) && lin_same(&q->b, a))) { at = i; break; }
    }
    if (at < 0) {
        if (prods.len >= 24) { r.lin = lin_sym(fresh_sym()); return r; }
        Prod np = { *a, *b, fresh_sym() };
        vec_push(prods, np);
        at = prods.len - 1;
        ProdDef pd = { np.sym, *a, *b };
        vec_push(prod_defs, pd);
    }
    Z3_QUIET_BEGIN
    Prod me = prods.data[at];
    Lin p = lin_sym(me.sym);
    r.lin = p;
    if (ent_ge_c(st, a, 0) && ent_ge_c(st, b, 0)) add_fact(st, p);
    for (int i = 0; i < prods.len; i++) {
        if (i == at) continue;
        Prod *q = &prods.data[i];
        Lin qs = lin_sym(q->sym);
        for (int mine = 0; mine < 2; mine++) {
            for (int theirs = 0; theirs < 2; theirs++) {
                const Lin *c = mine ? &me.b : &me.a, *x = mine ? &me.a : &me.b;
                const Lin *c2 = theirs ? &q->b : &q->a, *y = theirs ? &q->a : &q->b;
                if (!lin_same(c, c2) || !ent_ge_c(st, c, 0)) continue;
                // p = x*c and q = y*c with c >= 0
                Lin d;
                if (ent_ge(st, y, x, 1)) { if (lin_addmul(&d, &qs, &p, -1) && lin_addmul(&d, &d, c, -1)) add_fact(st, d); }
                else if (ent_ge(st, y, x, 0)) add_ge(st, &qs, &p, 0);
                if (ent_ge(st, x, y, 1)) { if (lin_addmul(&d, &p, &qs, -1) && lin_addmul(&d, &d, c, -1)) add_fact(st, d); }
                else if (ent_ge(st, x, y, 0)) add_ge(st, &p, &qs, 0);
            }
        }
    }
    Z3_QUIET_END
    return r;
}

// ---------------------------------------------------------------- bookkeeping for the report

typedef struct { Loc loc; const char *what; } Left;
typedef struct { Func *fn; int total, proved, by_z3; Left *left; int nleft; int order; } FnReport;
static VEC(FnReport) reports;
static int cur_total, cur_proved, cur_z3;
static VEC(Left) cur_left;
static Func *cur_fn;
static bool cur_strict;
static int recording_off;

static const char *owner_name(Func *f) {
    while (f->is_lambda && f->outer) f = f->outer;
    return f->name;
}

// ---------------------------------------------------------------- saying what was missing

// The entry of the state that holds exactly this value under a name the programmer wrote.
static Bind *sym_bind(State *st, int sym) {
    for (int i = 0; i < st->nenv; i++) {
        Bind *b = &st->env[i];
        const char *n = b->key.root->name;
        if (b->val.n != 1 || b->val.sym[0] != sym || b->val.coef[0] != 1 || b->val.c != 0) continue;
        if (b->key.root->is_tmp || !n || !((n[0] >= 'a' && n[0] <= 'z') || (n[0] >= 'A' && n[0] <= 'Z'))) continue;
        return b;
    }
    return NULL;
}

// How the source writes a value the prover follows: `i`, `p.x`, `len(xs)`. NULL if it has no name here.
static const char *sym_text(State *st, int sym) {
    Bind *b = sym_bind(st, sym);
    if (!b) return NULL;
    CVar *v = b->key.root;
    const char *s = v->is_this ? NULL : v->name;
    Type *t = v->type;
    for (int i = 0; i < b->key.nf; i++) {
        int f = b->key.f[i];
        if (!t) return NULL;
        if (f == -3 || f == ASCII_F) return NULL;   // "holds a value", "is ASCII": a number the source has no name for
        if (f == -2) { if (t->kind == TY_OPT) t = t->elem; continue; }
        while (t->kind == TY_OPT) t = t->elem;
        if (f >= 1000) {
            if (t->kind != TY_TUPLE || f - 1000 >= t->nargs) return NULL;
            s = xfmt("%s.%d", s ? s : "this", f - 1000);
            t = t->args[f - 1000];
            continue;
        }
        if (t->kind != TY_CLASS && t->kind != TY_STRUCT) return NULL;
        TypeInfo *ti = type_info(t);
        if (f < 0 || f >= ti->nfields) return NULL;
        s = s ? xfmt("%s.%s", s, ti->fields[f].name) : ti->fields[f].name;
        t = ti->fields[f].type;
    }
    if (!s) s = "this";
    return b->is_len ? xfmt("len(%s)", s) : s;
}

// One side of a comparison: the terms of `g` whose sign is `sign`, and a constant if there is one.
static const char *side_text(State *st, const Lin *g, int sign, i128 c) {
    const char *s = NULL;
    for (int i = 0; i < g->n; i++) {
        int64_t k = g->coef[i] * sign;
        if (k <= 0) continue;
        const char *n = sym_text(st, g->sym[i]);
        const char *t = k == 1 ? n : xfmt("%lld * %s", (long long)k, n);
        s = s ? xfmt("%s + %s", s, t) : t;
    }
    if (c > 0 || !s) s = s ? xfmt("%s + %lld", s, (long long)c) : xfmt("%lld", (long long)c);
    return s;
}

// `goal >= 0` (or `goal != 0`) the way a programmer would write it: `i < len(xs)`.
// NULL if a value in it has no name, or a number in it is too large to be worth showing.
static const char *goal_text(State *st, const Lin *g, bool ne) {
    i128 big = (i128)1 << 40, c = g->c;
    if (c >= big || c <= -big) return NULL;
    bool right = false;
    for (int i = 0; i < g->n; i++) {
        if (!sym_text(st, g->sym[i]) || g->coef[i] >= big || g->coef[i] <= -big) return NULL;
        if (g->coef[i] < 0) right = true;
    }
    if (ne) return xfmt("%s != %s", side_text(st, g, 1, c > 0 ? c : 0), side_text(st, g, -1, c < 0 ? -c : 0));
    // left + c >= right
    if (c == -1 && !right) return xfmt("%s > 0", side_text(st, g, 1, 0));
    if (c == -1) return xfmt("%s < %s", side_text(st, g, -1, 0), side_text(st, g, 1, 0));
    if (!right) return xfmt("%s >= %s", side_text(st, g, 1, 0), side_text(st, g, -1, -c));
    if (c < 0) return xfmt("%s >= %s", side_text(st, g, 1, 0), side_text(st, g, -1, -c));
    return xfmt("%s <= %s", side_text(st, g, -1, 0), side_text(st, g, 1, c));
}

static i128 lin_value(const Lin *l, const int *syms, const i128 *vals, int n) {
    i128 r = l->c;
    for (int i = 0; i < l->n; i++)
        for (int k = 0; k < n; k++) if (syms[k] == l->sym[i]) r += (i128)l->coef[i] * vals[k];
    return r;
}

// Looks for values that fit every fact known about them and still break the goal. Only
// tried when few values are involved; false when none is found.
#define EX_SYMS 5
static bool find_example(State *st, const Lin *goal, bool ne, int *syms, i128 *vals, int *count) {
    static const i128 tries[] = {
        0, 1, -1, 2, 3, -2, 10, 100, 255, 256, 65535, 65536, INT32_MAX, (i128)INT32_MAX + 1, INT32_MIN,
        UINT32_MAX, INT64_MAX, INT64_MIN, UINT64_MAX };
    int ntries = (int)(sizeof tries / sizeof tries[0]);
    int n = 0;
    for (int i = 0; i < goal->n; i++) {
        if (n == EX_SYMS || goal->coef[i] > CMAX >> 30 || goal->coef[i] < -(CMAX >> 30)) return false;
        syms[n++] = goal->sym[i];
    }
    // every fact that shares a value with the goal, directly or through another fact, must hold too
    FactNode *rows[64];
    int nrows = 0, ndis = 0;
    for (int pass = 0; pass < 2; pass++) {
        for (bool grew = true; grew; ) {
            grew = false;
            for (FactNode *f = pass == 0 ? st->facts : st->diseq; f; f = f->next) {
                bool hit = false, have = false;
                for (int k = 0; k < f->l.n && !hit; k++)
                    for (int q = 0; q < n; q++) if (syms[q] == f->l.sym[k]) { hit = true; break; }
                if (!hit) continue;
                for (int q = 0; q < nrows && !have; q++) have = rows[q] == f;
                if (have) continue;
                if (nrows == 64) return false;
                for (int k = 0; k < f->l.n; k++) {
                    bool known = false;
                    for (int q = 0; q < n; q++) if (syms[q] == f->l.sym[k]) known = true;
                    if (known) continue;
                    if (n == EX_SYMS || f->l.coef[k] > CMAX >> 30 || f->l.coef[k] < -(CMAX >> 30)) return false;
                    syms[n++] = f->l.sym[k];
                }
                rows[nrows++] = f;
                grew = true;
            }
        }
        if (pass == 0) ndis = nrows;        // rows before this are facts, rows after it are "not equal" facts
    }
    if (n > 3) ntries = 8;
    int at[EX_SYMS] = {0};
    for (;;) {
        for (int i = 0; i < n; i++) vals[i] = tries[at[i]];
        i128 g = lin_value(goal, syms, vals, n);
        bool fits = ne ? g == 0 : g < 0;
        for (int q = 0; q < nrows && fits; q++) {
            i128 v = lin_value(&rows[q]->l, syms, vals, n);
            fits = q < ndis ? v >= 0 : v != 0;
        }
        if (fits) { *count = n; return true; }
        int i = 0;
        while (i < n && ++at[i] == ntries) at[i++] = 0;
        if (i == n) return false;
    }
}

// Adds to a message what the compiler was missing: the fact itself, written as source
// (when `say_need`), an example of values it cannot rule out, and what to do about it.
static void explain_missing(SB *m, bool say_need, const char *otherwise) {
    const char *need = NULL;
    if (missing.set && missing.goal.n == 0) {
        sb_puts(m, "\nnote: with the values known at this point, it is certainly false");
    } else if (missing.set) {
        State *st = missing.st;
        if (say_need) need = goal_text(st, &missing.goal, missing.ne);
        if (need) sb_printf(m, "\nnote: what could not be shown: `%s`", need);
        int syms[EX_SYMS], count = 0, said = 0;
        i128 vals[EX_SYMS];
        if (find_example(st, &missing.goal, missing.ne, syms, vals, &count)) {
            for (int i = 0; i < count; i++) {
                const char *n = sym_text(st, syms[i]);
                if (!n || !lin_has_sym(&missing.goal, syms[i])) continue;
                sb_printf(m, "%s`%s` = ", said ? " and " : "\nnote: for example, nothing here rules out ", n);
                if (vals[i] > INT64_MAX) sb_printf(m, "%llu", (unsigned long long)vals[i]);
                else sb_printf(m, "%lld", (long long)vals[i]);
                said++;
            }
        }
        if (need) {
            // a fact about parameters alone (or the fields of a struct parameter) can be asked of the callers
            bool params = !cur_fn->is_lambda && !cur_fn->is_task;
            for (int i = 0; i < missing.goal.n && params; i++) {
                Bind *b = sym_bind(st, missing.goal.sym[i]);
                params = b && (b->key.nf == 0 || b->key.root->type->kind == TY_STRUCT) &&
                         b->key.root->is_param && !b->key.root->is_ref && b->key.root->fn == cur_fn;
            }
            if (params) sb_printf(m, "\nhelp: add `requires %s` to `%s`, or test it first with `if (%s)`", need, cur_fn->name, need);
            else sb_printf(m, "\nhelp: test it first with `if (%s)`, or state it where it becomes true: a loop's `invariant`, or the `ensures` of the function that makes the value", need);
        }
    }
    if (!need) sb_printf(m, "\nhelp: %s", otherwise);
    missing.set = false;
}

// A condition made only of comparisons joined by `&&`: when it cannot be proved, the
// question that failed last is the part that is missing.
static Func *cond_call(CExpr *c);
static bool plain_cond(CExpr *c) {
    if (c && cond_call(c)) return plain_cond(cond_call(c)->cond_expr);
    return c && (c->kind == CE_CMP || (c->kind == CE_AND && plain_cond(c->a) && plain_cond(c->b)));
}

// The message for an obligation that had to be proved and was not.
static void strict_error(Loc loc, const char *what, const char *detail) {
    bool own = false;
    for (Func *g = cur_fn; g; g = g->is_lambda ? g->outer : NULL) if (g->is_strict) own = true;
    SB m = {0};
    if (own) sb_printf(&m, "%s\nnote: `%s` is strict, so this must be proved when compiling", detail, owner_name(cur_fn));
    else sb_printf(&m, "%s\nnote: the program is built with `--strict`, so this must be proved when compiling", detail);
    // for an overflow the limit itself is not worth showing: the choices are
    if (strcmp(what, "overflow") == 0)
        explain_missing(&m, false, "if wrapping around is what is meant, use `+%`, `-%` or `*%`; if not, bound the values with a test or a `requires`");
    else explain_missing(&m, true, "add a test, a `requires`, or an `invariant` that settles it");
    error_at(loc, "%s", sb_str(&m));
    free(m.data);
}

static void oblige_at(Loc loc, bool proved, const char *what, const char *detail) {
    if (recording_off) return;
    cur_total++;
    if (proved) { cur_proved++; if (z3_by) cur_z3++; z3_by = false; missing.set = false; return; }
    z3_by = false;
    Left l = { loc, what };
    vec_push(cur_left, l);
    if (cur_strict) strict_error(loc, what, detail);
    missing.set = false;
}

static void oblige(CExpr *e, bool proved, const char *what, const char *detail) {
    if (recording_off) return;
    e->proved = proved;
    oblige_at(e->loc, proved, what, detail);
}

// ---------------------------------------------------------------- what a function needs from its callers

// When an obligation in a function's body cannot be proved there, but what it needs is a
// statement about the function's parameters as they were on entry (`i < len(xs)`), the
// need is noted and every call is asked to show it for its own arguments. If every call
// can, the obligation is proved after all, without anyone having written a `requires`.
// This is only done for functions all of whose callers are seen: not for function
// values, methods that can be overridden, or functions that call themselves.
typedef struct { Func *fn; int idx; } NeedDep;
typedef struct {
    Lin g[2]; int ng;
    CExpr *node;                // the obligation it came from; NULL for a need passed on from a callee
    Loc loc; const char *what, *detail;
    int left_idx;
    bool failed, strict;
    bool z3;                    // Z3 settled a question it took to show it
    VEC(NeedDep) deps;          // holds only if these needs of callers hold too
} Need;
typedef VEC(Need) NeedVec;
static int *cur_entry;          // symbol of each parameter's value (or length) on entry, or -1

static bool lin_on_entry(const Lin *l) {
    if (!cur_entry || l->n == 0) return false;
    for (int i = 0; i < l->n; i++) {
        bool found = false;
        for (int k = 0; k < cur_fn->nparams; k++) if (cur_entry[k] == l->sym[i]) found = true;
        if (!found) return false;
    }
    return true;
}

// Is a - b >= k known here? If not, can it be left to the callers?
static bool ge_or_need(State *st, const Lin *a, const Lin *b, i128 k, Need *nd) {
    if (ent_ge(st, a, b, k)) return true;
    Lin d;
    if (!lin_addmul(&d, a, b, -1)) return false;
    d.c -= k;
    if (!lin_on_entry(&d) || nd->ng >= 2) return false;
    nd->g[nd->ng++] = d;
    return true;
}

// An obligation that holds if the callers meet `nd`. Counted as not proved until they have all been looked at.
static void oblige_needing(CExpr *e, Need *nd, const char *what, const char *detail) {
    if (recording_off) return;
    e->proved = false;
    cur_total++;
    Left l = { e->loc, what };
    nd->node = e;
    nd->loc = e->loc;
    nd->what = what;
    nd->detail = detail;
    nd->left_idx = cur_left.len;
    nd->strict = cur_strict;
    nd->z3 = z3_by;
    z3_by = false;
    vec_push(cur_left, l);
    if (!cur_fn->needs) cur_fn->needs = xalloc(sizeof(NeedVec));
    NeedVec *v = cur_fn->needs;
    vec_push(*v, *nd);
}

// Does this need hold: no call failed to show it, and every need it was passed on as holds?
// `z3` is set if Z3 settled a question on the way.
static bool need_holds(Func *f, int idx, int depth, bool *z3) {
    NeedVec *nv = f->needs;
    if (!nv || idx >= nv->len || depth > 64 || f->unknown_callers || f->needs_blocked) return false;
    Need *nd = &nv->data[idx];
    if (nd->failed) return false;
    for (int i = 0; i < nd->deps.len; i++) if (!need_holds(nd->deps.data[i].fn, nd->deps.data[i].idx, depth + 1, z3)) return false;
    if (nd->z3) *z3 = true;
    return true;
}

static bool needs_possible(Func *f) {
    return f->decl && !f->is_lambda && !f->is_task && !f->is_generator && !f->decl->foreign && !f->decl->is_abstract && f != main_func;
}

// ---------------------------------------------------------------- what a function gives its callers

// The other direction of a need: what holds of a function's result at every `return`, as a
// statement about the result (a whole number, or the length of a list or text) and the
// parameters as they were on entry: `0 <= result`, `result < n`, `len(result) == len(xs)`.
// A call that is known to run this body learns it, without anyone having written an
// `ensures`. Candidates are made at the first `return` that is reached and kept only while
// each later one guarantees them too, weakened where that saves them. Nothing found here
// rests on itself: a call of the function to itself is looked at before its results are known.
typedef struct { int sign; Lin rhs; bool rel; } Give;      // sign * (result - rhs) >= 0; rel: rhs is a parameter plus a small number
typedef struct { Give g[20]; int n; bool seen; } Gives;

static bool gives_possible(Func *f) {
    return f->decl && !f->is_lambda && !f->is_task && !f->is_generator && !f->is_ctor && !f->decl->foreign && !f->decl->is_abstract
        && f->ret && (int_like(f->ret) || seq_like(f->ret));
}
static bool give_holds(State *st, const Give *g, const Lin *v) {
    Lin d;
    if (g->sign > 0 ? !lin_addmul(&d, v, &g->rhs, -1) : !lin_addmul(&d, &g->rhs, v, -1)) return false;
    return entails_raw(st, &d, true);
}
static void give_push(Gives *gv, Give g) {
    for (int i = 0; i < gv->n; i++) if (gv->g[i].sign == g.sign && lin_same(&gv->g[i].rhs, &g.rhs)) return;
    if (gv->n < 20) gv->g[gv->n++] = g;
}
// At a `return` of the function being proved: `v` is what it returns.
static void note_result(State *st, Val v) {
    Func *f = cur_fn;
    if (recording_off || st->dead || !f || !gives_possible(f) || !f->entry_syms) return;
    if (!f->gives) f->gives = xalloc(sizeof(Gives));
    Gives *gv = f->gives;
    if (!v.has) { gv->seen = true; gv->n = 0; return; }
    i128 tlo = 0, thi = LEN_MAX;
    bool ranged = seq_like(f->ret) || type_range(f->ret, &tlo, &thi);
    bool hl, hh;
    i128 lo, hi;
    const_bounds(st, &v.lin, &hl, &lo, &hh, &hi);
    if (!gv->seen) {
        gv->seen = true;
        // the result written in the parameters alone, when it can be: `n - 1`, `a + b`
        bool on_entry = v.lin.n > 0;
        for (int i = 0; i < v.lin.n && on_entry; i++) {
            bool found = false;
            for (int k = 0; k < f->nparams; k++) if (f->entry_syms[k] == v.lin.sym[i]) found = true;
            on_entry = found;
        }
        if (on_entry) { give_push(gv, (Give){ 1, v.lin, false }); give_push(gv, (Give){ -1, v.lin, false }); }
        // the numbers it lies between, unless they are only those of its type
        if (hl && !(ranged && lo <= tlo)) give_push(gv, (Give){ 1, lin_const(lo), false });
        if (hh && !(ranged && hi >= thi)) give_push(gv, (Give){ -1, lin_const(hi), false });
        // how it stands to each parameter: the strongest of `>= p + 1`, `>= p`, `>= p - 1`, and likewise from above
        for (int j = 0; j < f->nparams && j < 6; j++) {
            if (f->entry_syms[j] < 0) continue;
            for (int k = 1; k >= -1; k--) {
                Give g = { 1, lin_sym(f->entry_syms[j]), true };
                g.rhs.c = k;
                if (give_holds(st, &g, &v.lin)) { give_push(gv, g); break; }
            }
            for (int k = -1; k <= 1; k++) {
                Give g = { -1, lin_sym(f->entry_syms[j]), true };
                g.rhs.c = k;
                if (give_holds(st, &g, &v.lin)) { give_push(gv, g); break; }
            }
        }
        return;
    }
    int m = 0;
    for (int i = 0; i < gv->n; i++) {
        Give g = gv->g[i];
        bool ok = give_holds(st, &g, &v.lin);
        if (!ok && g.rhs.n == 0) {
            // a plain number: the wider of the two ranges, if this `return` has one
            if (g.sign > 0 && hl && lo < g.rhs.c && !(ranged && lo <= tlo)) { g.rhs.c = lo; ok = true; }
            if (g.sign < 0 && hh && hi > g.rhs.c && !(ranged && hi >= thi)) { g.rhs.c = hi; ok = true; }
        }
        while (!ok && g.rel && (g.sign > 0 ? g.rhs.c > -1 : g.rhs.c < 1)) {
            g.rhs.c -= g.sign;
            ok = give_holds(st, &g, &v.lin);
        }
        if (ok) gv->g[m++] = g;
    }
    gv->n = m;
}
// At a call that runs the body of `f`: what `f` gives, said of this call's arguments and result.
static void gives_apply(State *st, Func *f, const Val *av, int n, int off, const Val *res) {
    Gives *gv = f->gives;
    for (int i = 0; gv && i < gv->n; i++) {
        const Lin *r = &gv->g[i].rhs;
        Lin sub = lin_const(r->c);
        bool ok = true;
        for (int t = 0; t < r->n && ok; t++) {
            int pi = -1;
            for (int k = 0; k < f->nparams; k++) if (f->entry_syms[k] == r->sym[t]) pi = k;
            Lin next;
            if (pi < 0 || pi + off >= n || !av[pi + off].has || !lin_addmul(&next, &sub, &av[pi + off].lin, r->coef[t])) ok = false;
            else sub = next;
        }
        if (!ok) continue;
        if (gv->g[i].sign > 0) add_ge(st, &res->lin, &sub, 0);
        else add_ge(st, &sub, &res->lin, 0);
    }
}

// ---------------------------------------------------------------- expressions

typedef struct LoopCtx { State *breaks; int nbreaks; State *conts; int nconts; } LoopCtx;

static Val ev(State *st, CExpr *e, bool run);
static void ex_stmts(State *st, CStmt **ss, int n, LoopCtx *lc);
static void assume(State *st, CExpr *c, bool truth);
static bool prove_not(State *st, CExpr *c);
static bool prove(State *st, CExpr *c);
static bool prove_not(State *st, CExpr *c);
static void quant_enter(State *st, CExpr *q);

// ---------------------------------------------------------------- one element of a known forall

// A variable whose value is the same wherever it can be read: a parameter that is not `ref`,
// a local that is given one value and never changed, a fixed global.
static bool stable_var(CVar *v) {
    if (v->is_global) return v->is_fixed && !v->mutated;
    return !v->mutated && !v->is_ref && !v->is_this && !v->alias && !v->par_written && !v->is_field_proxy;
}
// Can the condition of a known forall be read again later and mean the same: it uses only
// numbers, its own variable, stable variables, lengths, and elements of stable lists.
// `lists` counts the elements read at the quantifier's own variable, as `xs[i]`.
static bool quant_body_ok(CExpr *e, QuantNode *n, int *lists) {
    if (!e) return true;
    switch (e->kind) {
    case CE_INT: case CE_BOOL: case CE_STR: case CE_FLOAT: return true;
    case CE_VAR:
        if (e->var == n->q->var) return true;
        if (!stable_var(e->var)) return false;
        for (int i = 0; i < n->nvars; i++) if (n->vars[i] == e->var) return true;
        if (n->nvars >= QVARS) return false;
        n->vars[n->nvars++] = e->var;
        return true;
    case CE_INDEX: {
        Type *lt = e->a->type;
        if ((lt->kind == TY_LIST || lt->kind == TY_ARRAY || lt->kind == TY_STRING) && e->a->kind == CE_VAR
            && e->b->kind == CE_VAR && e->b->var == n->q->var) (*lists)++;
        return quant_body_ok(e->a, n, lists) && quant_body_ok(e->b, n, lists);
    }
    case CE_CMP: case CE_AND: case CE_OR: case CE_BINOP:
        return quant_body_ok(e->a, n, lists) && quant_body_ok(e->b, n, lists);
    case CE_NOT: case CE_UNOP: case CE_CONV:
        return quant_body_ok(e->a, n, lists);
    case CE_INTR:
        return e->op == I_LEN && e->nargs == 1 && quant_body_ok(e->args[0], n, lists);
    default:
        return false;
    }
}
static void quant_known(State *st, CExpr *q) {
    QuantNode *n = xalloc(sizeof *n);
    n->q = q;
    int lists = 0;
    if (!quant_body_ok(q->args[2], n, &lists) || !lists) return;
    n->lo = ev(st, q->args[0], false);
    n->hi = ev(st, q->args[1], false);
    if (!n->lo.has || !n->hi.has) return;
    n->next = st->quants;
    st->quants = n;
}
// While a known forall is applied to one element, `list[i]` with the quantifier's variable
// bound to `idx` is read as `val`, the value just read from that element.
static struct { bool on; CVar *list; Lin idx; Val val; } elem_over;

// The element `list[idx]` was just read, and its value is `r`: what each known forall about
// that list says of it, where `idx` is known to lie in the quantifier's range.
static void quant_learn(State *st, CVar *list, Lin idx, Val r) {
    if (elem_over.on || !r.has) return;
    for (QuantNode *n = st->quants; n; n = n->next) {
        bool about = false;
        for (int i = 0; i < n->nvars; i++) if (n->vars[i] == list) about = true;
        if (!about) continue;
        Lin d;
        if (!lin_addmul(&d, &idx, &n->lo.lin, -1) || !entails_raw(st, &d, true)) continue;
        if (!lin_addmul(&d, &n->hi.lin, &idx, -1)) continue;
        d.c -= 1;
        if (!entails_raw(st, &d, true)) continue;
        elem_over.on = true;
        elem_over.list = list;
        elem_over.idx = idx;
        elem_over.val = r;
        Key k = { n->q->var, 0, {0} };
        forget_root(st, n->q->var);
        bind_set(st, &k, idx, false, false);
        assume(st, n->q->args[2], true);
        forget_root(st, n->q->var);
        elem_over.on = false;
    }
}
// A variable is declared again (a loop's next pass): what was known about its old value goes.
static void quant_forget(State *st, CVar *v) {
    bool hit = false;
    for (QuantNode *n = st->quants; n && !hit; n = n->next)
        for (int i = 0; i < n->nvars; i++) if (n->vars[i] == v) hit = true;
    if (!hit) return;
    QuantNode *keep = NULL, **tail = &keep;
    for (QuantNode *n = st->quants; n; n = n->next) {
        bool mentions = false;
        for (int i = 0; i < n->nvars; i++) if (n->vars[i] == v) mentions = true;
        if (mentions) continue;
        QuantNode *c = xalloc(sizeof *c);
        *c = *n;
        c->next = NULL;
        *tail = c;
        tail = &c->next;
    }
    st->quants = keep;
}



// ---------------------------------------------------------------- types with a condition (SPEC 5.6)

// While the condition of a type is assumed or proved for a value, its parameter `value`
// stands for the place that holds the value: reading `value.month` reads that place's field.
// A value without a place gets a scratch place of its own.
typedef struct { CVar *var; Key key; bool heap; Type *type; } Alias;
#define MAX_ALIAS 8
static Alias aliases[MAX_ALIAS];
static int naliases;
static CVar scratch_vals[MAX_ALIAS];

static Func *cond_call(CExpr *c) {
    if (c->kind != CE_CALL || !c->fn || !c->fn->cond_of || !c->fn->cond_expr || c->nargs != 1) return NULL;
    return c->fn;
}
static Type *natural(CExpr *e) { return e->full ? e->full : e->type; }

static bool alias_active(const Key *k, Type *t) {
    for (int i = 0; i < naliases; i++)
        if (aliases[i].type == t && key_same(&aliases[i].key, k)) return true;
    return false;
}

enum { CA_ASSUME, CA_ASSUME_FALSE, CA_PROVE, CA_PROVE_NOT };
// The condition of `f` (a type's condition function) for the value at `k`, or, with no place, the value `v`.
static bool cond_apply(State *st, Func *f, Type *t, const Key *k, bool heap, Val v, int act) {
    if (naliases >= MAX_ALIAS - 1 || st->dead) return act == CA_PROVE || act == CA_PROVE_NOT ? st->dead : false;
    CVar *pv = f->params[0];
    CVar *scratch = NULL;
    Alias a = { pv, {0}, heap, t };
    if (k) a.key = *k;
    else {
        if (!v.has || (!int_like(pv->type) && !seq_like(pv->type))) return false;
        scratch = &scratch_vals[naliases];
        scratch->type = pv->type;
        scratch->name = "value";
        a.key = (Key){ scratch, 0, {0} };
        forget_root(st, scratch);
        bind_set(st, &a.key, v.lin, seq_like(pv->type), false);
    }
    aliases[naliases++] = a;
    recording_off++;
    bool r = false;
    switch (act) {
    case CA_ASSUME: assume(st, f->cond_expr, true); break;
    case CA_ASSUME_FALSE: assume(st, f->cond_expr, false); break;
    case CA_PROVE: r = prove(st, f->cond_expr); break;
    default: r = prove_not(st, f->cond_expr); break;
    }
    recording_off--;
    naliases--;
    if (scratch) forget_root(st, scratch);
    return r;
}

// What the type of a value says about it: the condition of each type in the chain
// (`Small` is an `Index`, which is an `int`). `key` is the place holding it, or NULL.
static void assume_type(State *st, Type *t, const void *key, bool heap, Val v) {
    const Key *k = key;
    for (Type *c = t; c && c->cdecl; c = c->base) {
        Func *f = c->cond_fn;
        if (!f || !f->cond_expr || (k && alias_active(k, c))) continue;
        cond_apply(st, f, c, k, heap, v, CA_ASSUME);
    }
}

// The type a place has: its variable's type, and then each field, part or optional on the way.
static Type *key_step(Type *t, int f) {
    if (!t) return NULL;
    if (f == -2) return t->kind == TY_OPT ? t->elem : NULL;
    while (t->kind == TY_OPT) t = t->elem;
    if (f >= 1000) return t->kind == TY_TUPLE && f - 1000 < t->nargs ? t->args[f - 1000] : NULL;
    if (t->kind != TY_STRUCT && t->kind != TY_CLASS) return NULL;
    TypeInfo *ti = type_info(t);
    return f >= 0 && f < ti->nfields ? ti->fields[f].type : NULL;
}

// A place got a value nothing is known about: what the types along its path say is known.
// Every way of changing a value of a type with a condition tests it, and no part of one can be
// changed on its own, so the condition holds of whatever the place holds now.
static void binding_facts(State *st, const Key *k, bool heap) {
    if (!k->root || naliases >= MAX_ALIAS - 1) return;
    for (int i = 0; i < naliases; i++) if (aliases[i].key.root == k->root && k->root == &scratch_vals[i]) return;
    Key p = { k->root, 0, {0} };
    Type *t = k->root->type;
    for (int j = 0; t; j++) {
        if (t->cdecl) assume_type(st, t, &p, heap, NOVAL);
        if (j == k->nf) return;
        p.f[p.nf++] = k->f[j];
        t = key_step(t, k->f[j]);
    }
}

// ---------------------------------------------------------------- class invariants

// Every method of a class tests the class's invariants on the way in and on the way out,
// and a constructor tests them at its end (the checker writes those tests). The test on the
// way in is there because a field may have been changed from outside since the last method
// finished. For many classes that cannot happen, and the prover then knows more:
//
// A class's invariants are SEALED when nothing but the class's own code can make them false:
//   (a) they read only fields of the object itself, not through another object, not `weak`
//       ones, and call nothing: so only a write to one of those fields can change them;
//   (b) every write to such a field, anywhere in the program, is an assignment (or `push` and
//       the like) on `this.field` written in a method of the class or of a class that extends
//       it, or in a constructor. Not in a lambda, a parallel task or a generator, not
//       through another name for an object, and the field is never handed on with `ref`.
// Every such method tests the invariants at each of its exits (also where `try` leaves it).
//
// Rule 1 (after a call). In a method of a sealed class, if the invariants are shown to hold
// just before a call, they hold again when the call returns, whatever the call did.
//   Why: while the call runs, the object's fields are written only inside methods running on
//   this same object (b), further up the stack. Take the last such write: the method it is in
//   returns before the call does, and tests the invariants on its way out, after that write.
//   No write follows, and by (a) nothing else changes them. If no such method ran, nothing
//   changed. So the facts about the fields are dropped as for any call, but the invariant
//   itself is put back.
//
// Rule 2 (on entry). The test on the way in is proved for every method of a sealed class when,
// in addition,
//   (c) wherever a method of the class (or a constructor that lets the object out) makes a
//       call that might lead back into a method of the class, the invariants are shown to
//       hold at that call; and
//   (d) wherever an object of the class is created by naming its fields, the invariants are
//       shown to hold for the values given (creation through a constructor is tested by the
//       constructor's own end).
//   Why, by looking at the first entry where the invariant would be false: the object's fields
//   were last written inside a method (or constructor) running on that object. If that one has
//   returned, its exit test (or (d), if the object was never written since it was made) says
//   the invariant held then, and nothing changed it since. If it is still running, the entry
//   was reached through a call it made, and (c) says the invariant held at that call; the
//   functions in between are not running on this object's fields (b).
// When (c) or (d) fails anywhere, the class keeps all its entry tests. The body of a method is
// looked at assuming the invariant on entry either way: it was proved, or it is tested there.
//
// Classes with type parameters are left as they were (every test stays).
typedef struct ClassInv {
    Type *cls;              // the class that declares the invariants
    Func *ref;              // a method whose body opens with the tests of these invariants
    CExpr **inv; int ninv;  // the invariants as lowered in `ref`: they read `ref->this_var`
    bool *reads;            // for each field of cls: do the invariants read it
    bool sealed;            // (a) and (b) hold
    bool open;              // (c) or (d) failed somewhere
    signed char *reach;     // by function id: 1 calling it may lead into a method of this class, -1 it cannot, 0 not asked yet
} ClassInv;
static VEC(ClassInv) class_invs;
static int max_func_id;

static ClassInv *class_inv_of(Type *c) {
    for (int i = 0; i < class_invs.len; i++) if (class_invs.data[i].cls == c) return &class_invs.data[i];
    return NULL;
}

static bool is_self(CExpr *a, CVar *self) {
    while (a && a->kind == CE_UPCAST) a = a->a;
    return a && a->kind == CE_VAR && a->var == self;
}

// (a): may an invariant contain this expression? Notes the fields of the object it reads.
static VarVec inv_locals;
static bool inv_ok(ClassInv *ci, CExpr *e, CVar *self) {
    if (!e) return true;
    switch (e->kind) {
    case CE_INT: case CE_FLOAT: case CE_BOOL: case CE_STR: case CE_NONE:
        return true;
    case CE_VAR:
        if (e->var->is_global) return e->var->is_fixed && !e->var->mutated;
        for (int i = 0; i < inv_locals.len; i++) if (inv_locals.data[i] == e->var) return true;     // a quantifier's variable
        return false;           // the object as a whole, or a name that is not the class's own
    case CE_FIELD:
        if (is_self(e->a, self)) {
            TypeInfo *ti = type_info(ci->cls);
            if (e->index < 0 || e->index >= ti->nfields || ti->fields[e->index].is_weak) return false;
            ci->reads[e->index] = true;
            return true;
        }
        if (e->a->type->kind != TY_STRUCT) return false;        // through another object: its fields change on their own
        return inv_ok(ci, e->a, self);
    case CE_TUPLE_GET: case CE_OPT_GET: case CE_ENUM_GET: case CE_UNOP: case CE_NOT: case CE_CONV:
    case CE_OPT_WRAP: case CE_OPT_HAS: case CE_ENUM_TAG: case CE_IS: case CE_UPCAST: case CE_DOWNCAST:
        return inv_ok(ci, e->a, self);
    case CE_CMP: {
        FuncVec fs = {0};
        cmp_calls(e, &fs);
        if (fs.len) return false;       // runs a `less` method: a call
        return inv_ok(ci, e->a, self) && inv_ok(ci, e->b, self);
    }
    case CE_INDEX: case CE_MAP_GET: case CE_BINOP: case CE_AND: case CE_OR: case CE_RANGE:
        return inv_ok(ci, e->a, self) && inv_ok(ci, e->b, self);
    case CE_COND: case CE_SLICE:
        return inv_ok(ci, e->a, self) && inv_ok(ci, e->b, self) && inv_ok(ci, e->c, self);
    case CE_LIST: case CE_TUPLE:
        for (int i = 0; i < e->nargs; i++) if (!inv_ok(ci, e->args[i], self)) return false;
        return true;
    case CE_INTR:
        switch ((Intr)e->op) {
        case I_LEN: case I_ABS: case I_LIST_CONTAINS: case I_STR_CONTAINS: case I_MAP_HAS: case I_RANGE_HAS: case I_STR_CMP:
            for (int i = 0; i < e->nargs; i++) if (!inv_ok(ci, e->args[i], self)) return false;
            return true;
        default:
            return false;
        }
    case CE_BLOCK:
        if ((e->index == QUANT_ALL || e->index == QUANT_ANY) && e->nargs == 3) {
            // the statements are the loop that tests the same thing at run time: the parts say it all
            if (!inv_ok(ci, e->args[0], self) || !inv_ok(ci, e->args[1], self)) return false;
            vec_push(inv_locals, e->var);
            bool ok = inv_ok(ci, e->args[2], self);
            inv_locals.len--;
            return ok;
        }
        if (e->index == 0) {
            // values worked out once and named (`a <= b <= c` names b): each must be allowed itself
            int mark = inv_locals.len;
            bool ok = true;
            for (int i = 0; i < e->nstmts && ok; i++) {
                CStmt *s = e->stmts[i];
                if (s->kind != CS_LET || !s->e || !inv_ok(ci, s->e, self)) ok = false;
                else vec_push(inv_locals, s->var);
            }
            ok = ok && inv_ok(ci, e->a, self);
            inv_locals.len = mark;
            return ok;
        }
        return false;
    default:
        return false;           // a call, a function value, a new object, ...
    }
}

// (b): a place is written, in function g. `direct`: by an assignment or a list/map operation written
// right there; otherwise it is handed to other code (`ref`, a struct method that changes it, a task).
static void inv_note_write(Func *g, CExpr *p, bool direct) {
    while (p) {
        switch (p->kind) {
        case CE_FIELD:
            if (p->a->type->kind == TY_CLASS) {
                for (int i = 0; i < class_invs.len; i++) {
                    ClassInv *ci = &class_invs.data[i];
                    if (!ci->sealed) continue;
                    if (!class_is_subclass(p->a->type, ci->cls) && !class_is_subclass(ci->cls, p->a->type)) continue;
                    if (p->index < 0 || p->index >= type_info(ci->cls)->nfields || !ci->reads[p->index]) continue;
                    // allowed: directly, on `this`, in a method of the class or of one that extends it, or in a
                    // constructor of the class or of one it extends (which runs before the object's own constructor ends)
                    bool frame = g && g->is_method && !g->is_lambda && !g->is_task && !g->is_generator && g->owner && g->owner->kind == TY_CLASS &&
                                 (class_is_subclass(g->owner, ci->cls) || (g->is_ctor && class_is_subclass(ci->cls, g->owner)));
                    if (!(direct && frame && is_self(p->a, g->this_var))) ci->sealed = false;
                }
                return;         // what lies before this is only read, to find the object
            }
            p = p->a;
            break;
        case CE_INDEX: case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET: case CE_ENUM_GET: case CE_UPCAST: case CE_DOWNCAST:
            p = p->a;
            break;
        default:
            return;
        }
    }
}

typedef struct { FuncVec callees; bool unknown, done; } CallInfo;      // what a function's body calls; `unknown`: something the prover cannot name
static CallInfo *call_info;
static char *inv_scanned;

static void inv_scan_func(Func *g);
static void inv_scan_stmts(Func *g, CStmt **ss, int n, CallInfo *ci);
static void inv_scan_expr(Func *g, CExpr *e, CallInfo *ci) {
    if (!e) return;
    switch (e->kind) {
    case CE_CALL: case CE_CALL_VIRT:
        if (e->fn) vec_push(ci->callees, e->fn); else ci->unknown = true;
        // fall through
    case CE_CALL_CLOSURE:
        if (e->kind == CE_CALL_CLOSURE) ci->unknown = true;
        for (int i = 0; i < e->nargs; i++) {
            bool recv = i == 0 && e->fn && e->fn->is_method && !e->fn->is_ctor && e->fn->owner && e->fn->owner->kind == TY_STRUCT && e->fn->mutates_this;
            if ((e->refs && e->refs[i]) || recv) inv_note_write(g, e->args[i], false);
        }
        break;
    case CE_INTR:
        switch ((Intr)e->op) {
        case I_LIST_PUSH: case I_LIST_POP: case I_LIST_INSERT: case I_LIST_REMOVE_AT: case I_LIST_CLEAR:
        case I_MAP_SET: case I_MAP_REMOVE: case I_MAP_CLEAR: case I_SET_ADD: case I_LIST_EXTEND:
            if (e->nargs) inv_note_write(g, e->args[0], true);
            break;
        case I_ATOMIC_ADD: case I_ATOMIC_SET: case I_PY_SETATTR: case I_PY_SETITEM:
            if (e->nargs) inv_note_write(g, e->args[0], false);
            break;
        case I_STREAM_NEXT: case I_PAR_FOR: case I_PAR_RUN: case I_PY_ATTEMPT:
            ci->unknown = true;         // runs a generator's body, or tasks
            break;
        default: break;
        }
        break;
    case CE_CLOSURE:
        for (int i = 0; i < e->nargs; i++) if (e->refs && e->refs[i]) inv_note_write(g, e->args[i], false);
        if (e->fn) { vec_push(ci->callees, e->fn); inv_scan_func(e->fn); }
        break;
    case CE_FUNCREF:
        if (e->fn) { vec_push(ci->callees, e->fn); inv_scan_func(e->fn); }
        break;
    case CE_CMP: {
        // `a < b` on lists or tuples of a type with its own order runs its `less` method
        FuncVec fs = {0};
        cmp_calls(e, &fs);
        for (int i = 0; i < fs.len; i++) vec_push(ci->callees, fs.data[i]);
        break;
    }
    case CE_BLOCK:
        inv_scan_stmts(g, e->stmts, e->nstmts, ci);
        break;
    default: break;
    }
    inv_scan_expr(g, e->a, ci);
    inv_scan_expr(g, e->b, ci);
    if (e->kind != CE_INDEX) inv_scan_expr(g, e->c, ci);
    for (int i = 0; i < e->nargs; i++) inv_scan_expr(g, e->args[i], ci);
}
static void inv_scan_stmts(Func *g, CStmt **ss, int n, CallInfo *ci) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_ASSIGN) inv_note_write(g, s->target, true);
        if (s->kind == CS_YIELD) ci->unknown = true;
        inv_scan_expr(g, s->e, ci);
        inv_scan_expr(g, s->target, ci);
        inv_scan_expr(g, s->msg, ci);
        inv_scan_stmts(g, s->body, s->nbody, ci);
        inv_scan_stmts(g, s->els, s->nels, ci);
        inv_scan_stmts(g, s->step, s->nstep, ci);
    }
}
static void inv_scan_func(Func *g) {
    if (!g || g->id < 0 || g->id > max_func_id) {
        // a function the tables have no room for: nothing can be promised about any class
        for (int i = 0; i < class_invs.len; i++) class_invs.data[i].sealed = false;
        return;
    }
    if (inv_scanned[g->id]) return;
    inv_scanned[g->id] = 1;
    inv_scan_stmts(g, g->body, g->nbody, &call_info[g->id]);
}

// Works out which classes have sealed invariants. Before any function is proved.
static void class_invs_init(void) {
    extern Func *init_func;
    max_func_id = init_func ? init_func->id : 0;
    for (int i = 0; i < all_funcs.len; i++) if (all_funcs.data[i]->id > max_func_id) max_func_id = all_funcs.data[i]->id;
    max_func_id += 16;
    call_info = xalloc(sizeof(CallInfo) * (size_t)(max_func_id + 1));
    inv_scanned = xalloc((size_t)max_func_id + 1);
    for (int i = 0; i < all_types.len; i++) {
        Type *t = all_types.data[i];
        if (t->kind != TY_CLASS || !t->decl || !t->info || t->info->state != 2 || type_has_param(t)) continue;
        if (t->decl->ninvariants == 0 || t->decl->ntparams > 0) continue;
        // a method of the class, or of a class that extends it: its body opens with the tests
        ClassInv ci;
        memset(&ci, 0, sizeof ci);
        ci.cls = t;
        int at = 0;
        for (int k = 0; k < all_funcs.len && !ci.ref; k++) {
            Func *m = all_funcs.data[k];
            if (!m->is_method || m->is_ctor || m->is_lambda || m->state != 2 || !m->owner || m->owner->kind != TY_CLASS) continue;
            if (type_has_param(m->owner) || m->owner->decl->ntparams > 0 || !class_is_subclass(m->owner, t)) continue;
            at = 0;
            for (Type *c = m->owner; c && c != t; c = type_info(c)->parent) at += c->decl->ninvariants;
            bool fits = at + t->decl->ninvariants <= m->nbody;
            for (int q = 0; fits && q < at + t->decl->ninvariants; q++)
                if (m->body[q]->kind != CS_CHECK || m->body[q]->stop != STOP_INVARIANT) fits = false;
            if (fits) ci.ref = m;
        }
        if (!ci.ref) continue;          // no method: no entry test to drop
        ci.ninv = t->decl->ninvariants;
        ci.inv = xalloc(sizeof(CExpr *) * (size_t)ci.ninv);
        ci.reads = xalloc((size_t)type_info(t)->nfields + 1);
        ci.sealed = true;
        for (int q = 0; q < ci.ninv; q++) {
            ci.inv[q] = ci.ref->body[at + q]->e;
            inv_locals.len = 0;
            if (!inv_ok(&ci, ci.inv[q], ci.ref->this_var)) ci.sealed = false;
        }
        vec_push(class_invs, ci);
    }
    if (!class_invs.len) return;
    for (int i = 0; i < all_funcs.len; i++) if (all_funcs.data[i]->state == 2) inv_scan_func(all_funcs.data[i]);
    if (init_func) inv_scan_func(init_func);
}

// May calling f lead into a method of the class (one whose entry test could be dropped)?
static bool inv_reach_walk(ClassInv *ci, Func *f, char *seen) {
    if (!f || f->id < 0 || f->id > max_func_id) return true;
    if (seen[f->id]) return false;
    seen[f->id] = 1;
    if (f->is_method && !f->is_ctor && f->owner && f->owner->kind == TY_CLASS && class_is_subclass(f->owner, ci->cls)) return true;
    if (f->decl && f->decl->foreign) return false;      // foreign code does not call back into the program
    if (f->state != 2 || !inv_scanned[f->id]) return true;
    CallInfo *in = &call_info[f->id];
    if (in->unknown) return true;
    for (int i = 0; i < in->callees.len; i++) if (inv_reach_walk(ci, in->callees.data[i], seen)) return true;
    if (f->has_overrides) {
        // a call through the method table lands in this method or in one that overrides it
        for (int i = 0; i < all_funcs.len; i++) {
            Func *g = all_funcs.data[i];
            for (Func *o = g->overridden; o; o = o->overridden)
                if (o == f && inv_reach_walk(ci, g, seen)) return true;
        }
    }
    return false;
}
static bool inv_may_reach(ClassInv *ci, Func *f) {
    if (!f || f->id < 0 || f->id > max_func_id) return true;
    if (!ci->reach) ci->reach = xalloc((size_t)max_func_id + 1);
    if (!ci->reach[f->id]) {
        char *seen = calloc((size_t)max_func_id + 1, 1);
        ci->reach[f->id] = inv_reach_walk(ci, f, seen) ? 1 : -1;
        free(seen);
    }
    return ci->reach[f->id] > 0;
}

// The invariants the function being proved may rely on and must keep: those tested at its entry.
#define MAX_INV 12
typedef struct { ClassInv *ci; CStmt *test; } FrameInv;
static FrameInv cur_invs[MAX_INV];
static int cur_ninv;
typedef struct { bool held[MAX_INV]; } InvHeld;

// An entry test whose fate is settled when the whole program has been looked at.
typedef struct { Func *fn; CStmt *test; ClassInv *ci; int left_idx; bool strict; const char *owner; } EntryTest;
static VEC(EntryTest) entry_tests;

static bool prove_quiet(State *st, CExpr *c) {
    Missing save = missing;
    recording_off++;
    bool ok = prove(st, c);
    recording_off--;
    missing = save;
    return ok;
}

// Just before a call (callee NULL: one the prover cannot name): which invariants are shown to hold?
// Where one is not, and the call might come back into the class, the class keeps its entry tests (c).
static InvHeld inv_hold(State *st, Func *callee) {
    InvHeld h;
    memset(&h, 0, sizeof h);
    for (int k = 0; k < cur_ninv; k++) {
        ClassInv *ci = cur_invs[k].ci;
        if (!ci || !ci->sealed) continue;
        h.held[k] = prove_quiet(st, cur_invs[k].test->e);
        if (!h.held[k] && !recording_off && !ci->open && inv_may_reach(ci, callee)) ci->open = true;
    }
    return h;
}
// The call has returned and what it may have changed is forgotten: rule 1.
static void inv_resume(State *st, const InvHeld *h) {
    for (int k = 0; k < cur_ninv; k++) if (h->held[k]) assume(st, cur_invs[k].test->e, true);
}

static bool key_of(CExpr *e, Key *k, bool *heap) {
    switch (e->kind) {
    case CE_VAR:
        for (int i = naliases - 1; i >= 0; i--)
            if (aliases[i].var == e->var) {
                *k = aliases[i].key;
                if (aliases[i].heap) *heap = true;
                return true;
            }
        if (e->var->is_global || e->var->alias) return false;
        k->root = e->var;
        k->nf = 0;
        return true;
    case CE_FIELD:
        if (!key_of(e->a, k, heap) || k->nf >= 3) return false;
        if (e->a->type->kind == TY_CLASS) *heap = true;
        k->f[k->nf++] = e->index;
        return true;
    case CE_TUPLE_GET:
        if (!key_of(e->a, k, heap) || k->nf >= 3) return false;
        k->f[k->nf++] = 1000 + e->index;
        return true;
    case CE_OPT_GET:
        if (!key_of(e->a, k, heap) || k->nf >= 3) return false;
        k->f[k->nf++] = -2;
        return true;
    case CE_UPCAST: case CE_DOWNCAST:
        return key_of(e->a, k, heap);
    default:
        return false;
    }
}

static CVar *place_root_var(CExpr *p, bool *heap) {
    for (;;) {
        switch (p->kind) {
        case CE_VAR: if (p->var->is_global) *heap = true; return p->var;
        case CE_FIELD:
            if (p->a->type->kind == TY_CLASS) *heap = true;
            p = p->a;
            break;
        case CE_INDEX: case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET: case CE_UPCAST: case CE_DOWNCAST:
            p = p->a;
            break;
        default: *heap = true; return NULL;
        }
    }
}

// The value (or length) held at a place that has a key.
static Val ev_loc(State *st, CExpr *e, bool run) {
    Key k;
    bool heap = false;
    Type *t = e->type;
    if (!int_like(t) && !seq_like(t)) return NOVAL;
    if (!key_of(e, &k, &heap)) return natural(e)->cdecl ? fresh_val(st, natural(e)) : NOVAL;     // a global: each read is a new value, but one that meets its type
    Bind *b = bind_find(st, &k);
    if (b) { Val v = { true, b->val }; return v; }
    (void)run;      // naming a value that is not known yet is harmless, and lets later reads agree with this one
    Val v = fresh_val(st, type_strip(t));
    bind_set(st, &k, v.lin, seq_like(t), heap);
    binding_facts(st, &k, heap);
    b = bind_find(st, &k);
    if (b) v.lin = b->val;
    return v;
}

static void set_place(State *st, CExpr *place, Val v);

// ---- what a struct method may change in the struct it is called on
// The parts are those the prover follows: fields and tuple parts up to the first element
// taken. Storing into an element of a list field changes none of them (the length stays).
typedef struct { bool all; int n; Key k[8]; } ThisMods;

static void tm_place(ThisMods *tm, CVar *self, CExpr *p) {
    int path[16], np = 0;
    bool elem = false, object = false;
    for (;;) {
        if (np >= 16) { tm->all = true; return; }
        switch (p->kind) {
        case CE_VAR:
            if (p->var->alias) { tm->all = true; return; }
            if (p->var != self) return;
            if (elem && !object) return;        // an element of a list or map of the struct: none of the parts that are followed
            if (np == 0 || tm->n >= 8) { tm->all = true; return; }
            {
                Key k = { self, 0, {0} };
                for (int i = np - 1; i >= 0 && k.nf < 3; i--) k.f[k.nf++] = path[i];     // a longer path is covered by its start
                tm->k[tm->n++] = k;
            }
            return;
        case CE_FIELD:
            if (p->a->type->kind == TY_CLASS) { np = 0; object = true; }     // inside an object: what holds the object is taken as changed
            else path[np++] = p->index;
            p = p->a;
            break;
        case CE_TUPLE_GET: path[np++] = 1000 + p->index; p = p->a; break;
        case CE_OPT_GET: path[np++] = -2; p = p->a; break;
        case CE_UPCAST: case CE_DOWNCAST: p = p->a; break;
        case CE_INDEX: case CE_MAP_GET: np = 0; elem = true; p = p->a; break;
        default: tm->all = true; return;
        }
    }
}
static void tm_stmts(ThisMods *tm, CVar *self, CStmt **ss, int n);
static void tm_expr(ThisMods *tm, CVar *self, CExpr *e) {
    if (!e || tm->all) return;
    switch (e->kind) {
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_CLOSURE:
        for (int i = 0; i < e->nargs; i++) {
            bool recv = i == 0 && e->fn && e->fn->is_method && e->fn->owner && e->fn->owner->kind == TY_STRUCT && e->nargs > e->fn->nparams && e->fn->mutates_this;
            if ((e->refs && e->refs[i]) || recv) tm_place(tm, self, e->args[i]);
        }
        break;
    case CE_INTR:
        switch ((Intr)e->op) {
        case I_LIST_PUSH: case I_LIST_POP: case I_LIST_INSERT: case I_LIST_REMOVE_AT: case I_LIST_CLEAR:
        case I_MAP_SET: case I_MAP_REMOVE: case I_MAP_CLEAR: case I_SET_ADD: case I_LIST_EXTEND: case I_LIST_UNIQUE:
            tm_place(tm, self, e->args[0]);
            break;
        default: break;
        }
        break;
    case CE_CLOSURE:
        for (int i = 0; i < e->nargs; i++) if (e->refs && e->refs[i]) tm_place(tm, self, e->args[i]);
        break;
    case CE_BLOCK:
        tm_stmts(tm, self, e->stmts, e->nstmts);
        break;
    default: break;
    }
    tm_expr(tm, self, e->a);
    tm_expr(tm, self, e->b);
    tm_expr(tm, self, e->c);
    for (int i = 0; i < e->nargs; i++) tm_expr(tm, self, e->args[i]);
}
static void tm_stmts(ThisMods *tm, CVar *self, CStmt **ss, int n) {
    for (int i = 0; i < n && !tm->all; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_ASSIGN) tm_place(tm, self, s->target);
        if (s->kind == CS_LET && s->var == self) tm->all = true;
        tm_expr(tm, self, s->e);
        tm_expr(tm, self, s->target);
        tm_expr(tm, self, s->msg);
        tm_stmts(tm, self, s->body, s->nbody);
        tm_stmts(tm, self, s->els, s->nels);
        tm_stmts(tm, self, s->step, s->nstep);
    }
}
static ThisMods *this_mods(Func *f) {
    if (!f->this_mods) {
        ThisMods *tm = xalloc(sizeof *tm);
        if (f->state != 2 || !f->this_var) tm->all = true;
        else if (f->mutates_this) tm_stmts(tm, f->this_var, f->body, f->nbody);
        f->this_mods = tm;
    }
    return f->this_mods;
}
// A struct method has run on the struct at `arg`: what is known about the parts it may have changed is dropped.
static void forget_receiver(State *st, CExpr *arg, Func *f) {
    ThisMods *tm = this_mods(f);
    Key rk;
    bool heap = false;
    if (tm->all || !key_of(arg, &rk, &heap) || heap) { set_place(st, arg, NOVAL); return; }
    for (int i = 0; i < tm->n; i++) {
        Key k = rk;
        for (int q = 0; q < tm->k[i].nf && k.nf < 3; q++) k.f[k.nf++] = tm->k[i].f[q];
        forget_under(st, &k);
    }
}

// ---- texts known to hold only ASCII characters

// Every byte of such a text is below 128, so a character starts at each of its positions and no
// slice of it splits one (SPEC 4.3). Known as the number 1 under the text's place with ASCII_F
// added: the entry goes, like any other, whenever the place may change, and a loop keeps it only
// when each pass that starts with it ends with it.
static bool ascii_key(CExpr *x, Key *k, bool *heap) {
    if (!key_of(x, k, heap) || k->nf >= 3) return false;
    k->f[k->nf++] = ASCII_F;
    return true;
}
static bool ascii_bytes(const char *s, int n) {
    for (int i = 0; i < n; i++) if ((unsigned char)s[i] >= 128) return false;
    return true;
}
// Is the text `e` known to be ASCII? Only for an expression that changes nothing it reads.
static bool is_ascii_node(State *st, CExpr *e, int depth);
static bool is_ascii(State *st, CExpr *e) {
    return e && type_strip(e->type)->kind == TY_STRING && !(expr_effects(e) & (EFF_LOCAL | EFF_HEAP)) && is_ascii_node(st, e, 0);
}
static bool is_ascii_node(State *st, CExpr *e, int depth) {
    if (depth > 12) return false;
    switch (e->kind) {
    case CE_STR: return ascii_bytes(e->sval, e->slen);
    case CE_VAR:
        if (e->var->is_global) {
            // a `fixed` global's starting value never changes
            CExpr *g = e->var->ginit;
            return e->var->is_fixed && !e->var->mutated && g && g->kind == CE_STR && ascii_bytes(g->sval, g->slen);
        }
        /* fall through */
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET: {
        Key k;
        bool heap = false;
        if (!ascii_key(e, &k, &heap)) return false;
        Bind *b = bind_find(st, &k);
        return b && ent_ge_c(st, &b->val, 1);
    }
    case CE_INTR:
        return e->op == I_STR_CONCAT && is_ascii_node(st, e->args[0], depth + 1) && is_ascii_node(st, e->args[1], depth + 1);
    case CE_SLICE:
        return is_ascii_node(st, e->a, depth + 1);
    case CE_COND:
        return is_ascii_node(st, e->b, depth + 1) && is_ascii_node(st, e->c, depth + 1);
    case CE_STRBUILD:
        // the text of a whole number (also in hexadecimal, or padded with spaces), of a number
        // with a point, of `true` and `false` is ASCII
        for (int i = 0; i < e->nargs; i++) {
            CExpr *a = e->args[i];
            Type *t = type_strip(a->type);
            if (t->kind == TY_STRING) { if (!is_ascii_node(st, a, depth + 1)) return false; }
            else if (!(type_is_int(t) || type_is_float(t) || t->kind == TY_BOOL)) return false;
        }
        return true;
    default:
        return false;
    }
}
// The place `k` has just been given a text that was known to be ASCII.
static void ascii_set(State *st, const Key *k, bool heap) {
    if (k->nf >= 3) return;
    Key a = *k;
    a.f[a.nf++] = ASCII_F;
    bind_set(st, &a, lin_const(1), false, heap);
}

// ---- keys a map is known to hold

// The local variable whose value a place is part of, through a `for ref` name to what it stands for.
static CVar *place_owner(CExpr *p) {
    bool heap = false;
    CVar *v = place_root_var(p, &heap);
    for (int d = 0; v && v->alias && d < 8; d++) v = place_root_var(v->alias, &heap);
    return v;
}
// A variable of this function that only an assignment, a `ref` or a declaration can change.
static bool mem_local(CVar *v) {
    return v && !v->is_global && !v->alias && !v->is_ref && !v->is_this && !v->par_written && !v->is_field_proxy;
}
// A value with no part that can be changed in place (no list, map or object in it): a variable
// of such a type changes only by being given a new value.
static bool mem_plain(Type *t) {
    t = type_strip(t);
    if (int_like(t) || t->kind == TY_BOOL || t->kind == TY_STRING) return true;
    if (t->kind != TY_TUPLE) return false;
    for (int i = 0; i < t->nargs; i++) if (!mem_plain(t->args[i])) return false;
    return true;
}
// A key written out as a constant: equal constants are equal keys.
static bool mem_lit(CExpr *e) {
    switch (e->kind) {
    case CE_INT: case CE_STR: case CE_BOOL: return true;
    case CE_UNOP: return e->op == OP_NEG && e->a->kind == CE_INT;
    case CE_ENUM: case CE_TUPLE: case CE_LIST: case CE_ARRAY:
        for (int i = 0; i < e->nargs; i++) if (!e->args[i] || !mem_lit(e->args[i])) return false;
        return true;
    default: return false;
    }
}
static bool mem_lit_same(CExpr *a, CExpr *b) {
    if (a->kind != b->kind || type_strip(a->type) != type_strip(b->type) || a->ival != b->ival || a->op != b->op ||
        a->index != b->index || a->nargs != b->nargs) return false;
    if (a->kind == CE_STR && (a->slen != b->slen || memcmp(a->sval, b->sval, (size_t)a->slen) != 0)) return false;
    if (a->kind == CE_UNOP && !mem_lit_same(a->a, b->a)) return false;
    for (int i = 0; i < a->nargs; i++) if (!mem_lit_same(a->args[i], b->args[i])) return false;
    return true;
}
static bool mem_same(const Mem *a, const Mem *b) {
    return a->kind == b->kind && a->heap == b->heap && key_same(&a->map, &b->map) && a->var == b->var &&
           (a->kind != MEM_LIT || mem_lit_same(a->lit, b->lit));
}
// The key `k` as the entries name it: a constant, or a variable of plain type.
static bool mem_desc(CExpr *k, int *kind, CExpr **lit, CVar **var) {
    *lit = NULL;
    *var = NULL;
    if (mem_lit(k)) { *kind = MEM_LIT; *lit = k; return true; }
    if (k->kind == CE_VAR && mem_local(k->var) && mem_plain(k->var->type)) { *kind = MEM_VAR; *var = k->var; return true; }
    return false;
}
#define MEM_MAX 48
// The map at `map` holds this key (or these keys). A map known to hold all of its keys holds them too.
static void mem_add(State *st, const Key *map, bool heap, int kind, CExpr *lit, CVar *var, int depth) {
    Mem x = { *map, heap, kind, lit, var };
    for (int i = 0; i < st->nmem; i++) if (mem_same(&st->mem[i], &x)) return;
    if (st->nmem >= MEM_MAX) return;
    if (st->nmem == st->capmem) {
        int nc = st->capmem ? st->capmem * 2 : 8;
        Mem *nm = xalloc(sizeof(Mem) * (size_t)nc);
        if (st->nmem) memcpy(nm, st->mem, sizeof(Mem) * (size_t)st->nmem);
        st->mem = nm;
        st->capmem = nc;
    }
    st->mem[st->nmem++] = x;
    if (depth >= 3 || heap || map->nf) return;
    int n = st->nmem;
    for (int i = 0; i < n; i++)
        if (st->mem[i].kind == MEM_SUB && st->mem[i].var == map->root) { Mem s = st->mem[i]; mem_add(st, &s.map, s.heap, kind, lit, var, depth + 1); }
}
static bool mem_find(State *st, const Key *map, int kind, CExpr *lit, CVar *var) {
    for (int i = 0; i < st->nmem; i++) {
        Mem *x = &st->mem[i];
        if (x->kind == kind && x->var == var && key_same(&x->map, map) && (kind != MEM_LIT || mem_lit_same(x->lit, lit))) return true;
    }
    return false;
}
// Is the key `k` known to be in the map `m`?
static bool mem_has(State *st, CExpr *m, CExpr *k) {
    Key mk;
    bool heap = false;
    int kind;
    CExpr *lit;
    CVar *var;
    if (st->dead) return true;
    if (!key_of(m, &mk, &heap)) return false;
    if (mem_desc(k, &kind, &lit, &var) && mem_find(st, &mk, kind, lit, var)) return true;
    // an element of a list whose elements are all keys of the map
    return k->kind == CE_INDEX && k->a->kind == CE_VAR && mem_find(st, &mk, MEM_ELEMS, NULL, k->a->var);
}
// The maps that hold every element of the list `e` as a key (only maps that no call can change
// while `e` is worked out, unless `top`): the keys of a map, sorted or reversed, a slice of such a
// list, a variable known to hold one, constants each known to be a key.
typedef struct { Key map; bool heap; } MemMap;
static int mem_lists(State *st, CExpr *e, bool top, MemMap *out, int max) {
    int n = 0;
    switch (e->kind) {
    case CE_VAR:
        for (int i = 0; i < st->nmem && n < max; i++)
            if (st->mem[i].kind == MEM_ELEMS && st->mem[i].var == e->var) out[n++] = (MemMap){ st->mem[i].map, st->mem[i].heap };
        return n;
    case CE_SLICE:
        return mem_lists(st, e->a, top, out, max);
    case CE_CALL: {
        Func *f = e->fn;
        if (!f || !f->module || !f->module->is_lib || e->nargs != 1) return 0;
        if (strcmp(f->name, "sorted") == 0 || strcmp(f->name, "reversed") == 0) return mem_lists(st, e->args[0], false, out, max);
        if (strcmp(f->name, "map_keys") != 0 || e->args[0]->type->kind != TY_MAP) return 0;
        bool heap = false;
        if (!key_of(e->args[0], &out[0].map, &heap) || (heap && !top)) return 0;
        out[0].heap = heap;
        return 1;
    }
    case CE_LIST:
        if (e->nargs == 0 || !mem_lit(e->args[0])) return 0;
        for (int i = 0; i < st->nmem && n < max; i++) {
            Mem *x = &st->mem[i];
            if (x->kind != MEM_LIT || !mem_lit_same(x->lit, e->args[0])) continue;
            bool all = true;
            for (int j = 1; j < e->nargs && all; j++) all = mem_lit(e->args[j]) && mem_find(st, &x->map, MEM_LIT, e->args[j], NULL);
            if (all) out[n++] = (MemMap){ x->map, x->heap };
        }
        return n;
    default:
        return 0;
    }
}
// What a place learns from the value `e` it is about to be given: worked out before the place
// changes (`e` may read it), recorded after (mem_made).
typedef struct { int n; Mem m[MEM_MAX]; } MemNew;
static void mem_plan(State *st, CExpr *e, const Key *k, bool heap, MemNew *out) {
    out->n = 0;
    if (!e) return;
    Type *t = type_strip(e->type);
    CVar *v = (k->nf == 0 && !heap && mem_local(k->root)) ? k->root : NULL;     // a variable that is given the value
    if (e->kind == CE_MAP && t->kind == TY_MAP) {
        // a map written out: its constant keys
        for (int i = 0; i + 1 < e->nargs && out->n < MEM_MAX; i += 2)
            if (mem_lit(e->args[i])) out->m[out->n++] = (Mem){ *k, heap, MEM_LIT, e->args[i], NULL };
        return;
    }
    if (t->kind == TY_MAP && e->kind == CE_VAR) {
        // a copy of another map: it holds what that one is known to hold, and (until either changes) only keys that one holds
        Key from;
        bool fheap = false;
        if (!key_of(e, &from, &fheap)) return;
        for (int i = 0; i < st->nmem && out->n < MEM_MAX; i++) {
            Mem *x = &st->mem[i];
            if (key_same(&x->map, &from) && x->heap == fheap) { out->m[out->n] = *x; out->m[out->n].map = *k; out->m[out->n].heap = heap; out->n++; }
        }
        if (v && out->n < MEM_MAX) out->m[out->n++] = (Mem){ from, fheap, MEM_SUB, NULL, v };
        // and (until that one changes, or this one loses a key) every key that one holds
        if (!fheap && from.nf == 0 && mem_local(from.root) && from.root != k->root && out->n < MEM_MAX)
            out->m[out->n++] = (Mem){ *k, heap, MEM_SUB, NULL, from.root };
        return;
    }
    if (!v) return;
    if (t->kind == TY_LIST) {
        MemMap ms[8];
        int n = mem_lists(st, e, true, ms, 8);
        for (int i = 0; i < n && out->n < MEM_MAX; i++) out->m[out->n++] = (Mem){ ms[i].map, ms[i].heap, MEM_ELEMS, NULL, v };
        return;
    }
    if (!mem_plain(v->type)) return;
    if (e->kind == CE_INTR && e->op == I_MAP_KEY_AT && e->args[0]->type->kind == TY_MAP) {
        // the key in a slot of the map a `for` loop goes through (only slots that hold one are read)
        Key from;
        bool fheap = false;
        if (key_of(e->args[0], &from, &fheap)) out->m[out->n++] = (Mem){ from, fheap, MEM_VAR, NULL, v };
        return;
    }
    if (e->kind == CE_INDEX && e->a->kind == CE_VAR) {
        // an element of a list whose elements are all keys
        for (int i = 0; i < st->nmem && out->n < MEM_MAX; i++)
            if (st->mem[i].kind == MEM_ELEMS && st->mem[i].var == e->a->var) out->m[out->n++] = (Mem){ st->mem[i].map, st->mem[i].heap, MEM_VAR, NULL, v };
        return;
    }
    if (e->kind == CE_VAR) {
        // a copy of a variable known to be a key
        for (int i = 0; i < st->nmem && out->n < MEM_MAX; i++)
            if (st->mem[i].kind == MEM_VAR && st->mem[i].var == e->var) out->m[out->n++] = (Mem){ st->mem[i].map, st->mem[i].heap, MEM_VAR, NULL, v };
    }
}
static void mem_made(State *st, const MemNew *nw) {
    for (int i = 0; i < nw->n; i++) mem_add(st, &nw->m[i].map, nw->m[i].heap, nw->m[i].kind, nw->m[i].lit, nw->m[i].var, 0);
}
// `m[k] = v`, or a change through `m[k]`, has run: the map holds k, and has lost no key.
static void mem_store(State *st, CExpr *m, CExpr *k) {
    Key mk;
    bool heap = false;
    int kind;
    CExpr *lit;
    CVar *var;
    if (m->type->kind == TY_MAP && key_of(m, &mk, &heap) && mem_desc(k, &kind, &lit, &var)) mem_add(st, &mk, heap, kind, lit, var, 0);
}

static void set_place(State *st, CExpr *place, Val v) {
    // the place has just been given a new value (or, for a list, a new length)
    Key k;
    bool heap = false;
    bool has_key = key_of(place, &k, &heap);
    bool through = false;
    mem_var_changed(st, place_owner(place));
    place_root_var(place, &through);
    if (through) clobber_written(st, place);
    // a value written through `m[k]` (an operation on it, `ref m[k]`) is in the map: a missing key
    // gets the empty value first. Not behind an object, which a call may have changed again since.
    if (place->kind == CE_MAP_GET && place->empty && !through) mem_store(st, place->a, place->b);
    if (!has_key) return;
    forget_under(st, &k);
    Type *t = place->type;
    if (!int_like(t) && !seq_like(t)) return;
    if (!v.has) v = fresh_val(st, t);
    bind_set(st, &k, v.lin, seq_like(t), heap);
}

// The values a struct or a class instance was just created with (`Grid{w: 4, h: 3, ...}`),
// kept from the creating expression to the statement that stores it in a variable.
static struct { CExpr *e; Val *vals; } made;

// `place` now holds the value that `e` created: its fields are the values given.
// Sound: these are the values the fields were created with (symbols do not change their
// meaning), and nothing has run between the creation and this store. An entry for a field
// of an object is marked as such, and is dropped like any other when the field may be written.
static void bind_made(State *st, const Key *k, CExpr *e, bool heap) {
    if (!e || made.e != e || k->nf >= 3 || (e->kind != CE_STRUCT && e->kind != CE_NEW)) return;
    TypeInfo *ti = type_info(e->type);
    for (int i = 0; i < e->nargs && i < ti->nfields; i++) {
        Type *ft = ti->fields[i].type;
        if (!made.vals[i].has || (!int_like(ft) && !seq_like(ft))) continue;
        Key fk = *k;
        fk.f[fk.nf++] = i;
        bind_set(st, &fk, made.vals[i].lin, seq_like(ft), heap || e->kind == CE_NEW);
    }
}

// ---- optionals
//
// Whether an optional variable or field holds a value is kept as a number, 1 or 0, under
// the place's key with -3 added; the value it holds, when it is a whole number or a list,
// under the key with -2 added (the key `x!` and a narrowed `x` are read by). Both entries
// are dropped like any other when the place is written or may have been changed.
// The entry for the value says nothing by itself: for an optional that holds none it is a
// name for a value nobody reads.
static struct { CExpr *e; Lin has; Val payload; } optmade;      // the optional the expression `e` just gave

static bool opt_key(CExpr *x, Key *k, bool *heap) {
    if (!x || !x->type || x->type->kind != TY_OPT) return false;
    if (!key_of(x, k, heap) || k->nf >= 3) return false;
    k->f[k->nf++] = -3;
    return true;
}
// "x holds a value" as a number: 1 or 0. With `make`, a place not met before gets a name.
static bool opt_has_lin(State *st, CExpr *x, bool make, Lin *out) {
    if (!x) return false;
    if (x->kind == CE_OPT_WRAP) { *out = lin_const(1); return true; }
    if (x->kind == CE_NONE) { *out = lin_const(0); return true; }
    Key k;
    bool heap = false;
    if (!opt_key(x, &k, &heap)) return false;
    Bind *b = bind_find(st, &k);
    if (b) { *out = b->val; return true; }
    if (!make) return false;
    Lin h = lin_sym(fresh_sym()), one = lin_const(1), zero = lin_const(0);
    add_ge(st, &h, &zero, 0);
    add_ge(st, &one, &h, 0);
    bind_set(st, &k, h, false, heap);
    *out = h;
    return true;
}
// `place` (key `k`) was just given the optional that `e` worked out.
// Sound: `some(v)` holds v; `none` holds nothing; a call's result is the optional the callee's
// `ensures` spoke of; a copy of another variable holds what that one holds. The names used are
// names of values, which do not change, and nothing runs between working `e` out and the store.
static void bind_opt(State *st, const Key *k, CExpr *e, bool heap) {
    if (!e || !e->type || e->type->kind != TY_OPT || k->nf >= 3) return;
    Type *pt = e->type->elem;
    Key hk = *k, pk = *k;
    hk.f[hk.nf++] = -3;
    pk.f[pk.nf++] = -2;
    if (e->kind == CE_NONE) { bind_set(st, &hk, lin_const(0), false, heap); return; }
    if (optmade.e == e) {
        bind_set(st, &hk, optmade.has, false, heap);
        if (optmade.payload.has && (int_like(pt) || seq_like(pt))) bind_set(st, &pk, optmade.payload.lin, seq_like(pt), heap);
        return;
    }
    Key ek;
    bool eheap = false;
    if (key_of(e, &ek, &eheap) && ek.root != k->root && ek.nf < 3) {
        Key ehk = ek, epk = ek;
        ehk.f[ehk.nf++] = -3;
        epk.f[epk.nf++] = -2;
        Bind *b = bind_find(st, &ehk);
        if (b) { Lin v = b->val; bind_set(st, &hk, v, false, heap); }
        b = bind_find(st, &epk);
        if (b && (int_like(pt) || seq_like(pt))) { Lin v = b->val; bool il = b->is_len; bind_set(st, &pk, v, il, heap); }
    }
}

// (d): an object was created by naming its fields. Do the invariants of its class (and of the
// classes it extends) hold for the values given? If that cannot be shown, the class keeps its entry tests.
static void inv_created(State *st, CExpr *e, Val *vs) {
    for (int i = 0; i < class_invs.len; i++) {
        ClassInv *ci = &class_invs.data[i];
        if (!ci->sealed || ci->open || !class_is_subclass(e->type, ci->cls)) continue;
        State sc = st_copy(st);
        CVar *self = ci->ref->this_var;
        TypeInfo *ti = type_info(ci->cls);
        forget_root(&sc, self);
        for (int k = 0; k < ti->nfields && k < e->nargs; k++) {
            Type *ft = ti->fields[k].type;
            if (!vs[k].has || (!int_like(ft) && !seq_like(ft))) continue;
            Key fk = { self, 1, { k } };
            bind_set(&sc, &fk, vs[k].lin, seq_like(ft), true);
        }
        for (int q = 0; q < ci->ninv && !ci->open; q++) if (!prove_quiet(&sc, ci->inv[q])) ci->open = true;
    }
}

// Everything known in `from` about the parts of `arg` is known in `to` about the parts of `param`.
static void copy_fields(State *to, State *from, CExpr *arg, CVar *param) {
    Key ak;
    bool heap = false;
    Type *t = param->type;
    if (!t || (t->kind != TY_STRUCT && t->kind != TY_CLASS && t->kind != TY_TUPLE) || arg->type != t) return;
    if (!key_of(arg, &ak, &heap)) return;
    for (int i = 0; i < from->nenv; i++) {
        Bind *b = &from->env[i];
        if (b->key.nf <= ak.nf || !key_under(&b->key, &ak)) continue;
        Key nk = { param, 0, {0} };
        for (int q = ak.nf; q < b->key.nf; q++) nk.f[nk.nf++] = b->key.f[q];
        bind_set(to, &nk, b->val, b->is_len, b->heap);
    }
}

// The other way round, after the call: what `from` knows about the parts of `param` holds for the parts of `arg`.
static void copy_back(State *to, State *from, CVar *param, CExpr *arg) {
    Key ak;
    bool heap = false;
    Type *t = param->type;
    if (!t || (t->kind != TY_STRUCT && t->kind != TY_CLASS && t->kind != TY_TUPLE)) return;
    if (!key_of(arg, &ak, &heap)) return;
    for (int i = 0; i < from->nenv; i++) {
        Bind *b = &from->env[i];
        if (b->key.root != param || b->key.nf == 0 || ak.nf + b->key.nf > 3) continue;
        Key nk = ak;
        for (int q = 0; q < b->key.nf; q++) nk.f[nk.nf++] = b->key.f[q];
        bind_set(to, &nk, b->val, b->is_len, heap || b->heap || t->kind == TY_CLASS);
    }
}

static bool in_range(State *st, Val v, Type *t) {
    i128 lo, hi;
    if (!v.has || !type_range(t, &lo, &hi)) return false;
    return ent_ge_c(st, &v.lin, lo) && ent_le_c(st, &v.lin, hi);
}

// A method's condition about `this`, as the caller sees it: `this` replaced by the object the
// method is called on. Only for plain conditions over fields; NULL otherwise.
static CExpr *as_caller_sees(CExpr *c, CVar *this_var, CExpr *recv) {
    if (!c) return NULL;
    switch (c->kind) {
    case CE_INT: case CE_BOOL: return c;
    case CE_VAR: return c->var == this_var ? recv : NULL;
    case CE_FIELD: case CE_NOT: case CE_UPCAST: {
        CExpr *a = as_caller_sees(c->a, this_var, recv);
        if (!a) return NULL;
        CExpr *n = xalloc(sizeof *n);
        *n = *c;
        n->a = a;
        return n;
    }
    case CE_CMP: case CE_AND: case CE_OR: case CE_BINOP: {
        CExpr *a = as_caller_sees(c->a, this_var, recv), *b = as_caller_sees(c->b, this_var, recv);
        if (!a || !b || c->checked) return NULL;
        CExpr *n = xalloc(sizeof *n);
        *n = *c;
        n->a = a;
        n->b = b;
        return n;
    }
    default: return NULL;
    }
}
static bool is_plain_place(CExpr *e) {
    while (e->kind == CE_FIELD || e->kind == CE_UPCAST) e = e->a;
    return e->kind == CE_VAR;
}

static Val ev_call(State *st, CExpr *e) {
    Func *f = e->fn;
    int n = e->nargs;
    Val *av = xalloc(sizeof(Val) * (size_t)(n + 1));
    for (int i = 0; i < n; i++) av[i] = ev(st, e->args[i], true);
    bool is_new = f->is_ctor && n == f->nparams;
    int off = (f->is_method && !is_new) ? 1 : 0;
    bool direct = e->kind == CE_CALL || !f->has_overrides;
    Val res = NOVAL;
    Val *post = xalloc(sizeof(Val) * (size_t)(n + 1));     // what each `ref` argument holds afterwards
    if (!recording_off) {
        // what the callee's body was found to need: can this call show it?
        if (!f->prove_done) f->needs_blocked = true;       // the callee has not been looked at yet (it is part of a circle of calls)
        NeedVec *nv = f->needs;
        for (int q = 0; nv && q < nv->len; q++) {
            Need *nd = &nv->data[q];
            for (int g = 0; g < nd->ng && !nd->failed; g++) {
                Lin sub = lin_const(nd->g[g].c);
                bool ok = true;
                for (int t = 0; t < nd->g[g].n && ok; t++) {
                    int pi = -1;
                    for (int k = 0; k < f->nparams; k++) if (f->entry_syms[k] == nd->g[g].sym[t]) pi = k;
                    Lin next;
                    if (pi < 0 || pi + off >= n || !av[pi + off].has || !lin_addmul(&next, &sub, &av[pi + off].lin, nd->g[g].coef[t])) ok = false;
                    else sub = next;
                }
                if (!ok) { nd->failed = true; break; }
                if (Z3_TRY(true, ent_ge_c(st, &sub, 0))) { if (z3_by) nd->z3 = true; z3_by = false; continue; }
                if (cur_fn == f || !lin_on_entry(&sub)) { nd->failed = true; break; }
                // not known here, but it only concerns this function's own parameters: its callers are asked in turn
                Need relay = {0};
                relay.g[0] = sub;
                relay.ng = 1;
                relay.loc = e->loc;
                if (!cur_fn->needs) cur_fn->needs = xalloc(sizeof(NeedVec));
                NeedVec *mine = cur_fn->needs;
                vec_push(*mine, relay);
                NeedDep dep = { cur_fn, mine->len - 1 };
                nv = f->needs;
                nd = &nv->data[q];
                vec_push(nd->deps, dep);
            }
        }
    }
    // a `requires` of a method that is only about the object's fields is shown, and known
    // afterwards, as a condition on the object it is called on
    CExpr **reqs = NULL;
    if (direct && f->nreq && f->this_var && off && is_plain_place(e->args[0])) {
        reqs = xalloc(sizeof(CExpr *) * (size_t)f->nreq);
        recording_off++;
        for (int i = 0; i < f->nreq; i++) {
            reqs[i] = as_caller_sees(f->req[i]->e, f->this_var, e->args[0]);
            if (reqs[i]) ev(st, reqs[i], true);         // the fields it reads get their values here, in the caller
        }
        recording_off--;
    }
    State sc;
    bool have_sc = false, quiet_args = true;
    if (direct && (f->nreq || f->nens)) {
        FactNode *base = st->facts, *dbase = st->diseq;
        CondNode *cbase = st->conds;
        sc = st_copy(st);
        have_sc = true;
        if (f->this_var) forget_root(&sc, f->this_var);
        // What is known about the fields of a struct or object that is passed is known about the
        // parameter's fields on entry: a struct parameter is a copy, an object parameter is the same
        // object. (Only when no argument changes anything while it is worked out: the fields are read
        // here, after all of them.)
        for (int i = 0; i < n; i++) if (expr_effects(e->args[i]) & (EFF_LOCAL | EFF_HEAP | EFF_GLOBAL)) quiet_args = false;
        for (int i = 0; i < f->nparams && i + off < n; i++) {
            Key k = { f->params[i], 0, {0} };
            forget_root(&sc, f->params[i]);
            if (av[i + off].has) bind_set(&sc, &k, av[i + off].lin, seq_like(f->params[i]->type), false);
            if (quiet_args) copy_fields(&sc, st, e->args[i + off], f->params[i]);
        }
        if (off && f->this_var && quiet_args) copy_fields(&sc, st, e->args[0], f->this_var);
        if (f->nreq) {
            bool recorded = !recording_off, by = false;
            recording_off++;
            bool all = true;
            int bad = -1;
            Missing why = {0};
            for (int i = 0; i < f->nreq; i++) {
                CExpr *rc = reqs && reqs[i] ? reqs[i] : f->req[i]->e;
                ev(&sc, rc, true);
                if (!Z3_TRY(recorded, prove(&sc, rc))) {
                    all = false;
                    if (bad < 0) { bad = i; if (plain_cond(rc)) why = missing; }
                } else if (z3_by) by = true;
                assume(&sc, rc, true);       // it holds once the call has returned: proved here, or tested there
            }
            recording_off--;
            if (!recording_off) {
                if (!all) f->caller_unproved = true;
                if (e->req_shown != 2) e->req_shown = all ? 1 : 2;
                missing = why;
                z3_by = by;
                oblige_at(e->loc, all, xfmt("requires of %s", f->name), xfmt("cannot show that the `requires` of `%s` holds here", f->name));
                if (!all && cur_strict) note_at(f->req[bad]->loc, "`%s` requires this", f->name);
            }
        }
        res = fresh_val(&sc, natural(e));
        // `old(e)` in an `ensures` is e as it was on entry. The callee works each one out into a
        // hidden variable before anything else (those statements open its body); here the same
        // expressions are read with the arguments' values, before the call changes anything.
        for (int i = 0; f->nens && i < f->nbody; i++) {
            CStmt *q = f->body[i];
            if (q->kind == CS_CHECK) continue;
            if (q->kind != CS_LET || !q->var->is_tmp || !q->e) break;
            Type *vt = q->var->type;
            Key qk = { q->var, 0, {0} };
            forget_root(&sc, q->var);
            if (!int_like(vt) && !seq_like(vt)) continue;
            recording_off++;
            Val ov = ev(&sc, q->e, false);
            recording_off--;
            if (ov.has) bind_set(&sc, &qk, ov.lin, seq_like(vt), false);
        }
        // `ensures` talks about the values after the call: `ref` parameters get new unknown values first
        for (int i = 0; i < f->nparams && i + off < n; i++) {
            if (!f->params[i]->is_ref) continue;
            Key k = { f->params[i], 0, {0} };
            forget_root(&sc, f->params[i]);
            post[i + off] = fresh_val(&sc, f->params[i]->type);
            if (post[i + off].has) bind_set(&sc, &k, post[i + off].lin, seq_like(f->params[i]->type), false);
        }
        // ... and so do a struct the method was called on, and the fields of objects, if the call may change them
        if (f->this_var && f->owner && f->owner->kind == TY_STRUCT) {
            // (of the struct, only the parts the method may change)
            ThisMods *tm = f->is_ctor ? NULL : this_mods(f);
            if (!tm || tm->all) forget_root(&sc, f->this_var);
            else for (int i = 0; i < tm->n; i++) forget_under(&sc, &tm->k[i]);
        }
        if (call_changes_objects(e)) clobber_heap(&sc);
        if (f->nens && (f->ens_result || f->ret == t_void)) {
            if (f->ens_result) {
                Key rk = { f->ens_result, 0, {0} };
                forget_root(&sc, f->ens_result);
                if (res.has) bind_set(&sc, &rk, res.lin, seq_like(e->type), false);
                if (e->type->kind == TY_OPT) {
                    // an optional result: names for "holds a value" and for the value, so that
                    // what the `ensures` says about them reaches the variable the result is put in
                    CExpr rv = {0};
                    rv.kind = CE_VAR; rv.type = e->type; rv.var = f->ens_result; rv.loc = e->loc;
                    Type *pt = e->type->elem;
                    Lin h;
                    if (opt_has_lin(&sc, &rv, true, &h)) {
                        optmade.e = e;
                        optmade.has = h;
                        optmade.payload = NOVAL;
                        if (int_like(pt) || seq_like(pt)) {
                            Key pk = { f->ens_result, 1, { -2 } };
                            optmade.payload = fresh_val(&sc, pt);
                            if (optmade.payload.has) bind_set(&sc, &pk, optmade.payload.lin, seq_like(pt), false);
                        }
                    }
                }
            }
            recording_off++;
            for (int i = 0; i < f->nens; i++) { ev(&sc, f->ens[i], true); assume(&sc, f->ens[i], true); }
            recording_off--;
        }
        // what was learned that depends on an optional (the new part of the list sits on the caller's)
        for (CondNode *x = sc.conds; x; x = x->next) if (x == cbase) { st->conds = sc.conds; break; }
        if (!cbase && !st->conds) st->conds = sc.conds;
        // carry what was learned over to the caller, oldest first
        Lin tmp[96];
        int nt = 0;
        for (FactNode *x = sc.facts; x && x != base && nt < 96; x = x->next) tmp[nt++] = x->l;
        for (int i = nt - 1; i >= 0; i--) add_fact(st, tmp[i]);
        nt = 0;
        for (FactNode *x = sc.diseq; x && x != dbase && nt < 96; x = x->next) tmp[nt++] = x->l;
        for (int i = nt - 1; i >= 0; i--) add_diseq(st, tmp[i]);
        if (sc.dead) st->dead = true;
    } else {
        if (f->nreq && !recording_off) f->caller_unproved = true;
        res = fresh_val(st, natural(e));
        // the library's min and max, on whole numbers
        if (f->decl && f->module && f->module->is_lib && n == 2 && res.has && av[0].has && av[1].has && int_like(e->type)) {
            bool is_min = strcmp(f->name, "min") == 0, is_max = strcmp(f->name, "max") == 0;
            if (is_min) { add_ge(st, &av[0].lin, &res.lin, 0); add_ge(st, &av[1].lin, &res.lin, 0); }
            else if (is_max) { add_ge(st, &res.lin, &av[0].lin, 0); add_ge(st, &res.lin, &av[1].lin, 0); }
            if (is_min || is_max) {
                // the result is one of the two, so it is no lower than both can be, and no higher
                bool l0, h0, l1, h1;
                i128 lo0, hi0, lo1, hi1;
                const_bounds(st, &av[0].lin, &l0, &lo0, &h0, &hi0);
                const_bounds(st, &av[1].lin, &l1, &lo1, &h1, &hi1);
                Lin c;
                if (l0 && l1) { c = lin_const(lo0 < lo1 ? lo0 : lo1); add_ge(st, &res.lin, &c, 0); }
                if (h0 && h1) { c = lin_const(hi0 > hi1 ? hi0 : hi1); add_ge(st, &c, &res.lin, 0); }
            }
        }
    }
    // what the body was found to give at each of its `return`s
    if (direct && f->prove_done && f->gives && res.has) gives_apply(st, f, av, n, off, &res);
    // what the call may have changed: when every field of an object that it may write is known,
    // only what is known about those fields is forgotten
    InvHeld held = inv_hold(st, f);
    bool clobbered = call_changes_objects(e);
    if (clobbered) {
        if (call_is_direct(e) && !f->heap_any && f->nheap) {
            for (int k = 0; k < f->nheap; k++) forget_field(st, f->heap_cls[k], f->heap_fidx[k]);
        } else clobber_heap(st);
    }
    for (int i = 0; i < n; i++) {
        bool is_ref = e->refs && e->refs[i];
        bool recv = i == 0 && off && f->owner && f->owner->kind == TY_STRUCT && f->mutates_this;
        if (!is_ref && !recv) continue;
        if (recv && !is_ref) { forget_receiver(st, e->args[i], f); continue; }      // only the parts the method may change
        // the library's sorts and `reverse` only change the order of the elements: a list whose
        // elements are all keys of a map stays one (of a map no call can change)
        bool perm = is_ref && f->module && f->module->is_lib && e->args[i]->kind == CE_VAR &&
                    (strcmp(f->name, "list_sort") == 0 || strcmp(f->name, "list_sort_by") == 0 || strcmp(f->name, "list_reverse") == 0);
        MemNew keep;
        keep.n = 0;
        for (int q = 0; perm && q < st->nmem; q++)
            if (st->mem[q].kind == MEM_ELEMS && st->mem[q].var == e->args[i]->var && !st->mem[q].heap) keep.m[keep.n++] = st->mem[q];
        set_place(st, e->args[i], is_ref ? post[i] : NOVAL);
        mem_made(st, &keep);
    }
    // What the `ensures` said about the fields of an object or struct the callee could change
    // (`ensures count == old(count) + 1`) is said about the caller's own name for it. Sound: the
    // values named are the ones the fields hold when the callee returns, and nothing runs between
    // that and here; the entries made for fields of objects are dropped again like any other.
    if (have_sc && f->nens && quiet_args) {
        if (off && f->this_var && (f->owner->kind == TY_CLASS || f->mutates_this)) copy_back(st, &sc, f->this_var, e->args[0]);
        for (int i = 0; i < f->nparams && i + off < n; i++)
            if (f->params[i]->is_ref || (f->params[i]->type && f->params[i]->type->kind == TY_CLASS)) copy_back(st, &sc, f->params[i], e->args[i + off]);
    }
    if (clobbered) inv_resume(st, &held);
    return res;
}

// A pass of a parallel loop must stay inside its own stripe of a list it changes:
// d * w <= i < d * w + w, where d is different in every pass and w is the stripe's width.
static void par_oblige(State *st, CExpr *e, Val i) {
    if (!e->par_check || recording_off) return;
    CExpr dv = {0}, mul = {0};
    dv.kind = CE_VAR; dv.type = t_int; dv.var = e->var; dv.loc = e->loc;
    mul.kind = CE_BINOP; mul.op = OP_MUL; mul.type = t_int; mul.a = &dv; mul.b = e->c; mul.loc = e->loc;
    Val p = ev(st, &mul, true), w = ev(st, e->c, true);
    Lin top;
    bool ok = Z3_TRY(true, i.has && p.has && w.has && ent_ge(st, &i.lin, &p.lin, 0) && lin_addmul(&top, &p.lin, &w.lin, 1) && ent_ge(st, &top, &i.lin, 1));
    e->par_proved = ok;
    cur_total++;
    if (ok) { cur_proved++; if (z3_by) cur_z3++; }
    else error_at(e->loc, "cannot show that each pass of the parallel loop stays in its own part of the %s\nnote: this index must be at least `%s` times the stripe's width, and less than one width more", e->a->type->kind == TY_ARRAY ? "array" : "list", e->var->name);
    z3_by = false;
    missing.set = false;
}

static Val ev_intr(State *st, CExpr *e) {
    CExpr **a = e->args;
    Val v[4] = { NOVAL, NOVAL, NOVAL, NOVAL };
    for (int i = 0; i < e->nargs && i < 4; i++) v[i] = ev(st, a[i], true);
    Val r = NOVAL;
    Lin one = lin_const(1);
    switch ((Intr)e->op) {
    case I_STREAM_NEXT: {
        // runs a piece of some generator's body
        InvHeld held = inv_hold(st, NULL);
        clobber_heap(st);
        inv_resume(st, &held);
        return fresh_val(st, e->type);
    }
    case I_PAR_FOR: case I_PAR_RUN: {
        InvHeld held = inv_hold(st, NULL);
        clobber_heap(st);
        inv_resume(st, &held);
        return NOVAL;
    }
    case I_FOREIGN:
        return fresh_val(st, e->type);
    case I_LIST_EXTEND:
        if (v[0].has && v[1].has && lin_addmul(&r.lin, &v[0].lin, &v[1].lin, 1)) r.has = true;
        set_place(st, a[0], r);
        return NOVAL;
    case I_LIST_UNIQUE:
        return NOVAL;
    case I_PAR_CHUNKS:
        r.has = true;
        r.lin = lin_sym(fresh_sym());
        add_fact(st, r.lin);
        return r;
    case I_LEN:
        if (v[0].has && seq_like(a[0]->type)) return v[0];
        r.has = true;
        r.lin = lin_sym(fresh_sym());
        add_fact(st, r.lin);
        return r;
    case I_LIST_PUSH:
        if (v[0].has && lin_addmul(&r.lin, &v[0].lin, &one, 1)) r.has = true;
        set_place(st, a[0], r);
        return NOVAL;
    case I_LIST_POP: {
        bool ok = Z3_TRY(!recording_off, v[0].has && ent_ge_c(st, &v[0].lin, 1));
        oblige(e, ok, "empty list", "cannot show that the list is not empty");
        if (v[0].has && lin_addmul(&r.lin, &v[0].lin, &one, -1)) r.has = true;
        set_place(st, a[0], r);
        return fresh_val(st, e->type);
    }
    case I_LIST_INSERT: {
        bool ok = Z3_TRY(!recording_off, v[0].has && v[1].has && ent_ge_c(st, &v[1].lin, 0) && ent_ge(st, &v[0].lin, &v[1].lin, 0));
        oblige(e, ok, "index", "cannot show that the position is inside the list");
        if (v[0].has && lin_addmul(&r.lin, &v[0].lin, &one, 1)) r.has = true;
        set_place(st, a[0], r);
        return NOVAL;
    }
    case I_LIST_REMOVE_AT: {
        bool ok = Z3_TRY(!recording_off, v[0].has && v[1].has && ent_ge_c(st, &v[1].lin, 0) && ent_ge(st, &v[0].lin, &v[1].lin, 1));
        oblige(e, ok, "index", "cannot show that the position is inside the list");
        if (v[0].has && lin_addmul(&r.lin, &v[0].lin, &one, -1)) r.has = true;
        set_place(st, a[0], r);
        return fresh_val(st, e->type);
    }
    case I_LIST_CLEAR:
        r.has = true;
        r.lin = lin_const(0);
        set_place(st, a[0], r);
        return NOVAL;
    case I_LIST_CONCAT: case I_STR_CONCAT:
        if (v[0].has && v[1].has && lin_addmul(&r.lin, &v[0].lin, &v[1].lin, 1)) { r.has = true; return r; }
        return fresh_val(st, e->type);
    case I_LIST_REPEAT: {
        bool ok = Z3_TRY(!recording_off, v[1].has && ent_ge_c(st, &v[1].lin, 0));
        oblige(e, ok, "repeat count", "cannot show that the repeat count is not negative");
        if (v[0].has && v[1].has) {
            if (v[0].lin.n == 0 && lin_scale(&r.lin, &v[1].lin, v[0].lin.c)) { r.has = true; return r; }
            if (v[1].lin.n == 0 && lin_scale(&r.lin, &v[0].lin, v[1].lin.c)) { r.has = true; return r; }
        }
        return fresh_val(st, e->type);
    }
    case I_STR_FROM_BYTES: case I_STR_BYTES:
        if (v[0].has) return v[0];
        return fresh_val(st, e->type);
    case I_STR_CHARLEN:
        r = fresh_val(st, t_int);
        { Lin lo = r.lin; lo.c -= 1; add_fact(st, lo); Lin hi; lin_scale(&hi, &r.lin, -1); hi.c += 4; add_fact(st, hi); }
        return r;
    case I_MAP_SET: case I_SET_ADD:
        // a key is added: as for `m[k] = v`
        mem_var_changed(st, place_owner(a[0]));
        if (e->op == I_MAP_SET) mem_store(st, a[0], a[1]);
        return NOVAL;
    case I_MAP_REMOVE: case I_MAP_CLEAR:
        set_place(st, a[0], NOVAL);
        return NOVAL;
    case I_MAP_CAP:
        r = fresh_val(st, t_int);
        add_fact(st, r.lin);
        return r;
    case I_ABS: {
        Type *t = e->type;
        if (!type_is_int(t)) return NOVAL;
        i128 lo, hi;
        type_range(t, &lo, &hi);
        bool ok = Z3_TRY(!recording_off, !type_is_signed(t) || (v[0].has && ent_ge_c(st, &v[0].lin, lo + 1)));
        oblige(e, ok, "overflow", "cannot show that this does not overflow");
        r = fresh_val(st, t);
        add_fact(st, r.lin);
        if (v[0].has) { add_ge(st, &r.lin, &v[0].lin, 0); Lin m; if (lin_scale(&m, &v[0].lin, -1)) add_ge(st, &r.lin, &m, 0); }
        return r;
    }
    case I_EXIT:
        st->dead = true;
        return NOVAL;
    default:
        return fresh_val(st, e->type);
    }
}

static Val ev_binop(State *st, CExpr *e) {
    Val a = ev(st, e->a, true), b = ev(st, e->b, true);
    Type *t = e->type;
    if (!type_is_int(t)) return NOVAL;
    i128 lo, hi;
    type_range(t, &lo, &hi);
    Val r = NOVAL;
    switch (e->op) {
    case OP_ADD: case OP_SUB: case OP_MUL: {
        if (e->wrapping) return fresh_val(st, t);
        if (a.has && b.has) {
            if (e->op == OP_ADD) r.has = lin_addmul(&r.lin, &a.lin, &b.lin, 1);
            else if (e->op == OP_SUB) r.has = lin_addmul(&r.lin, &a.lin, &b.lin, -1);
            else if (a.lin.n == 0) r.has = lin_scale(&r.lin, &b.lin, a.lin.c);
            else if (b.lin.n == 0) r.has = lin_scale(&r.lin, &a.lin, b.lin.c);
            else r = product(st, &a.lin, &b.lin);
        }
        if (e->checked) {
            bool ok = false;
            Z3_REPEAT(!recording_off, ok) {
                ok = r.has && ent_ge_c(st, &r.lin, lo) && ent_le_c(st, &r.lin, hi);
                if (!ok && !z3_arm && e->op == OP_MUL && t->kind == TY_INT && a.has && b.has) {
                    // two factors that each stay within 31 bits cannot overflow 64
                    i128 lim = (i128)1 << 31;
                    ok = ent_ge_c(st, &a.lin, -lim) && ent_le_c(st, &a.lin, lim) && ent_ge_c(st, &b.lin, -lim) && ent_le_c(st, &b.lin, lim);
                }
            }
            bool by = z3_by;
            Need nd = {0};
            if (!ok && r.has) {
                // perhaps the callers can show that the result stays in range
                Lin lo_l = lin_const(lo), hi_l = lin_const(hi);
                if (!(ge_or_need(st, &r.lin, &lo_l, 0, &nd) && ge_or_need(st, &hi_l, &r.lin, 0, &nd))) nd.ng = 0;
            }
            z3_by = by;
            if (nd.ng) oblige_needing(e, &nd, "overflow", "cannot show that this calculation does not overflow");
            else oblige(e, ok, "overflow", "cannot show that this calculation does not overflow");
            // The result fits its type from here on: that was either proved (here, or by every
            // caller), or it is tested right here and the program stops if it does not hold.
            // (Not for `+%`: that one wraps around, and never gets here.) What Z3 showed is
            // written down too, so that what follows need not ask it again.
            if ((!ok || by) && r.has && r.lin.n > 0) {
                Lin up;
                Lin dn = r.lin; dn.c -= lo;
                if (dn.c >= -KMAX && dn.c <= KMAX) add_fact(st, dn);
                if (lin_scale(&up, &r.lin, -1)) { up.c += hi; if (up.c >= -KMAX && up.c <= KMAX) add_fact(st, up); }
            }
        }
        if (r.has) return r;
        r = fresh_val(st, t);
        if (e->op == OP_MUL && a.has && b.has && ent_ge_c(st, &a.lin, 0) && ent_ge_c(st, &b.lin, 0)) add_fact(st, r.lin);
        return r;
    }
    case OP_DIV: case OP_MOD: {
        bool safe = false;
        Z3_REPEAT(e->checked && !recording_off, safe) {
            bool nonzero = b.has && prove_ne0(st, &b.lin);
            safe = false;
            if (nonzero) {
                if (!type_is_signed(t)) safe = true;
                else if (b.lin.n == 0) safe = b.lin.c != -1 || (a.has && ent_ge_c(st, &a.lin, lo + 1));
                else safe = ent_ge_c(st, &b.lin, 1) || ent_le_c(st, &b.lin, -2) || (a.has && ent_ge_c(st, &a.lin, lo + 1));
            }
        }
        if (e->checked) oblige(e, safe, "division", "cannot show that the divisor is not zero");
        r = fresh_val(st, t);
        if (!a.has || !b.has) return r;
        bool a_nonneg = ent_ge_c(st, &a.lin, 0);
        bool b_pos = ent_ge_c(st, &b.lin, 1);
        if (e->op == OP_DIV) {
            if (a_nonneg && b_pos) {
                add_fact(st, r.lin);
                add_ge(st, &a.lin, &r.lin, 0);
                if (b.lin.n == 0) {
                    // c*q <= a <= c*q + c - 1
                    Lin cq;
                    if (lin_scale(&cq, &r.lin, b.lin.c)) { add_ge(st, &a.lin, &cq, 0); Lin up = cq; up.c += b.lin.c - 1; add_ge(st, &up, &a.lin, 0); }
                }
            }
        } else {
            if (b_pos) {
                if (a_nonneg) { add_fact(st, r.lin); add_ge(st, &a.lin, &r.lin, 0); }
                add_ge(st, &b.lin, &r.lin, 1);              // r <= b - 1
                Lin nb;
                if (lin_scale(&nb, &b.lin, -1)) add_ge(st, &r.lin, &nb, 1);   // r >= -(b - 1)
            }
        }
        return r;
    }
    case OP_SHL: case OP_SHR: {
        bool ok = Z3_TRY(e->checked && !recording_off, b.has && ent_ge_c(st, &b.lin, 0) && ent_le_c(st, &b.lin, type_bits(t) - 1));
        if (e->checked) oblige(e, ok, "shift", "cannot show that the shift amount is in range");
        r = fresh_val(st, t);
        if (e->op == OP_SHR && a.has && ent_ge_c(st, &a.lin, 0)) { add_fact(st, r.lin); add_ge(st, &a.lin, &r.lin, 0); }
        return r;
    }
    case OP_BAND: {
        r = fresh_val(st, t);
        bool an = a.has && ent_ge_c(st, &a.lin, 0), bn = b.has && ent_ge_c(st, &b.lin, 0);
        if (an || bn) add_fact(st, r.lin);
        if (an) add_ge(st, &a.lin, &r.lin, 0);
        if (bn) add_ge(st, &b.lin, &r.lin, 0);
        return r;
    }
    default: {
        r = fresh_val(st, t);
        if (a.has && b.has && ent_ge_c(st, &a.lin, 0) && ent_ge_c(st, &b.lin, 0)) add_fact(st, r.lin);
        return r;
    }
    }
}

static Val ev_node(State *st, CExpr *e, bool run);

static Val ev(State *st, CExpr *e, bool run) {
    Z3_QUIET_BEGIN
    Val v = ev_node(st, e, run);
    Z3_QUIET_END
    missing.set = false;
    return v;
}

// The value of a `fixed` global, when its starting value is a constant: `fixed int width = 80`,
// `fixed int cells = width * height`, and the length of `fixed string digits = "0123456789"`.
// Sound because a `fixed` global never changes, and a global's starting value may use only
// literals, operators and earlier globals (the checker refuses calls there): no function
// runs before every global has its value, so every read anywhere sees this value.
static bool global_const(CExpr *e, i128 *out, int depth) {
    i128 a, b, lo, hi;
    if (!e || depth > 16) return false;
    switch (e->kind) {
    case CE_INT:
        if (!int_like(e->type)) return false;
        *out = e->type->kind == TY_U64 ? (i128)(uint64_t)e->ival : (i128)e->ival;
        return true;
    case CE_VAR:
        if (!e->var->is_global || !e->var->is_fixed || e->var->mutated || !int_like(e->var->type)) return false;
        return global_const(e->var->ginit, out, depth + 1);
    case CE_CONV:
        if (!int_like(e->type) || !int_like(e->a->type) || !global_const(e->a, &a, depth + 1)) return false;
        if (!type_range(e->type, &lo, &hi) || a < lo || a > hi) return false;       // (that start-up would stop)
        *out = a;
        return true;
    case CE_UNOP:
        if (e->op != OP_NEG || !type_is_int(e->type) || !global_const(e->a, &a, depth + 1)) return false;
        if (!type_range(e->type, &lo, &hi) || -a < lo || -a > hi) return false;
        *out = -a;
        return true;
    case CE_BINOP:
        if (e->wrapping || !type_is_int(e->type) || (e->op != OP_ADD && e->op != OP_SUB && e->op != OP_MUL)) return false;
        if (!global_const(e->a, &a, depth + 1) || !global_const(e->b, &b, depth + 1)) return false;
        a = e->op == OP_ADD ? a + b : e->op == OP_SUB ? a - b : a * b;      // each side fits 64 bits, so this fits 128
        if (!type_range(e->type, &lo, &hi) || a < lo || a > hi) return false;
        *out = a;
        return true;
    default:
        return false;
    }
}
static Val global_val(CVar *v) {
    Val r = NOVAL;
    i128 c;
    if (!v->is_global || !v->is_fixed || v->mutated || !v->ginit) return r;
    if (int_like(v->type)) {
        CExpr self = {0};
        self.kind = CE_VAR; self.var = v; self.type = v->type;
        if (global_const(&self, &c, 0)) { r.has = true; r.lin = lin_const(c); }
    } else if (seq_like(v->type)) {
        CExpr *g = v->ginit;
        if (g->kind == CE_STR && g->type == v->type) { r.has = true; r.lin = lin_const(g->slen); }
        else if (g->kind == CE_LIST && g->type == v->type) { r.has = true; r.lin = lin_const(g->nargs); }
    }
    return r;
}

static Val ev_node(State *st, CExpr *e, bool run) {
    if (!e) return NOVAL;
    Type *t = natural(e);
    switch (e->kind) {
    case CE_INT:
        if (int_like(t)) { Val v = { true, lin_const(t->kind == TY_U64 ? (i128)(uint64_t)e->ival : (i128)e->ival) }; return v; }
        return NOVAL;
    case CE_STR: { Val v = { true, lin_const(e->slen) }; return v; }
    case CE_FLOAT: case CE_BOOL: case CE_NONE: return NOVAL;
    case CE_VAR: {
        if (e->var->is_global) {
            Val g = global_val(e->var);
            // a fixed global whose starting value is a number written in the program is that number
            // everywhere: globals get their values before any function runs, and this one never changes
            int64_t k;
            if (!g.has && e->var->is_fixed && int_like(t) && core_const_int(e, &k)) { Val v = { true, lin_const(k) }; return v; }
            return g;
        }
        return ev_loc(st, e, run);
    }
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET: case CE_UPCAST: case CE_DOWNCAST: {
        Key k;
        bool heap = false;
        if (key_of(e, &k, &heap)) return ev_loc(st, e, run);
        if (!run) return NOVAL;
        ev(st, e->a, true);
        return fresh_val(st, t);
    }
    case CE_INTR:
        if (!run) {
            if (e->op == I_LEN && seq_like(e->args[0]->type)) return ev(st, e->args[0], false);
            return NOVAL;
        }
        return ev_intr(st, e);
    case CE_INDEX:
        if (run) break;
        if (elem_over.on && e->a->kind == CE_VAR && e->a->var == elem_over.list) {
            Val i = ev(st, e->b, false);
            if (i.has && lin_same(&i.lin, &elem_over.idx)) return elem_over.val;
        }
        return NOVAL;
    case CE_BINOP:
        if (!run) {
            if (!type_is_int(t) || e->wrapping) return NOVAL;
            Val a = ev(st, e->a, false), b = ev(st, e->b, false), r = NOVAL;
            if (!a.has || !b.has) return NOVAL;
            if (e->op == OP_ADD) r.has = lin_addmul(&r.lin, &a.lin, &b.lin, 1);
            else if (e->op == OP_SUB) r.has = lin_addmul(&r.lin, &a.lin, &b.lin, -1);
            else if (e->op == OP_MUL && a.lin.n == 0) r.has = lin_scale(&r.lin, &b.lin, a.lin.c);
            else if (e->op == OP_MUL && b.lin.n == 0) r.has = lin_scale(&r.lin, &a.lin, b.lin.c);
            else if (e->op == OP_MUL) r = product(st, &a.lin, &b.lin);
            return r;
        }
        return ev_binop(st, e);
    case CE_CONV: {
        Val v = ev(st, e->a, run);
        Type *from = e->a->type;
        if (!int_like(t)) return NOVAL;
        if (!int_like(from)) return run ? fresh_val(st, t) : NOVAL;
        if (!run) return v;
        if (e->checked) oblige(e, Z3_TRY(!recording_off, in_range(st, v, t)), "conversion", xfmt("cannot show that the value fits in `%s`", type_str(t)));
        if (v.has) return v;
        return fresh_val(st, t);
    }
    case CE_BLOCK:
        if (e->index && e->nargs == 3) {
            // a quantifier: look at its condition once, for an i about which only the range is known
            if (!run) return NOVAL;
            ev(st, e->args[0], true);
            ev(st, e->args[1], true);
            State in = st_copy(st);
            quant_enter(&in, e);
            ev(&in, e->args[2], true);
            return NOVAL;
        }
        if (!run) return ev(st, e->a, false);
        ex_stmts(st, e->stmts, e->nstmts, NULL);
        return ev(st, e->a, true);
    default:
        break;
    }
    if (!run) return NOVAL;
    switch (e->kind) {
    case CE_ENUM_GET:
        ev(st, e->a, true);
        return fresh_val(st, t);
    case CE_INDEX: {
        Val l = ev(st, e->a, true), i = ev(st, e->b, true);
        if (e->a->type->kind == TY_ARRAY) { l.has = true; l.lin = lin_const(e->a->type->alen); }     // its length is in its type
        if (e->checked) {
            bool ok = false;
            Need nd = {0};
            Lin zero = lin_const(0);
            Z3_REPEAT(!recording_off, ok) {
                ok = false;
                nd = (Need){0};
                if (l.has && i.has) {
                    if (e->index2) ok = ent_ge(st, &l.lin, &i.lin, 0);
                    else ok = ge_or_need(st, &i.lin, &zero, 0, &nd) && ge_or_need(st, &l.lin, &i.lin, 1, &nd);
                }
            }
            const char *detail = e->a->type->kind == TY_STRING ? "cannot show that the index is inside the string" :
                                 e->a->type->kind == TY_ARRAY ? "cannot show that the index is inside the array" : "cannot show that the index is inside the list";
            if (ok && nd.ng) oblige_needing(e, &nd, "index", detail);
            else oblige(e, ok, "index", detail);
        }
        par_oblige(st, e, i);
        Val r = fresh_val(st, t);
        if (st->quants && e->a->kind == CE_VAR && i.has) quant_learn(st, e->a->var, i.lin, r);
        return r;
    }
    case CE_MAP_GET:
        ev(st, e->a, true);
        ev(st, e->b, true);
        // a change through `m[k]` adds a missing key (SPEC 4.5): only a read needs the key
        if (e->checked && !e->empty) oblige(e, e->a->type->kind == TY_MAP && mem_has(st, e->a, e->b), "map key", "cannot show that the key is in the map");
        return fresh_val(st, t);
    case CE_UNOP: {
        Val a = ev(st, e->a, true);
        if (!type_is_int(t) || e->op != OP_NEG) return type_is_int(t) ? fresh_val(st, t) : NOVAL;
        i128 lo, hi;
        type_range(t, &lo, &hi);
        if (e->checked) oblige(e, Z3_TRY(!recording_off, a.has && ent_ge_c(st, &a.lin, lo + 1)), "overflow", "cannot show that negating this does not overflow");
        Val r = NOVAL;
        if (a.has && lin_scale(&r.lin, &a.lin, -1)) { r.has = true; return r; }
        return fresh_val(st, t);
    }
    case CE_CMP: {
        ev(st, e->a, true);
        ev(st, e->b, true);
        // An ordering comparison of lists or tuples that hold a type with its own order runs
        // that type's `less` method. Those are calls like any other: what is known about
        // objects is dropped when one may change an object, and a class invariant that is
        // not shown to hold here cannot be relied on by a method the call comes back into.
        FuncVec fs = {0};
        cmp_calls(e, &fs);
        for (int i = 0; i < fs.len; i++) {
            Func *f = fs.data[i];
            InvHeld held = inv_hold(st, f);
            if (!effects_known || (f->effects & EFF_HEAP)) { clobber_heap(st); inv_resume(st, &held); }
        }
        return NOVAL;
    }
    case CE_NOT:
        ev(st, e->a, true);
        return NOVAL;
    case CE_AND: case CE_OR: {
        ev(st, e->a, true);
        State rhs = st_copy(st);
        assume(&rhs, e->a, e->kind == CE_AND);
        ev(&rhs, e->b, true);
        State skip = st_copy(st);
        assume(&skip, e->a, e->kind != CE_AND);
        join(st, &skip, &rhs);
        return NOVAL;
    }
    case CE_COND: {
        ev(st, e->a, true);
        State s1 = st_copy(st), s2 = st_copy(st);
        assume(&s1, e->a, true);
        assume(&s2, e->a, false);
        Val v1 = ev(&s1, e->b, true), v2 = ev(&s2, e->c, true);
        // route the two results through a scratch binding so that the join relates them
        static CVar scratch;
        Key k = { &scratch, 0, {0} };
        bool track = (int_like(t) || seq_like(t)) && v1.has && v2.has;
        if (track) { bind_set(&s1, &k, v1.lin, seq_like(t), false); bind_set(&s2, &k, v2.lin, seq_like(t), false); }
        join(st, &s1, &s2);
        Val r = NOVAL;
        if (track) {
            Bind *b = bind_find(st, &k);
            if (b) { r.has = true; r.lin = b->val; }
            forget_root(st, &scratch);
        }
        if (!r.has) r = fresh_val(st, t);
        return r;
    }
    case CE_CALL: case CE_CALL_VIRT:
        return ev_call(st, e);
    case CE_CALL_CLOSURE:
        if (e->kind == CE_CALL_CLOSURE) ev(st, e->a, true);
        for (int i = 0; i < e->nargs; i++) ev(st, e->args[i], true);
        {
            InvHeld held = inv_hold(st, NULL);
            clobber_heap(st);
            for (int i = 0; i < e->nargs; i++) if (e->refs && e->refs[i]) set_place(st, e->args[i], NOVAL);
            inv_resume(st, &held);
        }
        return fresh_val(st, t);
    case CE_LIST: {
        for (int i = 0; i < e->nargs; i++) ev(st, e->args[i], true);
        Val v = { true, lin_const(e->nargs) };
        return v;
    }
    case CE_CLOSURE:
        for (int i = 0; i < e->nargs; i++) {
            if (e->refs && e->refs[i]) {
                // a parallel task reaches this variable in place and may change it
                if (e->args[i]->kind == CE_VAR) forget_root(st, e->args[i]->var);
                set_place(st, e->args[i], NOVAL);
            } else ev(st, e->args[i], true);
        }
        return fresh_val(st, t);
    case CE_STRUCT: case CE_NEW: {
        Val *vs = xalloc(sizeof(Val) * (size_t)(e->nargs + 1));
        for (int i = 0; i < e->nargs; i++) vs[i] = e->args[i] ? ev(st, e->args[i], true) : NOVAL;
        made.e = e;
        made.vals = vs;
        if (e->kind == CE_NEW && !recording_off && !st->dead) inv_created(st, e, vs);
        return fresh_val(st, t);
    }
    case CE_MAP: case CE_SET: case CE_TUPLE: case CE_ENUM: case CE_STRBUILD: case CE_ARRAY:
        for (int i = 0; i < e->nargs; i++) ev(st, e->args[i], true);
        return fresh_val(st, t);
    case CE_FUNCREF:
        e->fn->unknown_callers = true;
        return NOVAL;
    case CE_OPT_WRAP: {
        Val a = ev(st, e->a, true);
        optmade.e = e;
        optmade.has = lin_const(1);
        optmade.payload = a;
        return NOVAL;
    }
    case CE_OPT_HAS: case CE_ENUM_TAG: case CE_IS:
        ev(st, e->a, true);
        return NOVAL;
    case CE_RANGE:
        ev(st, e->a, true);
        ev(st, e->b, true);
        return NOVAL;
    case CE_SLICE: {
        Val l = ev(st, e->a, true);
        Val lo = e->b ? ev(st, e->b, true) : (Val){ true, lin_const(0) };
        Val hi = e->c ? ev(st, e->c, true) : l;
        bool ok = Z3_TRY(e->checked && !recording_off,
                         l.has && lo.has && hi.has && ent_ge_c(st, &lo.lin, 0) && ent_ge(st, &hi.lin, &lo.lin, 0) && ent_ge(st, &l.lin, &hi.lin, 0));
        if (e->checked) {
            // a string slice must also fall between characters: it does in a text of ASCII characters
            // (the text is read before the bounds are worked out, so they must change nothing)
            if (e->a->type->kind == TY_STRING) {
                bool quiet = !((expr_effects(e->b) | expr_effects(e->c)) & (EFF_LOCAL | EFF_HEAP));
                oblige(e, ok && quiet && is_ascii(st, e->a), "slice", "cannot show that the slice falls between characters");
            }
            else oblige(e, ok, "slice", "cannot show that the slice is inside the list");
        }
        Val r = NOVAL;
        if (lo.has && hi.has && lin_addmul(&r.lin, &hi.lin, &lo.lin, -1)) { r.has = true; return r; }
        return fresh_val(st, t);
    }
    default:
        return fresh_val(st, t);
    }
}

// ---------------------------------------------------------------- conditions as facts, and proving conditions

static int negate_op(int op) {
    switch (op) {
    case OP_EQ: return OP_NE;
    case OP_NE: return OP_EQ;
    case OP_LT: return OP_GE;
    case OP_LE: return OP_GT;
    case OP_GT: return OP_LE;
    default: return OP_LT;
    }
}

static bool cmp_terms(State *st, CExpr *c, Lin *d) {
    if (!int_like(c->a->type) || !int_like(c->b->type)) return false;
    Val a = ev(st, c->a, false), b = ev(st, c->b, false);
    if (!a.has || !b.has) return false;
    return lin_addmul(d, &a.lin, &b.lin, -1);
}

// Conditions are read a second time when they are assumed or proved, after having been
// worked out once (with their effects). That second reading is only right if the
// condition changed nothing it reads: no variable, list or object.
static bool rereadable(CExpr *c) { return (expr_effects(c) & (EFF_LOCAL | EFF_HEAP)) == 0; }

static bool prove_not_quiet(State *st, CExpr *c);
// `Index(x)`'s test: the condition of the type, for the value its argument holds.
static bool cond_call_apply(State *st, CExpr *c, int act) {
    Func *f = cond_call(c);
    Key k;
    bool heap = false;
    if (key_of(c->args[0], &k, &heap)) return cond_apply(st, f, f->cond_of, &k, heap, NOVAL, act);
    return cond_apply(st, f, f->cond_of, NULL, false, ev(st, c->args[0], false), act);
}

static void assume_node(State *st, CExpr *c, bool truth);
static void assume(State *st, CExpr *c, bool truth) {
    Z3_QUIET_BEGIN
    assume_node(st, c, truth);
    Z3_QUIET_END
}
static void assume_node(State *st, CExpr *c, bool truth) {
    if (c && !rereadable(c)) return;
    if (!c || st->dead) return;
    if (cond_call(c)) { cond_call_apply(st, c, truth ? CA_ASSUME : CA_ASSUME_FALSE); return; }
    switch (c->kind) {
    case CE_BOOL:
        if ((c->ival != 0) != truth) st->dead = true;
        return;
    case CE_NOT: assume(st, c->a, !truth); return;
    case CE_AND:
        if (truth) { assume(st, c->a, true); assume(st, c->b, true); }
        return;
    case CE_OR: {
        if (!truth) { assume(st, c->a, false); assume(st, c->b, false); return; }
        // `a || b` holds. If one side is known to be false, the other holds.
        if (prove_not_quiet(st, c->a)) { assume(st, c->b, true); return; }
        if (prove_not_quiet(st, c->b)) { assume(st, c->a, true); return; }
        // `x == none || b`: b holds once x is known to hold a value (and `x != none || b` the other
        // way round). What b says is worked out now, on a copy that takes a to be false, and kept
        // with its condition. Sound: each fact kept follows from what is known here and "a is
        // false"; it is used only after that same condition has been learned of the same value.
        CExpr *g = c->a;
        bool when_has = false;
        if (g->kind == CE_NOT) { g = g->a; when_has = true; }
        Lin h;
        if (g->kind != CE_OPT_HAS || !opt_has_lin(st, g->a, true, &h) || h.n != 1 || h.coef[0] != 1 || h.c != 0) return;
        State t = st_copy(st);
        assume(&t, c->a, false);
        FactNode *mark = t.facts;
        assume(&t, c->b, true);
        if (t.dead) return;
        int n = 0;
        for (FactNode *x = t.facts; x && x != mark && n < 16; x = x->next, n++) {
            CondNode *cn = xalloc(sizeof *cn);
            cn->sym = h.sym[0];
            cn->when_has = when_has;
            cn->l = x->l;
            cn->next = st->conds;
            st->conds = cn;
        }
        return;
    }
    case CE_OPT_HAS: {
        Lin h;
        if (!opt_has_lin(st, c->a, true, &h)) return;
        Lin m;
        if (truth) { h.c -= 1; add_fact(st, h); h.c += 1; }
        else if (lin_scale(&m, &h, -1)) add_fact(st, m);
        // what was waiting for this
        if (h.n == 1 && h.coef[0] == 1 && h.c == 0)
            for (CondNode *x = st->conds; x; x = x->next) if (x->sym == h.sym[0] && x->when_has == truth) add_fact(st, x->l);
        return;
    }
    case CE_INTR:
        // `k in m`, `m.contains(k)`
        if (c->op == I_MAP_HAS && truth) mem_store(st, c->args[0], c->args[1]);
        return;
    case CE_BLOCK:
        if (c->index == QUANT_ALL && truth && c->nargs == 3) { quant_known(st, c); return; }
        if (c->index == QUANT_ALL || c->index == QUANT_ANY) return;
        if (c->index == PAT_BIND && truth) ex_stmts(st, c->stmts, c->nstmts, NULL);     // the names of `x is P` hold their parts
        assume(st, c->a, truth);
        return;
    case CE_CMP: {
        Lin d, m;
        if (!cmp_terms(st, c, &d) || !lin_scale(&m, &d, -1)) return;
        int op = truth ? c->op : negate_op(c->op);
        switch (op) {
        case OP_EQ: add_fact(st, d); add_fact(st, m); break;
        case OP_NE: add_diseq(st, d); break;
        case OP_LT: m.c -= 1; add_fact(st, m); break;
        case OP_LE: add_fact(st, m); break;
        case OP_GT: d.c -= 1; add_fact(st, d); break;
        default: add_fact(st, d); break;
        }
        return;
    }
    default: return;
    }
}

static bool prove_not(State *st, CExpr *c);

static bool prove_cmp(State *st, CExpr *c, int op) {
    Lin d, m;
    if (!cmp_terms(st, c, &d) || !lin_scale(&m, &d, -1)) return false;
    switch (op) {
    case OP_EQ: return entails(st, &d) && entails(st, &m);
    case OP_NE: return prove_ne0(st, &d);
    case OP_LT: m.c -= 1; return entails(st, &m);
    case OP_LE: return entails(st, &m);
    case OP_GT: d.c -= 1; return entails(st, &d);
    default: return entails(st, &d);
    }
}

// Put the quantifier's variable in scope with nothing known about it but lo <= i < hi.
// Returns false if the range is known to be empty.
static void quant_enter(State *st, CExpr *q) {
    recording_off++;                // the bounds were looked at when the block was first met
    Val lo = ev(st, q->args[0], true), hi = ev(st, q->args[1], true);
    recording_off--;                // (a count, not a flag: loops inside loops raise it more than once)
    Key k = { q->var, 0, {0} };
    forget_root(st, q->var);
    Val i = fresh_val(st, t_int);
    bind_set(st, &k, i.lin, false, false);
    Lin d;
    if (lo.has && lin_addmul(&d, &i.lin, &lo.lin, -1)) add_fact(st, d);                    // i - lo >= 0
    if (hi.has && lin_addmul(&d, &hi.lin, &i.lin, -1)) { d.c -= 1; add_fact(st, d); }      // hi - i - 1 >= 0
}

static bool prove(State *st, CExpr *c) {
    if (st->dead) return true;
    if (!c) return false;
    if (!rereadable(c)) return false;
    if (cond_call(c)) return cond_call_apply(st, c, CA_PROVE);
    switch (c->kind) {
    case CE_BOOL: return c->ival != 0;
    case CE_NOT: return prove_not(st, c->a);
    case CE_AND: return prove(st, c->a) && prove(st, c->b);
    case CE_OR: {
        if (prove(st, c->a) || prove(st, c->b)) return true;
        // a || b also holds if b holds wherever a does not
        State *t = xalloc(sizeof *t);
        *t = st_copy(st);
        assume(t, c->a, false);
        return prove(t, c->b);
    }
    case CE_OPT_HAS: {
        Lin h;
        return opt_has_lin(st, c->a, false, &h) && ent_ge_c(st, &h, 1);
    }
    case CE_BLOCK:
        if (c->index == QUANT_ALL && c->nargs == 3) {
            // true if the condition holds for an arbitrary i in the range (and so also if the range is empty)
            State in = st_copy(st);
            quant_enter(&in, c);
            return prove(&in, c->args[2]);
        }
        if (c->index == QUANT_ANY) return false;
        return prove(st, c->a);
    case CE_CMP: return prove_cmp(st, c, c->op);
    default: return false;
    }
}
static bool prove_not(State *st, CExpr *c) {
    if (st->dead) return true;
    if (cond_call(c)) return cond_call_apply(st, c, CA_PROVE_NOT);
    switch (c->kind) {
    case CE_BOOL: return c->ival == 0;
    case CE_NOT: return prove(st, c->a);
    case CE_AND: return prove_not(st, c->a) || prove_not(st, c->b);
    case CE_OR: return prove_not(st, c->a) && prove_not(st, c->b);
    case CE_BLOCK: return prove_not(st, c->a);
    case CE_CMP: return prove_cmp(st, c, negate_op(c->op));
    case CE_OPT_HAS: {
        Lin h;
        return opt_has_lin(st, c->a, false, &h) && ent_le_c(st, &h, 0);
    }
    default: return false;
    }
}
static bool prove_not_quiet(State *st, CExpr *c) {
    if (!rereadable(c)) return false;
    Missing save = missing;
    recording_off++;
    bool ok = prove_not(st, c);
    recording_off--;
    missing = save;
    return ok;
}

// ---------------------------------------------------------------- loops

// What a loop may change: the variables given new values (`roots`), or changed only in an element
// or by a key added (`elems`: no value the prover follows changes, see CS_ASSIGN), and whether
// anything reached through an object may change (`clobber`).
typedef struct { VarVec roots, elems; bool clobber; } ModSet;

static void mod_root(ModSet *m, CVar *v) {
    if (!v) return;
    for (int i = 0; i < m->roots.len; i++) if (m->roots.data[i] == v) return;
    vec_push(m->roots, v);
}
static void elem_place(ModSet *m, CExpr *p) {
    CVar *v = place_owner(p);
    if (!v) return;
    for (int i = 0; i < m->elems.len; i++) if (m->elems.data[i] == v) return;
    vec_push(m->elems, v);
}
static void mod_place(ModSet *m, CExpr *p) {
    bool heap = false;
    CVar *r = place_root_var(p, &heap);
    if (heap) m->clobber = true;
    mod_root(m, r);
    if (r && r->alias) elem_place(m, p);      // a `for ref` name: an element of what it stands for
}
static void mods_stmts(CStmt **ss, int n, ModSet *m);
static void mods_expr(CExpr *e, ModSet *m) {
    if (!e) return;
    switch (e->kind) {
    case CE_CMP: {
        FuncVec fs = {0};
        cmp_calls(e, &fs);
        for (int i = 0; i < fs.len; i++) if (!effects_known || (fs.data[i]->effects & EFF_HEAP)) m->clobber = true;
        break;
    }
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_CLOSURE:
        if (call_changes_objects(e)) m->clobber = true;
        for (int i = 0; i < e->nargs; i++) {
            bool recv = i == 0 && e->fn && e->fn->is_method && e->fn->owner && e->fn->owner->kind == TY_STRUCT && e->nargs > e->fn->nparams;
            if ((e->refs && e->refs[i]) || recv) mod_place(m, e->args[i]);
        }
        break;
    case CE_INTR:
        switch ((Intr)e->op) {
        case I_MAP_SET: case I_SET_ADD:
            elem_place(m, e->args[0]);
            break;
        case I_LIST_PUSH: case I_LIST_POP: case I_LIST_INSERT: case I_LIST_REMOVE_AT: case I_LIST_CLEAR:
        case I_MAP_REMOVE: case I_MAP_CLEAR: case I_LIST_EXTEND: case I_LIST_UNIQUE:
            mod_place(m, e->args[0]);
            break;
        case I_PAR_FOR: case I_PAR_RUN: case I_STREAM_NEXT: case I_PY_ATTEMPT:
            m->clobber = true;
            break;
        default: break;
        }
        break;
    case CE_CLOSURE:
        // a parallel task (or Py.attempt) reaches these variables in place and may change them
        for (int i = 0; i < e->nargs; i++) if (e->refs && e->refs[i]) mod_place(m, e->args[i]);
        break;
    case CE_BLOCK:
        mods_stmts(e->stmts, e->nstmts, m);
        break;
    default: break;
    }
    mods_expr(e->a, m);
    mods_expr(e->b, m);
    mods_expr(e->c, m);
    for (int i = 0; i < e->nargs; i++) mods_expr(e->args[i], m);
}
static void mods_stmts(CStmt **ss, int n, ModSet *m) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_LET) mod_root(m, s->var);
        if (s->kind == CS_ASSIGN) {
            if (s->target->kind == CE_INDEX || s->target->kind == CE_MAP_GET) elem_place(m, s->target);
            else mod_place(m, s->target);
        }
        if (s->kind == CS_YIELD) m->clobber = true;            // other code runs before the generator continues
        if (s->kind == CS_LOCK) mod_root(m, s->var);           // whatever the last holder left in the Mutex
        mods_expr(s->e, m);
        mods_expr(s->target, m);
        mods_expr(s->msg, m);
        mods_stmts(s->body, s->nbody, m);
        mods_stmts(s->els, s->nels, m);
        mods_stmts(s->step, s->nstep, m);
    }
}
static bool in_mods(ModSet *m, Bind *b) {
    if (b->heap && m->clobber) return true;
    for (int i = 0; i < m->roots.len; i++) if (m->roots.data[i] == b->key.root) return true;
    return false;
}
static bool mem_in_mods(ModSet *m, Mem *x) {
    if (x->heap && m->clobber) return true;
    for (int i = 0; i < m->roots.len; i++) if (m->roots.data[i] == x->map.root || m->roots.data[i] == x->var) return true;
    for (int i = 0; x->var && i < m->elems.len; i++) if (m->elems.data[i] == x->var) return true;
    return false;
}

typedef struct { Key key; Lin entry; int head; bool is_len, heap; } MK;

static bool lin_subst_heads(Lin *out, const Lin *c, MK *mks, int nmk, State *back) {
    Lin r = lin_const(c->c);
    for (int i = 0; i < c->n; i++) {
        Lin term = lin_sym(c->sym[i]);
        for (int k = 0; k < nmk; k++) {
            if (mks[k].head != c->sym[i]) continue;
            Bind *b = bind_find(back, &mks[k].key);
            if (!b) return false;
            term = b->val;
            break;
        }
        if (!lin_addmul(&r, &r, &term, c->coef[i])) return false;
    }
    *out = r;
    return true;
}

// How much a changing value moves in one pass, read off the state at the end of a pass
// (`back`): a fixed number, or a range of small numbers.
typedef struct { bool lo_ok, hi_ok; i128 lo, hi; } Step;
#define STEP_MAX 64
static Step pass_step(State *back, const Lin *d) {
    Step r = { false, false, 0, 0 };
    if (d->n == 0) { r.lo_ok = r.hi_ok = true; r.lo = r.hi = d->c; return r; }
    const_bounds(back, d, &r.lo_ok, &r.lo, &r.hi_ok, &r.hi);
    // or, failing that, the bound that the facts give, looked for among small numbers
    for (int side = 0; side < 2; side++) {
        bool *ok = side ? &r.hi_ok : &r.lo_ok;
        i128 *b = side ? &r.hi : &r.lo;
        if (*ok) continue;
        i128 lo = -STEP_MAX, hi = STEP_MAX;
        if (side ? !ent_le_c(back, d, hi) : !ent_ge_c(back, d, lo)) continue;
        while (lo < hi) {
            // the tightest bound: the least hi with d <= hi, or the greatest lo with d >= lo
            i128 mid = side ? floordiv(lo + hi, 2) : -floordiv(-(lo + hi), 2);
            if (side ? ent_le_c(back, d, mid) : ent_ge_c(back, d, mid)) { if (side) hi = mid; else lo = mid; }
            else if (side) lo = mid + 1; else hi = mid - 1;
        }
        *ok = true;
        *b = lo;
    }
    return r;
}
// Candidates that relate values changing at different rates (SPEC 11.4): when a counter `j` moves by
// the same number a != 0 in every pass and another value `k` by between lo and hi, then after any
// number of passes p, `p*lo <= k - k0 <= p*hi` with p = (j - j0) / a: as `a*(k - k0)` against
// `lo*|j - j0|` and `hi*|j - j0|`. With lo == hi that is an equation: a text that grows by 10 in
// each pass of `for i in 0 to 50` is 500 longer at the end. Like every candidate, kept only if a
// pass that starts with it ends with it. True if any was added.
static bool step_candidates(State *back, MK *mks, int nmk, LinVec *cands) {
    Step steps[16];
    bool any = false;
    for (int k = 0; k < nmk; k++) {
        steps[k] = (Step){ false, false, 0, 0 };
        Bind *b = bind_find(back, &mks[k].key);
        Lin h = lin_sym(mks[k].head), d;
        if (b && lin_addmul(&d, &b->val, &h, -1)) steps[k] = pass_step(back, &d);
    }
    int added = 0;
    for (int j = 0; j < nmk; j++) {
        Step *sj = &steps[j];
        if (!sj->lo_ok || !sj->hi_ok || sj->lo != sj->hi || sj->lo == 0 || sj->lo > STEP_MAX || sj->lo < -STEP_MAX) continue;
        i128 a = sj->lo > 0 ? sj->lo : -sj->lo, sgn = sj->lo > 0 ? 1 : -1;
        Lin pj, hj = lin_sym(mks[j].head);       // the progress |j - j0|
        if (!lin_addmul(&pj, &hj, &mks[j].entry, -1) || !lin_scale(&pj, &pj, sgn)) continue;
        for (int k = 0; k < nmk && added < 24; k++) {
            Step *sk = &steps[k];
            if (k == j || (sk->lo_ok && sk->hi_ok && sk->lo == sk->hi && (sk->lo == 0 || k < j))) continue;
            Lin hk = lin_sym(mks[k].head), dk, c;
            if (!lin_addmul(&dk, &hk, &mks[k].entry, -1) || !lin_scale(&dk, &dk, a)) continue;
            // a*(k - k0) - lo*p >= 0, and hi*p - a*(k - k0) >= 0 (each unless it is a candidate already)
            for (int side = 0; side < 2; side++) {
                if (side ? !sk->hi_ok : !sk->lo_ok) continue;
                if (side ? !(lin_scale(&c, &pj, sk->hi) && lin_addmul(&c, &c, &dk, -1)) : !lin_addmul(&c, &dk, &pj, -sk->lo)) continue;
                bool dup = false;
                for (int q = 0; q < cands->n && !dup; q++) dup = lin_same(&cands->v[q], &c);
                if (dup) continue;
                lv_push(cands, c);
                added++;
                any = true;
            }
        }
    }
    return any;
}

static void cond_candidates(State *entry, State *head, CExpr *c, LinVec *cands) {
    if (!c) return;
    if (c->kind == CE_AND) { cond_candidates(entry, head, c->a, cands); cond_candidates(entry, head, c->b, cands); return; }
    if (c->kind == CE_BLOCK) { cond_candidates(entry, head, c->a, cands); return; }
    if (c->kind != CE_CMP || c->op == OP_EQ || c->op == OP_NE) return;
    Lin de, dh;
    if (!cmp_terms(entry, c, &de) || !cmp_terms(head, c, &dh)) return;   // a - b
    Lin me, mh;
    if (!lin_scale(&me, &de, -1) || !lin_scale(&mh, &dh, -1)) return;
    // the loosened condition: a < b gives a <= b, and so on
    Lin ge, gh;
    switch (c->op) {
    case OP_LT: ge = me; gh = mh; break;
    case OP_LE: ge = me; gh = mh; ge.c += 1; gh.c += 1; break;
    case OP_GT: ge = de; gh = dh; break;
    default: ge = de; gh = dh; ge.c += 1; gh.c += 1; break;
    }
    if (entails(entry, &ge)) lv_push(cands, gh);
}

// A variable that starts as a struct or tuple written out in full, from plain values: the
// whole-number and list parts are known by their places from then on (`row.n`, `len(row.cells)`).
static bool lit_simple(CExpr *a) {
    switch (a->kind) {
    case CE_INT: case CE_FLOAT: case CE_BOOL: case CE_STR: case CE_NONE: case CE_VAR: return true;
    case CE_FIELD: case CE_TUPLE_GET: return lit_simple(a->a);
    case CE_LIST: case CE_STRUCT: case CE_TUPLE:
        for (int i = 0; i < a->nargs; i++) if (!a->args[i] || !lit_simple(a->args[i])) return false;
        return true;
    default: return false;
    }
}
static void bind_parts(State *st, Key k, CExpr *lit) {
    if (k.nf >= 3) return;
    for (int i = 0; i < lit->nargs; i++) {
        CExpr *a = lit->args[i];
        Key kk = k;
        kk.f[kk.nf++] = lit->kind == CE_TUPLE ? 1000 + i : i;
        if (a->kind == CE_STRUCT || a->kind == CE_TUPLE) { bind_parts(st, kk, a); continue; }
        if (!int_like(a->type) && !seq_like(a->type)) continue;
        Val v = NOVAL;
        if (a->kind == CE_LIST) { v.has = true; v.lin = lin_const(a->nargs); }
        else if (a->kind == CE_INT || a->kind == CE_STR || a->kind == CE_VAR || a->kind == CE_FIELD || a->kind == CE_TUPLE_GET) {
            recording_off++;
            v = ev(st, a, false);
            recording_off--;
        }
        if (v.has) bind_set(st, &kk, v.lin, seq_like(a->type), false);
    }
}

static void ex_loop(State *st, CStmt *s) {
    ModSet ms;
    memset(&ms, 0, sizeof ms);
    mods_stmts(s->body, s->nbody, &ms);
    mods_stmts(s->step, s->nstep, &ms);
    mods_expr(s->e, &ms);
    MK mks[16];
    int nmk = 0;
    for (int i = 0; i < st->nenv && nmk < 16; i++) {
        Bind *b = &st->env[i];
        if (!in_mods(&ms, b)) continue;
        mks[nmk++] = (MK){ b->key, b->val, fresh_sym(), b->is_len, b->heap };
    }
    // values that stay the same through the loop, to compare the changing ones against
    Lin others[10];
    int nothers = 0;
    others[nothers++] = lin_const(0);
    for (int i = 0; i < st->nenv && nothers < 10; i++) {
        Bind *b = &st->env[i];
        if (in_mods(&ms, b)) continue;
        bool dup = false;
        for (int k = 0; k < nothers; k++) if (lin_same(&others[k], &b->val)) dup = true;
        if (!dup) others[nothers++] = b->val;
    }
#define MAKE_HEAD(H) \
    State H = st_copy(st); \
    for (int i_ = 0; i_ < H.nenv; ) { if (in_mods(&ms, &H.env[i_])) { H.env[i_] = H.env[--H.nenv]; } else i_++; } \
    MEM_FILTER(&H, mem_in_mods(&ms, x)); \
    for (int k_ = 0; k_ < nmk; k_++) { \
        Lin h_ = lin_sym(mks[k_].head); \
        bind_set(&H, &mks[k_].key, h_, mks[k_].is_len, mks[k_].heap); \
        if (mks[k_].is_len) { add_fact(&H, h_); Lin u_; lin_scale(&u_, &h_, -1); u_.c += LEN_MAX; add_fact(&H, u_); } \
        else { i128 lo_, hi_; Type *t_ = mks[k_].key.nf == 0 ? mks[k_].key.root->type : NULL; \
               if (t_ && type_range(t_, &lo_, &hi_)) { Lin a_ = h_; a_.c -= lo_; add_fact(&H, a_); Lin b_; lin_scale(&b_, &h_, -1); b_.c += hi_; add_fact(&H, b_); } } \
    } \
    for (int k_ = 0; k_ < nmk; k_++) binding_facts(&H, &mks[k_].key, mks[k_].heap);
    // candidate facts about the changing values: true on entry, and to be tested for staying true
    LinVec cands = {0};
    for (int k = 0; k < nmk; k++) {
        Lin h = lin_sym(mks[k].head), d;
        Lin *E = &mks[k].entry;
        if (lin_addmul(&d, &h, E, -1)) { lv_push(&cands, d); Lin m; if (lin_scale(&m, &d, -1)) lv_push(&cands, m); }
        for (int u = 0; u < nothers; u++) {
            Lin *U = &others[u];
            if (lin_same(U, E)) continue;
            for (int strict = 0; strict < 2; strict++) {
                if (ent_ge(st, E, U, strict)) { if (lin_addmul(&d, &h, U, -1)) { d.c -= strict; lv_push(&cands, d); } }
                if (ent_ge(st, U, E, strict)) { if (lin_addmul(&d, U, &h, -1)) { d.c -= strict; lv_push(&cands, d); } }
            }
        }
        for (int j = k + 1; j < nmk; j++) {
            Lin diff;
            if (!lin_addmul(&diff, E, &mks[j].entry, -1) || diff.n != 0) continue;
            Lin hj = lin_sym(mks[j].head);
            if (lin_addmul(&d, &h, &hj, -1)) {
                d.c -= diff.c;
                lv_push(&cands, d);
                Lin m;
                if (lin_scale(&m, &d, -1)) lv_push(&cands, m);
            }
        }
    }
    {
        MAKE_HEAD(h0)
        cond_candidates(st, &h0, s->e, &cands);
    }
    // A class invariant of the method this loop is in is a candidate too, when it holds on the way
    // in: it then holds at the top of every pass if a pass that starts with it ends with it. (The
    // same induction as for the other candidates; without it a loop that calls the object's own
    // methods would know nothing about the object at those calls.)
    bool inv_cand[MAX_INV];
    for (int k = 0; k < cur_ninv; k++) inv_cand[k] = cur_invs[k].ci && cur_invs[k].ci->sealed && !st->dead && prove_quiet(st, cur_invs[k].test->e);
    // drop candidates until the rest survive a pass through the loop
    bool settled = false;
    recording_off++;
    for (int iter = 0; iter < 12 && !settled; iter++) {
        MAKE_HEAD(head)
        for (int i = 0; i < cands.n; i++) add_fact(&head, cands.v[i]);
        for (int k = 0; k < cur_ninv; k++) if (inv_cand[k]) assume(&head, cur_invs[k].test->e, true);
        State body = st_copy(&head);
        if (s->e) { ev(&body, s->e, true); assume(&body, s->e, true); }
        LoopCtx lc;
        memset(&lc, 0, sizeof lc);
        ex_stmts(&body, s->body, s->nbody, &lc);
        State back = body;
        for (int i = 0; i < lc.nconts; i++) { State j; join(&j, &back, &lc.conts[i]); back = j; }
        ex_stmts(&back, s->step, s->nstep, NULL);
        settled = true;
        if (!back.dead) {
            int m = 0;
            for (int i = 0; i < cands.n; i++) {
                Lin sub;
                if (lin_subst_heads(&sub, &cands.v[i], mks, nmk, &back) && entails(&back, &sub)) cands.v[m++] = cands.v[i];
                else settled = false;
            }
            cands.n = m;
            for (int k = 0; k < cur_ninv; k++)
                if (inv_cand[k] && !prove_quiet(&back, cur_invs[k].test->e)) { inv_cand[k] = false; settled = false; }
            if (iter == 0 && step_candidates(&back, mks, nmk, &cands)) settled = false;
        }
    }
    recording_off--;
    if (!settled) { cands.n = 0; for (int k = 0; k < cur_ninv; k++) inv_cand[k] = false; }
    // the pass that counts
    MAKE_HEAD(head)
#undef MAKE_HEAD
    for (int i = 0; i < cands.n; i++) add_fact(&head, cands.v[i]);
    for (int k = 0; k < cur_ninv; k++) if (inv_cand[k]) assume(&head, cur_invs[k].test->e, true);
    free(cands.v);
    if (s->e) ev(&head, s->e, true);
    State exit_ = st_copy(&head);
    State body = st_copy(&head);
    if (s->e) { assume(&exit_, s->e, false); assume(&body, s->e, true); }
    else exit_.dead = true;
    LoopCtx lc;
    memset(&lc, 0, sizeof lc);
    ex_stmts(&body, s->body, s->nbody, &lc);
    State back = body;
    for (int i = 0; i < lc.nconts; i++) { State j; join(&j, &back, &lc.conts[i]); back = j; }
    ex_stmts(&back, s->step, s->nstep, NULL);
    State result = exit_;
    for (int i = 0; i < lc.nbreaks; i++) { State j; join(&j, &result, &lc.breaks[i]); result = j; }
    // variables declared inside the loop are gone
    *st = result;
}

// ---------------------------------------------------------------- statements

static void push_state(State **arr, int *n, State *s) {
    State *na = xalloc(sizeof(State) * (size_t)(*n + 1));
    if (*n) memcpy(na, *arr, sizeof(State) * (size_t)*n);
    na[*n] = st_copy(s);
    *arr = na;
    (*n)++;
}

static void ex_stmt(State *st, CStmt *s, LoopCtx *lc) {
    if (st->dead) {
        // unreachable code is still walked once so that its obligations are counted (as proved)
    }
    switch (s->kind) {
    case CS_EXPR:
        ev(st, s->e, true);
        return;
    case CS_LET: {
        CVar *v = s->var;
        optmade.e = NULL;
        Val val = s->e ? ev(st, s->e, true) : NOVAL;
        if (!v->type) return;
        Key k = { v, 0, {0} };
        MemNew nw;
        nw.n = 0;
        if (!v->is_global && !v->alias) mem_plan(st, s->e, &k, false, &nw);
        bool ascii = !v->is_global && !v->alias && is_ascii(st, s->e);
        forget_root(st, v);
        quant_forget(st, v);
        if (!s->e) return;
        mem_made(st, &nw);
        if (int_like(v->type) || seq_like(v->type)) {
            if (!val.has) val = fresh_val(st, v->type);
            bind_set(st, &k, val.lin, seq_like(v->type), false);
        }
        if (ascii) ascii_set(st, &k, false);
        if (s->e->type == v->type) { bind_made(st, &k, s->e, false); bind_opt(st, &k, s->e, false); }
        else if (s->e->kind == CE_STRUCT && v->type->kind == TY_STRUCT) {
            // a struct made right here: its fields hold what it was made from (a type's condition on them can then be shown)
            TypeInfo *ti = type_info(v->type);
            for (int i = 0; i < s->e->nargs && i < ti->nfields; i++) {
                Type *ft = ti->fields[i].type;
                if (!int_like(ft) && !seq_like(ft)) continue;
                Val fv = ev(st, s->e->args[i], false);
                if (!fv.has) continue;
                Key fk = { v, 1, { i } };
                bind_set(st, &fk, fv.lin, seq_like(ft), false);
            }
        }
        // (tuples, and structs written inside the struct, part by part)
        if ((s->e->kind == CE_STRUCT || s->e->kind == CE_TUPLE) && !v->is_global && !v->alias && lit_simple(s->e)) bind_parts(st, k, s->e);
        return;
    }
    case CS_ASSIGN: {
        optmade.e = NULL;
        Val val = ev(st, s->e, true);
        CExpr *t = s->target;
        // the target's own indexes are worked out (and tested) too
        if (t->kind == CE_INDEX) { Val l = ev(st, t->a, true), i = ev(st, t->b, true);
            bool arr = t->a->type->kind == TY_ARRAY;
            if (arr) { l.has = true; l.lin = lin_const(t->a->type->alen); }
            if (t->checked) {
                bool ok = false;
                Need nd = {0};
                Lin zero = lin_const(0);
                const char *detail = arr ? "cannot show that the index is inside the array" : "cannot show that the index is inside the list";
                Z3_REPEAT(!recording_off, ok) {
                    ok = false;
                    nd = (Need){0};
                    if (l.has && i.has) ok = t->index2 ? ent_ge(st, &l.lin, &i.lin, 0) : (ge_or_need(st, &i.lin, &zero, 0, &nd) && ge_or_need(st, &l.lin, &i.lin, 1, &nd));
                }
                if (ok && nd.ng) oblige_needing(t, &nd, "index", detail);
                else oblige(t, ok, "index", detail);
            }
            par_oblige(st, t, i);
        } else if (t->kind == CE_MAP_GET) { ev(st, t->a, true); ev(st, t->b, true); }
        else if (t->kind != CE_VAR) ev(st, t->a, true);
        if (t->kind == CE_INDEX || t->kind == CE_MAP_GET) {
            // An element was changed or a key added. No value the prover follows is reached through
            // an element, a list keeps its length and a map loses no key, so nothing else changes,
            // also behind an object: only what is known through the variable it belongs to goes.
            mem_var_changed(st, place_owner(t));
            if (t->kind == CE_MAP_GET) {
                // the key is in the map now, unless working out the value changed what `t` names
                bool heap = false;
                place_root_var(t, &heap);
                int fx = expr_effects(s->e);
                if (!(fx & EFF_LOCAL) && !(heap && (fx & EFF_HEAP))) mem_store(st, t->a, t->b);
            }
            return;
        }
        MemNew nw;
        nw.n = 0;
        Key tk;
        bool theap = false, tkey = key_of(t, &tk, &theap), ascii = false;
        {
            // (what the value says of the place is kept only if working it out could not change what `t` names)
            int fx = expr_effects(s->e);
            if (tkey && !(fx & EFF_LOCAL) && !(theap && (fx & EFF_HEAP))) { mem_plan(st, s->e, &tk, theap, &nw); ascii = is_ascii(st, s->e); }
        }
        set_place(st, t, val);
        mem_made(st, &nw);
        if (ascii) ascii_set(st, &tk, theap);
        {
            Key k;
            bool heap = false;
            if (s->e->type == t->type && key_of(t, &k, &heap)) { bind_made(st, &k, s->e, heap); bind_opt(st, &k, s->e, heap); }
        }
        return;
    }
    case CS_IF: {
        ev(st, s->e, true);
        State a = st_copy(st), b = st_copy(st);
        assume(&a, s->e, true);
        assume(&b, s->e, false);
        ex_stmts(&a, s->body, s->nbody, lc);
        ex_stmts(&b, s->els, s->nels, lc);
        join(st, &a, &b);
        return;
    }
    case CS_LOOP:
        ex_loop(st, s);
        return;
    case CS_BREAK:
        if (lc) push_state(&lc->breaks, &lc->nbreaks, st);
        st->dead = true;
        return;
    case CS_CONTINUE:
        if (lc) push_state(&lc->conts, &lc->nconts, st);
        st->dead = true;
        return;
    case CS_RETURN:
    case CS_TAILCALL: {
        Val v = ev(st, s->e, true);
        note_result(st, v);
        st->dead = true;
        return;
    }
    case CS_LOCK:
        // the value inside a Mutex is whatever the last holder left there
        ev(st, s->e, true);
        forget_root(st, s->var);
        ex_stmts(st, s->body, s->nbody, lc);
        forget_root(st, s->var);
        return;
    case CS_YIELD:
        // other code runs before the generator continues: only its own variables are still known
        ev(st, s->e, true);
        clobber_heap(st);
        return;
    case CS_BLOCK:
        ex_stmts(st, s->body, s->nbody, lc);
        return;
    case CS_CHECK: {
        ev(st, s->e, true);
        if (s->stop == STOP_REQUIRES) { assume(st, s->e, true); return; }
        bool ok = Z3_TRY(!recording_off, prove(st, s->e));
        bool by = z3_by;
        z3_by = false;
        for (int k = 0; k < cur_ninv && !ok && !recording_off; k++) {
            if (cur_invs[k].test != s || !cur_invs[k].ci) continue;
            // The class's invariant on the way in. Whether this test can go is known only when the whole
            // program has been looked at (see "class invariants" above); until then it counts as tested.
            // Either way the body may rely on it from here: it was proved, or it is tested right here.
            EntryTest et = { cur_fn, s, cur_invs[k].ci, cur_left.len, cur_strict, owner_name(cur_fn) };
            Left l = { s->loc, "invariant" };
            s->proved = false;
            cur_total++;
            vec_push(cur_left, l);
            vec_push(entry_tests, et);
            missing.set = false;
            assume(st, s->e, true);
            return;
        }
        Missing why = {0};
        if (!ok && plain_cond(s->e)) why = missing;
        // a test whose condition does something (prints, changes a variable) still has to run, proved or not
        if (ok && !st->dead && expr_effects(s->e)) ok = false;
        if (s->msg) {
            // the message is only worked out when the test fails, but what it calls and indexes is looked at all the same
            State failed = st_copy(st);
            ev(&failed, s->msg, true);
        }
        if (!recording_off) {
            s->proved = ok;
            z3_by = by && ok;
            if (s->stop == STOP_ASSERT) {
                cur_total++;
                if (ok) { cur_proved++; if (z3_by) cur_z3++; }
                else {
                    SB m = {0};
                    sb_puts(&m, "cannot prove this `assert`\nnote: an `assert` must be shown true when compiling");
                    missing = why;
                    explain_missing(&m, true, "add a test, a `requires` or an `invariant` that settles it");
                    sb_puts(&m, "\nhelp: or use `check` instead, which tests it while the program runs");
                    error_at(s->loc, "%s", sb_str(&m));
                    free(m.data);
                }
            } else if (s->stop == STOP_TYPE) {
                // a value made into a type with a condition: proved, tested when the program runs, or certainly wrong
                Type *ct = s->e->fn->cond_of;
                TypeDecl *d = ct->cdecl;
                const char *shown = xfmt("`%s` is `%s where %s`", type_str(ct), type_str(ct->base), d->cond_text);
                if (!ok && !st->dead && prove_not(st, s->e)) {
                    error_at(s->loc, "this value does not meet the condition of `%s`\nnote: %s, and here that is certainly false", type_str(ct), shown);
                    note_at(d->loc, "`%s` is declared here", d->name);
                } else {
                    missing = why;
                    oblige_at(s->loc, ok, xfmt("type %s", type_str(ct)), xfmt("cannot show that this value meets the condition of `%s`\nnote: %s", type_str(ct), shown));
                }
            } else {
                const char *what = s->stop == STOP_ENSURES ? "ensures" : s->stop == STOP_INVARIANT ? "invariant" : s->stop == STOP_DECREASES ? "decreases" : "check";
                if (s->stop == STOP_STEP) { missing = why; oblige_at(s->loc, ok, "step", "cannot show that the step of this range is not 0"); assume(st, s->e, true); return; }
                if (s->stop == STOP_REPEAT) { missing = why; oblige_at(s->loc, ok, "repeat count", "cannot show that the repeat count is not negative"); assume(st, s->e, true); return; }
                if (s->stop == STOP_CHAR_START) { missing = why; oblige_at(s->loc, ok, "character", "cannot show that a character starts at this position"); assume(st, s->e, true); return; }
                if (!ok && s->stop != STOP_CHECK && s->e->kind == CE_BLOCK && (s->e->index == QUANT_ALL || s->e->index == QUANT_ANY))
                    warn_at(s->loc, "this `%s` could not be proved, so the program tests it with a loop every time it gets here", s->e->index == QUANT_ALL ? "forall" : "exists");
                if (s->stop == STOP_CHECK) { if (ok) { cur_total++; cur_proved++; if (z3_by) cur_z3++; } }
                else { missing = why; oblige_at(s->loc, ok, what, xfmt("cannot show that this `%s` holds", what)); }
            }
        }
        assume(st, s->e, true);
        return;
    }
    case CS_UNREACHABLE:
        st->dead = true;
        return;
    }
}

static void ex_stmts(State *st, CStmt **ss, int n, LoopCtx *lc) {
    for (int i = 0; i < n; i++) ex_stmt(st, ss[i], lc);
}

// ---------------------------------------------------------------- driver and report

extern Func *init_func;

static void prove_func(Func *f) {
    State st;
    memset(&st, 0, sizeof st);
    cur_fn = f;
    prods.len = 0;
    cur_total = cur_proved = cur_z3 = 0;
    cur_left.len = 0;
    cur_strict = opt_strict;
    for (Func *g = f; g; g = g->is_lambda ? g->outer : NULL) if (g->is_strict) cur_strict = true;
    if (f->module && f->module->is_lib) cur_strict = false;
    // name the parameters' values up front, so every path through the function talks about the same ones
    f->entry_syms = xalloc(sizeof(int) * (size_t)(f->nparams + 1));
    for (int i = 0; i < f->nparams; i++) {
        Type *pt = f->params[i]->type;
        f->entry_syms[i] = -1;
        if (!int_like(pt) && !seq_like(pt)) continue;
        Key k = { f->params[i], 0, {0} };
        Val v = fresh_val(&st, pt);
        bind_set(&st, &k, v.lin, seq_like(pt), false);
        if (v.lin.n == 1 && v.lin.coef[0] == 1 && v.lin.c == 0) f->entry_syms[i] = v.lin.sym[0];
    }
    cur_entry = needs_possible(f) && !cur_strict ? f->entry_syms : NULL;      // strict code states its needs itself, with `requires`
    // the class invariants this function may rely on and must keep: the tests its body opens with
    cur_ninv = 0;
    if (f->is_method && !f->is_lambda && !f->is_task && !f->is_generator && f->owner && f->owner->kind == TY_CLASS && class_invs.len) {
        if (!f->is_ctor) {
            int at = 0;
            for (Type *c = f->owner; c; c = type_info(c)->parent) {
                ClassInv *ci = class_inv_of(c);
                for (int i = 0; c->decl && i < c->decl->ninvariants; i++, at++) {
                    CStmt *t = at < f->nbody ? f->body[at] : NULL;
                    if (!t || t->kind != CS_CHECK || t->stop != STOP_INVARIANT) { ci = NULL; continue; }
                    if (cur_ninv < MAX_INV) cur_invs[cur_ninv++] = (FrameInv){ ci, t };
                    else if (ci) ci->sealed = false;        // more invariants than are followed
                }
            }
        } else if (f->this_escapes) {
            // a constructor that lets the object out before its end: other code may see it unfinished
            for (Type *c = f->owner; c; c = type_info(c)->parent) { ClassInv *ci = class_inv_of(c); if (ci) ci->open = true; }
        }
    }
    ex_stmts(&st, f->body, f->nbody, NULL);
    cur_ninv = 0;
    cur_entry = NULL;
    f->prove_done = true;
    FnReport r = { f, cur_total, cur_proved, cur_z3, NULL, cur_left.len };
    if (cur_left.len) {
        r.left = xalloc(sizeof(Left) * (size_t)cur_left.len);
        memcpy(r.left, cur_left.data, sizeof(Left) * (size_t)cur_left.len);
    }
    vec_push(reports, r);
}

static int func_pos(Func *f) {
    for (int i = 0; i < all_funcs.len; i++) if (all_funcs.data[i] == f) return i;
    return all_funcs.len;
}
static int report_cmp(const void *a, const void *b) {
    return ((const FnReport *)a)->order - ((const FnReport *)b)->order;
}

// The functions a body calls directly.
static void callees_stmts(CStmt **ss, int n, FuncVec *out);
static void callees_expr(CExpr *e, FuncVec *out) {
    if (!e) return;
    if ((e->kind == CE_CALL || e->kind == CE_CALL_VIRT) && e->fn) vec_push(*out, e->fn);
    if (e->kind == CE_CLOSURE && e->fn) vec_push(*out, e->fn);
    if (e->kind == CE_CMP) {
        FuncVec fs = {0};
        cmp_calls(e, &fs);
        for (int i = 0; i < fs.len; i++) vec_push(*out, fs.data[i]);
    }
    if (e->kind == CE_BLOCK) callees_stmts(e->stmts, e->nstmts, out);
    callees_expr(e->a, out);
    callees_expr(e->b, out);
    if (e->kind != CE_INDEX) callees_expr(e->c, out);
    for (int i = 0; i < e->nargs; i++) callees_expr(e->args[i], out);
}
static void callees_stmts(CStmt **ss, int n, FuncVec *out) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        callees_expr(s->e, out);
        callees_expr(s->target, out);
        callees_expr(s->msg, out);
        callees_stmts(s->body, s->nbody, out);
        callees_stmts(s->els, s->nels, out);
        callees_stmts(s->step, s->nstep, out);
    }
}

static VEC(Func *) proving;         // functions whose callees are being worked through
static void prove_ordered(Func *f) {
    if (f->state != 2 || f->prove_done) return;
    if (f->decl && f->decl->foreign) return;           // nothing to prove about foreign code: its declaration is trusted
    if (f->decl && f->decl->is_abstract) return;       // a method without a body: never run
    for (int i = 0; i < proving.len; i++) if (proving.data[i] == f) return;     // a circle of calls: this one is finished by whoever started it
    vec_push(proving, f);
    FuncVec cs = {0};
    callees_stmts(f->body, f->nbody, &cs);
    for (int i = 0; i < cs.len; i++) prove_ordered(cs.data[i]);
    proving.len--;
    if (!f->prove_done) prove_func(f);
}

void prove_program(void) {
    if (opt_no_prove) return;
    // functions that can be reached in ways the prover does not follow keep their own `requires` tests
    for (int i = 0; i < all_funcs.len; i++) {
        Func *f = all_funcs.data[i];
        if (f->has_overrides || f->overridden || f == main_func) f->unknown_callers = true;
        // a generator's body starts later than its call, so its `requires` are tested when it starts
        if (f->is_generator) f->unknown_callers = true;
    }
    for (int i = 0; i < all_types.len; i++) {
        Type *t = all_types.data[i];
        if ((t->kind != TY_CLASS && t->kind != TY_STRUCT && t->kind != TY_ENUM) || !t->info || t->info->state != 2 || type_has_param(t)) continue;
        TypeInfo *ti = t->info;
        // sorting, comparing and printing in the run-time library call these
        if (ti->order_fn) ti->order_fn->unknown_callers = true;
        if (ti->text_fn) ti->text_fn->unknown_callers = true;
    }
    // callees before callers, so that what a callee needs is known when its callers are looked at
    class_invs_init();
    for (int i = 0; i < all_funcs.len; i++) prove_ordered(all_funcs.data[i]);
    if (init_func) prove_func(init_func);
    // the tests of class invariants on the way into methods: gone for the classes found sealed all through
    for (int i = entry_tests.len - 1; i >= 0; i--) {
        EntryTest *et = &entry_tests.data[i];
        if (et->ci->sealed && !et->ci->open) {
            for (int k = 0; k < reports.len; k++) {
                FnReport *r = &reports.data[k];
                if (r->fn != et->fn) continue;
                r->proved++;
                r->left[et->left_idx].what = NULL;      // taken out of the list below
            }
            et->test->proved = true;
        } else if (et->strict) {
            error_at(et->test->loc, "cannot show that this `invariant` holds when `%s` is entered\nnote: %s, so this must be proved when compiling\nnote: a class invariant is known on the way into a method only when nothing but the class's own methods can change the fields it reads\nhelp: make sure those fields are only assigned through `this` inside the class, and that the invariant holds wherever a method calls out", et->fn->name,
                     et->fn->is_strict ? xfmt("`%s` is strict", et->owner) : "the program is built with `--strict`");
        }
    }
    // a need that every caller could show proves the obligation it came from
    for (int i = 0; i < reports.len; i++) {
        FnReport *r = &reports.data[i];
        Func *f = r->fn;
        NeedVec *nv = f->needs;
        if (!nv) continue;
        bool *gone = xalloc((size_t)r->nleft + 1);
        for (int q = 0; q < nv->len; q++) {
            Need *nd = &nv->data[q];
            if (!nd->node) continue;        // passed on from a callee: nothing of this function's own to mark
            bool z3 = false;
            if (need_holds(f, q, 0, &z3)) {
                nd->node->proved = true;
                r->proved++;
                if (z3) r->by_z3++;
                gone[nd->left_idx] = true;
            } else if (nd->strict) {
                error_at(nd->loc, "%s\nnote: `%s` is strict, so this must be proved when compiling\nhelp: add a test, a `requires`, or an `invariant` that settles it", nd->detail, f->name);
            }
        }
        int m = 0;
        for (int k = 0; k < r->nleft; k++) if (!gone[k]) r->left[m++] = r->left[k];
        r->nleft = m;
    }
    for (int i = 0; i < reports.len; i++) {
        FnReport *r = &reports.data[i];
        int m = 0;
        for (int k = 0; k < r->nleft; k++) if (r->left[k].what) r->left[m++] = r->left[k];
        r->nleft = m;
    }
    // the report lists functions in the order they were declared
    for (int i = 0; i < reports.len; i++) reports.data[i].order = reports.data[i].fn == init_func ? all_funcs.len : func_pos(reports.data[i].fn);
    qsort(reports.data, (size_t)reports.len, sizeof(FnReport), report_cmp);
    // a `requires` that every caller was shown to meet needs no test of its own
    for (int i = 0; i < all_funcs.len; i++) {
        Func *f = all_funcs.data[i];
        if (!f->nreq || f->unknown_callers || f->caller_unproved) continue;
        for (int k = 0; k < f->nreq; k++) f->req[k]->proved = true;
    }
    z3_stop();
    if (error_count) exit(1);
}

// `library`: the functions of the standard library that the program uses are listed too, not
// only counted in one line.
// "12 proved", or "12 proved (3 by z3)" when Z3 settled some of them.
static const char *proved_text(int proved, int by_z3) {
    return by_z3 ? xfmt("%d proved (%d by z3)", proved, by_z3) : xfmt("%d proved", proved);
}

void prove_report(bool library) {
    int total = 0, proved = 0, lib_total = 0, lib_proved = 0, z3 = 0, lib_z3 = 0;
    for (int m = 0; m < 2 * modules.len; m++) {
        Module *mod = modules.data[m % modules.len];      // the program's modules, then the library's
        if (mod->is_lib != (m >= modules.len) || (mod->is_lib && !library)) continue;
        bool header = false;
        for (int i = 0; i < reports.len; i++) {
            FnReport *r = &reports.data[i];
            Func *f = r->fn;
            if (f->module != mod || f == init_func || r->total == 0) continue;
            if (!header) { printf(mod->is_lib ? "standard library: %s\n" : "%s\n", mod->is_lib ? mod->name : mod->path); header = true; }
            const char *name = f->is_task ? xfmt("parallel task in %s", owner_name(f)) : f->is_lambda ? xfmt("%s in %s", f->decl ? f->name : "lambda", owner_name(f)) : f->owner ? xfmt("%s.%s", type_is_or(f->owner) ? "(T or E)" : f->owner->decl->name, f->is_ctor ? "(constructor)" : f->name) : f->name;
            printf("  %-24s %3d obligation%s %3d proved", name, r->total, r->total == 1 ? " " : "s", r->proved);
            if (r->by_z3) printf(" (%d by z3)", r->by_z3);
            if (r->nleft) {
                printf("  %3d checked  ", r->nleft);
                for (int k = 0; k < r->nleft && k < 6; k++) printf("%sline %d: %s", k ? ", " : "", r->left[k].loc.line, r->left[k].what);
                if (r->nleft > 6) printf(", ...");
            }
            printf("\n");
        }
    }
    for (int i = 0; i < reports.len; i++) {
        FnReport *r = &reports.data[i];
        if (r->fn->module && r->fn->module->is_lib) { lib_total += r->total; lib_proved += r->proved; lib_z3 += r->by_z3; }
        else { total += r->total; proved += r->proved; z3 += r->by_z3; }
    }
    if (lib_total) printf("standard library used: %d obligation%s, %s, %d checked at run time\n", lib_total, lib_total == 1 ? "" : "s", proved_text(lib_proved, lib_z3), lib_total - lib_proved);
    if (foreign_imports.len == 0) printf("foreign code: none\n");
    else {
        // everything taken on trust is listed
        printf("foreign code (trusted, not proved):\n");
        for (int i = 0; i < foreign_imports.len; i++) {
            ImportDecl *im = foreign_imports.data[i];
            if (im->foreign == FOREIGN_PYTHON) {
                printf("  line %d: Python module ", im->loc.line);
                for (int k = 0; k < im->npath; k++) printf("%s%s", k ? "." : "", im->path[k]);
                printf(": every value from it is tested when it is converted\n");
                continue;
            }
            int nens = 0;
            for (int k = 0; k < im->nffuncs; k++) nens += im->ffuncs[k]->nensures;
            printf("  line %d: %s", im->loc.line, im->foreign == FOREIGN_C ? "C" : "C++");
            for (int k = 0; k < im->nheaders; k++) printf("%s %s", k ? "," : "", im->headers[k]);
            printf(": %d function%s, %d type%s, %d trusted `ensures`\n", im->nffuncs, im->nffuncs == 1 ? "" : "s", im->nftypes, im->nftypes == 1 ? "" : "s", nens);
        }
    }
    const char *no_z3 = opt_no_prove ? NULL : z3_not_used();
    if (no_z3) printf("z3: not used: %s\n", no_z3);
    printf("total: %d obligation%s, %s, %d checked at run time\n", total, total == 1 ? "" : "s", proved_text(proved, z3), total - proved);
}
