// The native code generator: how values of each type are laid out in memory, and
// the tables that describe types to the run-time image (csn_type, cs_class).
#include "x64_gen.h"

// ---------------------------------------------------------------- pointer maps

void *pmap_get(PMap *m, const void *k) {
    if (!m->cap) return NULL;
    size_t h = ((uintptr_t)k >> 3) * 0x9E3779B97F4A7C15ull;
    for (size_t i = h & (size_t)(m->cap - 1);; i = (i + 1) & (size_t)(m->cap - 1)) {
        if (!m->keys[i]) return NULL;
        if (m->keys[i] == k) return m->vals[i];
    }
}
void pmap_put(PMap *m, const void *k, void *v) {
    if ((m->len + 1) * 2 > m->cap) {
        PMap n = { 0 };
        n.cap = m->cap ? m->cap * 2 : 64;
        n.keys = xalloc(sizeof(void *) * (size_t)n.cap);
        n.vals = xalloc(sizeof(void *) * (size_t)n.cap);
        for (int i = 0; i < m->cap; i++) if (m->keys[i]) pmap_put(&n, m->keys[i], m->vals[i]);
        *m = n;
    }
    size_t h = ((uintptr_t)k >> 3) * 0x9E3779B97F4A7C15ull;
    for (size_t i = h & (size_t)(m->cap - 1);; i = (i + 1) & (size_t)(m->cap - 1)) {
        if (!m->keys[i]) { m->keys[i] = k; m->vals[i] = v; m->len++; return; }
        if (m->keys[i] == k) { m->vals[i] = v; return; }
    }
}

// ---------------------------------------------------------------- layouts

static PMap layouts;

bool is_agg(Type *t) {
    switch (t->kind) {
    case TY_RANGE: case TY_TUPLE: case TY_STRUCT: case TY_INTERFACE: case TY_ARRAY: return true;
    case TY_OPT: return !type_opt_is_pointer(t);
    default: return false;
    }
}
bool managed(Type *t) { return t->kind != TY_ERROR && type_is_managed(t); }

static int al(int n, int a) { return (n + a - 1) / a * a; }

// lay out fields one after another, each at its natural alignment
static void lay_fields(Type **ft, int n, int start, int *off, int *size, int *align) {
    int pos = start, a = 1;
    for (int i = 0; i < n; i++) {
        TL *f = tl(ft[i]);
        pos = al(pos, f->align);
        off[i] = pos;
        pos += f->size;
        if (f->align > a) a = f->align;
    }
    *align = a;
    *size = al(pos, a);
}

TL *tl(Type *t) {
    TL *l = pmap_get(&layouts, t);
    if (l) return l;
    l = xalloc(sizeof *l);
    l->t = t;
    l->td = l->cls = -1;
    pmap_put(&layouts, t, l);
    l->vc = VC_INT;
    l->size = l->align = 8;
    switch (t->kind) {
    case TY_VOID: l->vc = VC_VOID; l->size = 0; l->align = 1; break;
    case TY_BOOL: case TY_U8: l->size = l->align = 1; break;
    case TY_I8: l->size = l->align = 1; l->sign = true; break;
    case TY_I16: l->size = l->align = 2; l->sign = true; break;
    case TY_U16: l->size = l->align = 2; break;
    case TY_I32: l->size = l->align = 4; l->sign = true; break;
    case TY_U32: case TY_CHAR: l->size = l->align = 4; break;
    case TY_INT: l->sign = true; break;
    case TY_FLOAT: l->vc = VC_F64; break;
    case TY_F32: l->vc = VC_F32; l->size = l->align = 4; break;
    case TY_ENUM:
        if (!type_is_boxed_enum(t)) { l->size = l->align = 4; l->sign = true; }
        else {
            TypeInfo *ti = type_info(t);
            l->ncase = ti->ncases;
            l->cnf = xalloc(sizeof(int) * (size_t)(ti->ncases + 1));
            l->coff = xalloc(sizeof(int *) * (size_t)(ti->ncases + 1));
            l->objsize = 16;
            for (int i = 0; i < ti->ncases; i++) {
                Case *c = &ti->cases[i];
                l->cnf[i] = c->nfields;
                l->coff[i] = xalloc(sizeof(int) * (size_t)(c->nfields + 1));
                Type **ft = xalloc(sizeof(Type *) * (size_t)(c->nfields + 1));
                for (int k = 0; k < c->nfields; k++) ft[k] = c->fields[k].type;
                int sz, a;
                lay_fields(ft, c->nfields, CSN_BENUM_DATA, l->coff[i], &sz, &a);
                sz = al(sz, 8);
                if (sz > l->objsize) l->objsize = sz;
            }
        }
        break;
    case TY_RANGE: l->vc = VC_AGG; l->size = 16; break;
    case TY_INTERFACE: l->vc = VC_AGG; l->size = 16; break;
    case TY_TUPLE: case TY_STRUCT: {
        l->vc = VC_AGG;
        Type **ft;
        int n;
        if (t->kind == TY_TUPLE) { ft = t->args; n = t->nargs; }
        else {
            TypeInfo *ti = type_info(t);
            n = ti->nfields;
            ft = xalloc(sizeof(Type *) * (size_t)(n + 1));
            for (int i = 0; i < n; i++) ft[i] = ti->fields[i].type;
        }
        l->nf = n;
        l->foff = xalloc(sizeof(int) * (size_t)(n + 1));
        lay_fields(ft, n, 0, l->foff, &l->size, &l->align);
        if (l->size == 0) l->size = 1;
        break;
    }
    case TY_ARRAY: {
        // the elements one after another, nothing else
        TL *e = tl(t->elem);
        l->vc = VC_AGG;
        l->align = e->align;
        l->size = (int)(t->alen * e->size);
        break;
    }
    case TY_OPT:
        if (!type_opt_is_pointer(t)) {
            TL *e = tl(t->elem);
            l->vc = VC_AGG;
            l->voff = e->align;
            l->align = e->align;
            l->size = al(e->align + e->size, e->align);
        }
        break;
    case TY_CLASS: {
        TypeInfo *ti = type_info(t);
        int n = ti->nfields;
        Type **ft = xalloc(sizeof(Type *) * (size_t)(n + 1));
        for (int i = 0; i < n; i++) ft[i] = ti->fields[i].type;
        l->nf = n;
        l->foff = xalloc(sizeof(int) * (size_t)(n + 1));
        int a;
        lay_fields(ft, n, CSN_OBJ_HDR, l->foff, &l->objsize, &a);
        l->objsize = al(l->objsize, 8);
        break;
    }
    default: break;    // strings, lists, maps, sets, functions, streams: a pointer
    }
    return l;
}

// ---------------------------------------------------------------- literal data

typedef struct { const char *s; int len; int label; } StrEnt;
static VEC(StrEnt) strlits, cstrs;

// a string value with the layout of CS_STRLIT: { rc = -1, len, hash, bytes, 0 }
int strlit_label(const char *s, int len) {
    for (int i = 0; i < strlits.len; i++)
        if (strlits.data[i].len == len && memcmp(strlits.data[i].s, s, (size_t)len) == 0) return strlits.data[i].label;
    Bytes *d = &segs[SEG_DATA];
    bytes_align(d, 8);
    int l = new_label();
    bind_label_at(l, SEG_DATA, d->len);
    put64(d, (uint64_t)-1);
    put64(d, (uint64_t)len);
    put64(d, 0);
    bytes_put(d, s, len);
    put8(d, 0);
    StrEnt e = { s, len, l };
    vec_push(strlits, e);
    return l;
}

// plain bytes followed by a 0, read-only
int cstr_label(const char *s, int len) {
    for (int i = 0; i < cstrs.len; i++)
        if (cstrs.data[i].len == len && memcmp(cstrs.data[i].s, s, (size_t)len) == 0) return cstrs.data[i].label;
    Bytes *d = &segs[SEG_RO];
    int l = new_label();
    bind_label_at(l, SEG_RO, d->len);
    bytes_put(d, s, len);
    put8(d, 0);
    StrEnt e = { s, len, l };
    vec_push(cstrs, e);
    return l;
}

// a word in a data segment that holds the address of a label
void put_addr(int seg, int label) {
    Bytes *d = &segs[seg];
    if (label < 0) { put64(d, 0); return; }
    fixup(FX_ABS64, seg, d->len, label, 0);
    put64(d, 0);
}

int const_label(uint64_t bits, int size) {
    static VEC(uint64_t) vals;
    static VEC(int) labs;
    for (int i = 0; i < vals.len; i++) if (vals.data[i] == bits && label_off(labs.data[i]) % 16 == 0) return labs.data[i];
    Bytes *d = &segs[SEG_RO];
    bytes_align(d, 16);
    int l = new_label();
    bind_label_at(l, SEG_RO, d->len);
    put64(d, bits);
    put64(d, size == 16 ? bits : 0);
    vec_push(vals, bits);
    vec_push(labs, l);
    return l;
}

// ---------------------------------------------------------------- per-type descriptors

static TypeVec td_queue;

// The order and the text that a type of the program gives itself by listing `Ordered` or
// `Printable`: functions of the program (instances of `__order` and `__text` in the prelude)
// that call its `less` and `to_text`. The run-time library calls them when it compares or
// prints a value of the type inside a list, a tuple or a field.
static Func *order_func(Type *t) {
    return t->kind == TY_STRUCT || t->kind == TY_CLASS || t->kind == TY_ENUM ? type_info(t)->order_fn : NULL;
}
static Func *text_func(Type *t) {
    return t->kind == TY_STRUCT || t->kind == TY_CLASS || t->kind == TY_ENUM ? type_info(t)->text_fn : NULL;
}

bool has_cmp(Type *t) {
    switch (t->kind) {
    case TY_CHAR: case TY_STRING: return true;
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) if (!has_cmp(t->args[i])) return false;
        return true;
    case TY_LIST: case TY_ARRAY: return has_cmp(t->elem);
    case TY_STRUCT: case TY_CLASS: case TY_ENUM: return order_func(t) != NULL;
    default: return type_is_number(t);
    }
}

int td_label(Type *t) {
    TL *l = tl(t);
    if (l->td < 0) {
        l->td = new_label();
        vec_push(td_queue, t);
    }
    return l->td;
}

int cls_label(Type *t) {
    TL *l = tl(t);
    if (l->cls < 0) {
        l->cls = new_label();
        td_label(t);
    }
    return l->cls;
}

static int sym(const char *name) {
    static PMap syms;
    const char *k = intern(name);
    int *p = pmap_get(&syms, k);
    if (p) return *p;
    p = xalloc(sizeof(int));
    *p = abs_label(rt_sym(name));
    pmap_put(&syms, k, p);
    return *p;
}
int rt(const char *name) { return sym(name); }

// A function the run time calls with (args...) that goes on to `target(td, args...)`.
// nargs: how many arguments it receives.
static int thunk_at(int l, int td, int nargs, const char *target) {
    bytes_align(CODE, 16);
    bind_label(l);
    static const int regs[] = { RDI, RSI, RDX, RCX, R8 };
    for (int i = nargs; i > 0; i--) {
        if (i == 3) x_mov_rr32(RCX, RDX);       // the `bool q` of show
        else x_mov_rr(regs[i], regs[i - 1]);
    }
    x_lea_label(RDI, td);
    x_jmp(rt(target));
    return l;
}
static int thunk(int td, int nargs, const char *target) { return thunk_at(new_label(), td, nargs, target); }

static int func_label_of(Func *f) { return func_label(f); }

static int kind_of(Type *t) {
    switch (t->kind) {
    case TY_BOOL: return CSN_BOOL;
    case TY_I8: return CSN_I8;
    case TY_I16: return CSN_I16;
    case TY_I32: return CSN_I32;
    case TY_INT: return CSN_I64;
    case TY_U8: return CSN_U8;
    case TY_U16: return CSN_U16;
    case TY_U32: return CSN_U32;
    case TY_U64: return CSN_U64;
    case TY_FLOAT: return CSN_F64;
    case TY_F32: return CSN_F32;
    case TY_CHAR: return CSN_CHAR;
    case TY_STRING: return CSN_STR;
    case TY_LIST: return CSN_LIST;
    case TY_MAP: return CSN_MAP;
    case TY_SET: return CSN_SET;
    case TY_FUNC: return CSN_FUNC;
    case TY_STREAM: return CSN_STREAM;
    case TY_MUTEX: return CSN_MUTEX;
    case TY_ATOMIC: return CSN_ATOMIC;
    case TY_TASK: return CSN_TASK;
    case TY_CHANNEL: return CSN_CHAN;
    case TY_WEAK: return CSN_WEAK;
    case TY_RANGE: return CSN_RANGE;
    case TY_TUPLE: return CSN_TUPLE;
    case TY_ARRAY: return CSN_ARRAY;
    case TY_STRUCT: return CSN_STRUCT;
    case TY_OPT: return type_opt_is_pointer(t) ? CSN_OPTP : CSN_OPTV;
    case TY_CLASS: return CSN_CLASS;
    case TY_INTERFACE: return CSN_IFACE;
    case TY_ENUM: return type_is_boxed_enum(t) ? CSN_BENUM : CSN_ENUM;
    default: return CSN_I64;
    }
}

static int name_label(const char *s) { return cstr_label(s, (int)strlen(s)); }

// fields array: { off, type, name } for each
static int fields_table(int n, int *off, Type **ft, const char **names) {
    int *nl = xalloc(sizeof(int) * (size_t)(n + 1));
    for (int i = 0; i < n; i++) { td_label(ft[i]); nl[i] = names && names[i] ? name_label(names[i]) : -1; }
    Bytes *d = &segs[SEG_RO];
    bytes_align(d, 8);
    int l = new_label();
    bind_label_at(l, SEG_RO, d->len);
    for (int i = 0; i < n; i++) {
        put64(d, (uint64_t)off[i]);
        put_addr(SEG_RO, td_label(ft[i]));
        put_addr(SEG_RO, nl[i]);
    }
    if (!n) put64(d, 0);
    return l;
}

// the drop and show functions, method table and interface tables of a class
static void class_info(Type *t, int td) {
    TL *l = tl(t);
    TypeInfo *ti = type_info(t);
    int drop = thunk(td, 1, "csn_obj_drop");
    int show = thunk(td, 2, "csn_obj_show");
    Bytes *d = &segs[SEG_RO];
    // method table
    bytes_align(d, 8);
    int vt = new_label();
    bind_label_at(vt, SEG_RO, d->len);
    for (int i = 0; i < ti->nvtable; i++) put_addr(SEG_RO, ti->vtable[i] ? func_label_of(ti->vtable[i]) : -1);
    put64(d, 0);
    // interface tables
    int *tabs = xalloc(sizeof(int) * (size_t)(ti->nifaces + 1));
    for (int i = 0; i < ti->nifaces; i++) {
        TypeInfo *ii = type_info(ti->ifaces[i]);
        tabs[i] = new_label();
        bind_label_at(tabs[i], SEG_RO, d->len);
        for (int k = 0; k < ii->nmethods; k++) {
            Func *impl = NULL;
            for (int q = 0; q < ti->nmethods; q++)
                if (ti->methods[q].name == ii->methods[k].name)
                    impl = ti->methods[q].slot >= 0 ? ti->vtable[ti->methods[q].slot] : ti->methods[q].impl;
            put_addr(SEG_RO, impl ? func_label_of(impl) : -1);
        }
        put64(d, 0);
    }
    int itabs = new_label();
    bind_label_at(itabs, SEG_RO, d->len);
    for (int i = 0; i < ti->nifaces; i++) { put64(d, (uint64_t)ti->ifaces[i]->id); put_addr(SEG_RO, tabs[i]); }
    put64(d, 0); put64(d, 0);
    int parent = ti->parent ? cls_label(ti->parent) : -1;
    int nm = name_label(t->decl->name);
    bytes_align(d, 8);
    bind_label_at(l->cls, SEG_RO, d->len);
    put_addr(SEG_RO, parent);
    put_addr(SEG_RO, nm);
    put_addr(SEG_RO, drop);
    put_addr(SEG_RO, show);
    put_addr(SEG_RO, vt);
    put_addr(SEG_RO, itabs);
    put64(d, (uint64_t)ti->nifaces);
    put64(d, (uint64_t)l->objsize);
}

// A struct or enum held in an interface value lives in a counted box { cs_obj hdr; T v; }.
static void box_info(Type *t, int td) {
    TL *l = tl(t);
    TypeInfo *ti = type_info(t);
    // drop: release the value at offset 16
    bytes_align(CODE, 16);
    int drop = new_label();
    bind_label(drop);
    x_lea(RSI, mb(RDI, CSN_OBJ_HDR));
    x_lea_label(RDI, td);
    x_jmp(rt("csn_g_release"));
    int show = thunk(td, 2, "csn_box_show");
    Bytes *d = &segs[SEG_RO];
    bytes_align(d, 8);
    int *tabs = xalloc(sizeof(int) * (size_t)(ti->nifaces + 1));
    for (int i = 0; i < ti->nifaces; i++) {
        Type *it = ti->ifaces[i];
        TypeInfo *ii = type_info(it);
        int *fns = xalloc(sizeof(int) * (size_t)(ii->nmethods + 1));
        for (int k = 0; k < ii->nmethods; k++) {
            Func *impl = NULL;
            for (int q = 0; q < ti->nmethods; q++) if (ti->methods[q].name == ii->methods[k].name) impl = ti->methods[q].impl;
            fns[k] = impl ? box_thunk(impl) : -1;
        }
        tabs[i] = new_label();
        bind_label_at(tabs[i], SEG_RO, d->len);
        for (int k = 0; k < ii->nmethods; k++) put_addr(SEG_RO, fns[k]);
        put64(d, 0);
    }
    int itabs = new_label();
    bind_label_at(itabs, SEG_RO, d->len);
    for (int i = 0; i < ti->nifaces; i++) { put64(d, (uint64_t)ti->ifaces[i]->id); put_addr(SEG_RO, tabs[i]); }
    put64(d, 0); put64(d, 0);
    int nm = name_label(t->decl->name);
    bytes_align(d, 8);
    bind_label_at(l->cls, SEG_RO, d->len);
    put64(d, 0);
    put_addr(SEG_RO, nm);
    put_addr(SEG_RO, drop);
    put_addr(SEG_RO, show);
    put64(d, 0);
    put_addr(SEG_RO, itabs);
    put64(d, (uint64_t)ti->nifaces);
    put64(d, (uint64_t)al(CSN_OBJ_HDR + l->size, l->align > 8 ? l->align : 8));
}

static void emit_td(Type *t) {
    TL *l = tl(t);
    int td = l->td;
    bool m = managed(t);
    bool cmp = has_cmp(t);
    bool str = t == t_string;       // (its entries go straight to the string functions)
    int th_ret = str ? rt("csn_str_tretain") : m ? thunk(td, 1, "csn_g_retain") : -1;
    int th_rel = str ? rt("csn_str_trelease") : m ? thunk(td, 1, "csn_g_release") : -1;
    int th_eq = str ? rt("csn_str_teq") : thunk(td, 2, "csn_g_eq");
    int th_hash = str ? rt("csn_str_thash") : thunk(td, 1, "csn_g_hash");
    int th_show = thunk(td, 3, "csn_g_show");
    int th_cmp = str ? rt("csn_str_tcmp") : cmp ? thunk(td, 2, "csn_g_cmp") : -1;
    int elem = -1, val = -1, name = -1, fields = -1, cases = -1;
    int cmpfn = order_func(t) ? func_label_of(order_func(t)) : -1, showfn = text_func(t) ? func_label_of(text_func(t)) : -1;
    int64_t nfields = 0, ncases = 0;
    switch (t->kind) {
    case TY_LIST: case TY_SET: case TY_STREAM: elem = td_label(t->elem); break;
    case TY_MAP: elem = td_label(t->elem); val = td_label(t->val); break;
    case TY_OPT: elem = td_label(t->elem); break;
    case TY_ARRAY: elem = td_label(t->elem); nfields = t->alen; break;
    case TY_TUPLE: nfields = t->nargs; fields = fields_table(t->nargs, l->foff, t->args, NULL); break;
    case TY_STRUCT: case TY_CLASS: {
        TypeInfo *ti = type_info(t);
        Type **ft = xalloc(sizeof(Type *) * (size_t)(ti->nfields + 1));
        const char **nm = xalloc(sizeof(char *) * (size_t)(ti->nfields + 1));
        for (int i = 0; i < ti->nfields; i++) { ft[i] = ti->fields[i].type; nm[i] = ti->fields[i].name; }
        nfields = ti->nfields;
        fields = fields_table(ti->nfields, l->foff, ft, nm);
        name = name_label(t->decl->name);
        if (t->kind == TY_CLASS) { cls_label(t); class_info(t, td); }
        else if (ti->nifaces) { cls_label(t); box_info(t, td); }
        break;
    }
    case TY_ENUM: {
        TypeInfo *ti = type_info(t);
        name = name_label(t->decl->name);
        ncases = ti->ncases;
        int *cf = xalloc(sizeof(int) * (size_t)(ti->ncases + 1));
        bool boxed = type_is_boxed_enum(t);
        for (int i = 0; i < ti->ncases; i++) {
            Case *c = &ti->cases[i];
            if (!boxed) { cf[i] = -1; continue; }
            Type **ft = xalloc(sizeof(Type *) * (size_t)(c->nfields + 1));
            for (int k = 0; k < c->nfields; k++) ft[k] = c->fields[k].type;
            cf[i] = fields_table(c->nfields, l->coff[i], ft, NULL);
        }
        int *cn = xalloc(sizeof(int) * (size_t)(ti->ncases + 1));
        for (int i = 0; i < ti->ncases; i++) cn[i] = name_label(ti->cases[i].name);
        Bytes *d = &segs[SEG_RO];
        bytes_align(d, 8);
        cases = new_label();
        bind_label_at(cases, SEG_RO, d->len);
        for (int i = 0; i < ti->ncases; i++) {
            put_addr(SEG_RO, cn[i]);
            put64(d, boxed ? (uint64_t)ti->cases[i].nfields : 0);
            put_addr(SEG_RO, cf[i]);
        }
        if (ti->nifaces) { cls_label(t); box_info(t, td); }
        break;
    }
    default: break;
    }
    Bytes *d = &segs[SEG_RO];
    bytes_align(d, 8);
    bind_label_at(td, SEG_RO, d->len);
    put64(d, (uint64_t)(t->kind == TY_CLASS || type_is_boxed_enum(t) ? 8 : l->size));
    put_addr(SEG_RO, th_ret);
    put_addr(SEG_RO, th_rel);
    put_addr(SEG_RO, th_eq);
    put_addr(SEG_RO, th_hash);
    put_addr(SEG_RO, th_show);
    put_addr(SEG_RO, th_cmp);
    put64(d, (uint64_t)kind_of(t));
    put_addr(SEG_RO, elem);
    put_addr(SEG_RO, val);
    put_addr(SEG_RO, name);
    put64(d, (uint64_t)nfields);
    put_addr(SEG_RO, fields);
    put64(d, (uint64_t)ncases);
    put_addr(SEG_RO, cases);
    put_addr(SEG_RO, cmpfn);
    put_addr(SEG_RO, l->cls);
    put64(d, (uint64_t)l->voff);
    put64(d, (uint64_t)l->objsize);
    put_addr(SEG_RO, showfn);
}

// A record descriptor for fields at the given offsets (closure captures).
int record_td(int n, int *off, Type **ft) {
    int fields = fields_table(n, off, ft, NULL);
    Bytes *d = &segs[SEG_RO];
    bytes_align(d, 8);
    int l = new_label();
    bind_label_at(l, SEG_RO, d->len);
    for (int i = 0; i < 7; i++) put64(d, 0);
    put64(d, CSN_RECORD);
    put64(d, 0); put64(d, 0); put64(d, 0);
    put64(d, (uint64_t)n);
    put_addr(SEG_RO, fields);
    for (int i = 0; i < 7; i++) put64(d, 0);
    return l;
}

void rec_drop_thunk_at(int label, int rec) { thunk_at(label, rec, 1, "csn_rec_drop"); }

// boxed enum cases without data: one shared constant block each
int enum_const_label(Type *t, int idx) {
    TL *l = tl(t);
    if (!l->consts) {
        l->consts = xalloc(sizeof(int) * (size_t)(l->ncase + 1));
        for (int i = 0; i < l->ncase; i++) l->consts[i] = -1;
    }
    if (l->consts[idx] < 0) {
        Bytes *d = &segs[SEG_DATA];
        bytes_align(d, 16);
        l->consts[idx] = new_label();
        bind_label_at(l->consts[idx], SEG_DATA, d->len);
        put64(d, (uint64_t)-1);
        put64(d, (uint64_t)idx);
    }
    return l->consts[idx];
}

void emit_type_tables(void) {
    for (int i = 0; i < td_queue.len; i++) emit_td(td_queue.data[i]);
}
