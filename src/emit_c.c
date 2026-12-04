// Code generator: turns the checked program into one C file.
//
// Ownership rule used throughout: evaluating an expression gives an *owned* value
// (the caller must release it or hand it on). Function arguments are handed to the
// callee, which releases its parameters when it returns. Run-time library functions
// only borrow what they are given.
//
// Order of evaluation. C does not say in which order the arguments of a call (or the
// two operands of `+`) are worked out, and compilers differ. Many of the calls below
// have arguments with effects that show in the output: they number temporaries (tmpn),
// register types whose helpers are written later (need, through ctype, td, hname, ...),
// or write lines. So arguments with effects are worked out in separate statements,
// never inside one call, so the output does not depend on the C compiler. Where there
// are several, they are worked out from the last argument to the first: that is the
// order GCC uses, and the output stays what GCC has always produced (the assembly
// version of this file works in that order too).
#include "core.h"

extern Func *init_func;

// An obligation is tested at run time unless it was proved (or --checked asks for every test anyway).
static bool chk(CExpr *e) { return e->checked && !(e->proved && !opt_checked); }

static SB s_fwd, s_defs, s_protos, s_lits, s_statics, s_helpers, s_fprotos, s_funcs, s_leaks;
static SB *o;                       // where statements currently go
static int tmp_counter, loop_counter;
static Func *fn;

static char *tmpn(void) { return xfmt("e%d", ++tmp_counter); }

static void line(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static void line(const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    char *buf = malloc((size_t)n + 1);
    vsnprintf(buf, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    sb_putn(o, buf, (size_t)n);
    sb_putc(o, '\n');
    free(buf);
}

// ---------------------------------------------------------------- locations and text literals

static VEC(Loc) locs;
static VEC(const char *) loc_fns;        // for each of them, the function it is in, as a stop names it
static int locid(Loc l) {
    for (int i = locs.len - 1; i >= 0 && i >= locs.len - 8; i--)
        if (locs.data[i].file == l.file && locs.data[i].line == l.line && locs.data[i].col == l.col) return i;
    vec_push(locs, l);
    vec_push(loc_fns, func_shown(fn));
    return locs.len - 1;
}

static const char *ctype(Type *t);

// With `--trace`, a call notes the place it is made from for as long as it runs, so that a stop
// can say which calls led to it. The arguments are worked out before the note is made: a call
// among them is not a call made from inside this one. A call that may fail the `requires` of
// its callee notes its place for the callee to take, with or without `--trace` (req_noted).
static char *traced(Type *rt, CExpr *e, char *call) {
    bool tr = opt_trace && !(fn && fn == test_runner);     // a test is where the calls start, as `main` is
    bool rq = req_noted(e);
    if (!tr && !rq) return call;
    int loc = locid(e->loc);
    const char *in = tr && rq ? xfmt("CS_TRACE_IN(%d); CS_REQ_FROM(%d);", loc, loc) : tr ? xfmt("CS_TRACE_IN(%d);", loc) : xfmt("CS_REQ_FROM(%d);", loc);
    const char *out = tr ? " CS_TRACE_OUT();" : "";
    if (rt == t_void) return xfmt("({ %s %s;%s })", in, call, out);
    char *r = tmpn();
    return xfmt("({ %s %s %s = %s;%s %s; })", in, ctype(rt), r, call, out, r);
}

static char *c_escape(const char *s, int len) {
    SB b = {0};
    for (int i = 0; i < len; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c >= 32 && c < 127 && c != '"' && c != '\\' && c != '?') sb_putc(&b, (char)c);
        else sb_printf(&b, "\\%03o", c);
    }
    return xstrndup(b.data ? b.data : "", b.len);
}

typedef struct { const char *s; int len; int id; } Lit;
static VEC(Lit) lits;
static char *strlit(const char *s, int len) {
    if (len == 0) return "cs_empty_str";
    for (int i = 0; i < lits.len; i++)
        if (lits.data[i].len == len && memcmp(lits.data[i].s, s, (size_t)len) == 0) return xfmt("((cs_str *)&s%d)", lits.data[i].id);
    Lit l = { s, len, lits.len };
    vec_push(lits, l);
    sb_printf(&s_lits, "CS_STRLIT(s%d, %d, \"%s\");\n", l.id, len, c_escape(s, len));
    return xfmt("((cs_str *)&s%d)", l.id);
}

// ---------------------------------------------------------------- types

static TypeVec needed;
static const char *ctype(Type *t);

static bool is_struct_like(Type *t) {
    switch (t->kind) {
    case TY_TUPLE: case TY_STRUCT: case TY_CLASS: case TY_ARRAY: return true;
    case TY_OPT: return !type_opt_is_pointer(t);
    case TY_ENUM: return type_is_boxed_enum(t);
    default: return false;
    }
}

static void need(Type *t) {
    if (t->emit_state & 1) return;
    t->emit_state |= 1;
    vec_push(needed, t);
    if (is_struct_like(t)) sb_printf(&s_fwd, "typedef struct T%d T%d;\n", t->id, t->id);
}

static const char *ctype(Type *t) {
    switch (t->kind) {
    case TY_VOID: return "void";
    case TY_BOOL: return "bool";
    case TY_INT: return "int64_t";
    case TY_I8: return "int8_t";
    case TY_I16: return "int16_t";
    case TY_I32: return "int32_t";
    case TY_U8: return "uint8_t";
    case TY_U16: return "uint16_t";
    case TY_U32: return "uint32_t";
    case TY_U64: return "uint64_t";
    case TY_FLOAT: return "double";
    case TY_F32: return "float";
    case TY_CHAR: return "uint32_t";
    case TY_STRING: return "cs_str *";
    case TY_LIST: need(t); return "cs_list *";
    case TY_MAP: case TY_SET: need(t); return "cs_map *";
    case TY_FUNC: return "cs_closure *";
    case TY_STREAM: return "cs_gen *";
    case TY_FOREIGN: return t->decl->foreign == FOREIGN_CPP ? "cs_foreign *" : t->decl->foreign_raw;
    case TY_PY: return "PyObject *";
    case TY_WEAK: return "cs_weak *";
    case TY_MUTEX: return "cs_mutex *";
    case TY_ATOMIC: return "cs_atomic *";
    case TY_TASK: return "cs_task *";
    case TY_CHANNEL: return "cs_chan *";
    case TY_RANGE: return "cs_range";
    case TY_TUPLE: case TY_STRUCT: case TY_ARRAY: need(t); return xfmt("T%d", t->id);
    case TY_OPT: need(t); return type_opt_is_pointer(t) ? ctype(t->elem) : xfmt("T%d", t->id);
    case TY_CLASS: need(t); return xfmt("T%d *", t->id);
    case TY_ENUM: need(t); return type_is_boxed_enum(t) ? xfmt("T%d *", t->id) : "int32_t";
    case TY_INTERFACE: need(t); return "cs_iface";
    default: return "int64_t";
    }
}

static bool managed(Type *t) { return t->kind != TY_ERROR && type_is_managed(t); }
static bool is_scalar(Type *t) {
    return type_is_number(t) || t->kind == TY_BOOL || t->kind == TY_CHAR || (t->kind == TY_ENUM && !type_is_boxed_enum(t));
}

static const char *hname(Type *t, const char *what) { need(t); return xfmt("%s_%d", what, t->id); }
static const char *td(Type *t) { need(t); return xfmt("&td_%d", t->id); }
static const char *map_tds(Type *mt) {
    if (mt->kind == TY_SET) return xfmt("%s, NULL", td(mt->elem));
    const char *v = td(mt->val);
    const char *k = td(mt->elem);
    return xfmt("%s, %s", k, v);
}

static char *retain_x(Type *t, const char *v) { return managed(t) ? xfmt("%s(%s)", hname(t, "ret"), v) : (char *)v; }
static char *release_s(Type *t, const char *v) { return managed(t) ? xfmt("%s(%s);", hname(t, "rel"), v) : ""; }

static const char *zero(Type *t) {
    if (is_scalar(t)) return "0";
    if (t->kind == TY_RANGE || t->kind == TY_INTERFACE || t->kind == TY_TUPLE || t->kind == TY_STRUCT || t->kind == TY_ARRAY) return "{0}";
    if (t->kind == TY_OPT && !type_opt_is_pointer(t)) return "{0}";
    return "NULL";
}

static const char *int_min(Type *t) {
    switch (t->kind) {
    case TY_I8: return "INT8_MIN";
    case TY_I16: return "INT16_MIN";
    case TY_I32: return "INT32_MIN";
    default: return "INT64_MIN";
    }
}
static const char *uint_of(Type *t) {
    switch (type_bits(t)) {
    case 8: return "uint8_t";
    case 16: return "uint16_t";
    case 32: return "uint32_t";
    default: return "uint64_t";
    }
}

// ---- struct definitions, in an order where everything held by value comes first

static void define_type(Type *t);
static void define_dep(Type *t) {
    if (t->kind == TY_TUPLE || t->kind == TY_STRUCT || t->kind == TY_ARRAY || (t->kind == TY_OPT && !type_opt_is_pointer(t))) define_type(t);
    else (void)ctype(t);
}

static void define_type(Type *t) {
    if (t->emit_state & 2) return;
    t->emit_state |= 2;
    need(t);
    SB b = {0};
    switch (t->kind) {
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) define_dep(t->args[i]);
        sb_printf(&b, "struct T%d {", t->id);
        for (int i = 0; i < t->nargs; i++) sb_printf(&b, " %s f%d;", ctype(t->args[i]), i);
        sb_puts(&b, " };\n");
        break;
    case TY_ARRAY:
        // an array is its elements side by side, inside a struct so that C copies it as one value
        define_dep(t->elem);
        sb_printf(&b, "struct T%d { %s e[%lld]; };\n", t->id, ctype(t->elem), (long long)t->alen);
        break;
    case TY_OPT:
        if (type_opt_is_pointer(t)) { define_dep(t->elem); return; }
        define_dep(t->elem);
        sb_printf(&b, "struct T%d { bool has; %s v; };\n", t->id, ctype(t->elem));
        break;
    case TY_STRUCT: case TY_CLASS: {
        TypeInfo *ti = type_info(t);
        for (int i = 0; i < ti->nfields; i++) define_dep(ti->fields[i].type);
        sb_printf(&b, "struct %sT%d {", t->kind == TY_CLASS ? "__attribute__((may_alias)) " : "", t->id);
        if (t->kind == TY_CLASS) sb_puts(&b, " cs_obj hdr;");
        for (int i = 0; i < ti->nfields; i++) sb_printf(&b, " %s f%d;", ctype(ti->fields[i].type), i);
        if (t->kind == TY_STRUCT && ti->nfields == 0) sb_puts(&b, " char unused_;");
        sb_puts(&b, " };\n");
        break;
    }
    case TY_ENUM: {
        if (!type_is_boxed_enum(t)) return;
        TypeInfo *ti = type_info(t);
        for (int i = 0; i < ti->ncases; i++)
            for (int k = 0; k < ti->cases[i].nfields; k++) define_dep(ti->cases[i].fields[k].type);
        sb_printf(&b, "struct T%d { int64_t rc; int32_t tag; union {", t->id);
        for (int i = 0; i < ti->ncases; i++) {
            if (!ti->cases[i].nfields) continue;
            sb_puts(&b, " struct {");
            for (int k = 0; k < ti->cases[i].nfields; k++) sb_printf(&b, " %s f%d;", ctype(ti->cases[i].fields[k].type), k);
            sb_printf(&b, " } c%d;", i);
        }
        sb_puts(&b, " } u; };\n");
        break;
    }
    default:
        return;
    }
    sb_puts(&s_defs, sb_str(&b));
}

// ---------------------------------------------------------------- per-type helper functions

// The order and the text that a type of the program gives itself by listing `Ordered` or
// `Printable`: functions of the program (instances of `__order` and `__text` in the prelude)
// that call its `less` and `to_text`. Comparing and printing a list, a tuple or a field of the
// type goes through them.
static Func *order_func(Type *t) {
    return t->kind == TY_STRUCT || t->kind == TY_CLASS || t->kind == TY_ENUM ? type_info(t)->order_fn : NULL;
}
static Func *text_func(Type *t) {
    return t->kind == TY_STRUCT || t->kind == TY_CLASS || t->kind == TY_ENUM ? type_info(t)->text_fn : NULL;
}

static bool has_cmp(Type *t) {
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

// A struct or enum that provides interfaces: held in an interface variable, it lives in a counted
// box, whose methods pass the value on (a struct by its address, an enum as a value of its own).
static void gen_box(Type *t, TypeInfo *ti, SB *p, SB *h, int N, const char *CT) {
    sb_printf(p, "struct B%d { cs_obj hdr; %s v; };\nstatic const cs_class cls_%d;\n", N, CT, N);
    if (opt_leak_check) {
        sb_printf(p, "static int64_t cs_live_%d;\n", N);
        sb_printf(&s_leaks, "    { \"%s (as an interface value)\", &cs_live_%d },\n", type_str(t), N);
    }
    sb_printf(h, "static void dropbox_%d(void *o_) { struct B%d *x = o_; (void)x; %s }\n", N, N, release_s(t, "x->v"));
    sb_printf(h, "static void showbox_%d(cs_buf *b, void *o_) { struct B%d *x = o_; show_%d(b, x->v, true); }\n", N, N, N);
    for (int i = 0; i < ti->nifaces; i++) {
        Type *it = ti->ifaces[i];
        TypeInfo *ii = type_info(it);
        for (int k = 0; k < ii->nmethods; k++) {
            Func *impl = NULL;
            for (int q = 0; q < ti->nmethods; q++) if (ti->methods[q].name == ii->methods[k].name) impl = ti->methods[q].impl;
            if (!impl) continue;
            sb_printf(h, "static %s bthunk_%d_%d_%d(void *o_", ctype(impl->ret), N, it->id, k);
            for (int a = 0; a < impl->nparams; a++) sb_printf(h, ", %s %sa%d", ctype(impl->params[a]->type), impl->params[a]->is_ref ? "*" : "", a);
            sb_printf(h, ") { struct B%d *x = o_; ", N);
            if (impl->ret != t_void) sb_printf(h, "%s r = ", ctype(impl->ret));
            sb_printf(h, "%s(%s", impl->cname, t->kind == TY_STRUCT ? "&x->v" : retain_x(t, "x->v"));
            for (int a = 0; a < impl->nparams; a++) sb_printf(h, ", a%d", a);
            sb_printf(h, "); cs_obj_release(o_); %s }\n", impl->ret != t_void ? "return r;" : "");
        }
        sb_printf(h, "static const void *const itab_%d_%d[] = {", N, it->id);
        for (int k = 0; k < ii->nmethods; k++) sb_printf(h, " (const void *)bthunk_%d_%d_%d,", N, it->id, k);
        sb_puts(h, " 0 };\n");
    }
    sb_printf(h, "static const cs_itab_entry itabs_%d[] = {", N);
    for (int i = 0; i < ti->nifaces; i++) sb_printf(h, " { %d, itab_%d_%d },", ti->ifaces[i]->id, N, ti->ifaces[i]->id);
    sb_puts(h, " { 0, 0 } };\n");
    sb_printf(h, "static const cs_class cls_%d = { NULL, \"%s\", dropbox_%d, showbox_%d, NULL, itabs_%d, %d, sizeof(struct B%d)%s };\n", N, t->decl->name, N, N, N, ti->nifaces, N, opt_leak_check ? xfmt(", &cs_live_%d", N) : "");
}

static void gen_helpers(Type *t) {
    int N = t->id;
    const char *CT = ctype(t);
    SB *h = &s_helpers, *p = &s_protos;
    bool m = managed(t);
    define_type(t);
    if (m) {
        sb_printf(p, "static %s ret_%d(%s v);\nstatic void rel_%d(%s v);\n", CT, N, CT, N, CT);
    }
    sb_printf(p, "static bool eq_%d(%s a, %s b);\nstatic uint64_t hash_%d(%s v);\nstatic void show_%d(cs_buf *b, %s v, bool q);\n", N, CT, CT, N, CT, N, CT);
    bool cmp = has_cmp(t);
    if (cmp) sb_printf(p, "static int cmp_%d(%s a, %s b);\n", N, CT, CT);
    sb_printf(p, "static const cs_tdesc td_%d;\n", N);

    SB ret = {0}, rel = {0}, eq = {0}, hash = {0}, show = {0}, cm = {0};
    switch (t->kind) {
    case TY_BOOL:
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)v);");
        sb_puts(&show, "cs_show_bool(b, v);");
        break;
    case TY_INT: case TY_I8: case TY_I16: case TY_I32: case TY_U8: case TY_U16: case TY_U32: case TY_U64:
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)v);");
        sb_puts(&show, t->kind == TY_U64 ? "cs_show_u64(b, v);" : "cs_show_int(b, (int64_t)v);");
        sb_puts(&cm, "return (a > b) - (a < b);");
        break;
    case TY_FLOAT: case TY_F32:
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "double d = (double)v; if (d == 0) d = 0; uint64_t u; memcpy(&u, &d, 8); return cs_hash_u64(u);");
        sb_puts(&show, "cs_show_float(b, (double)v);");
        sb_puts(&cm, "return (a > b) - (a < b);");
        break;
    case TY_CHAR:
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)v);");
        sb_puts(&show, "cs_show_char(b, v, q);");
        sb_puts(&cm, "return (a > b) - (a < b);");
        break;
    case TY_STRING:
        sb_puts(&ret, "return cs_str_retain(v);");
        sb_puts(&rel, "cs_str_release(v);");
        sb_puts(&eq, "return cs_str_eq(a, b);");
        sb_puts(&hash, "return cs_str_hash(v);");
        sb_puts(&show, "cs_show_str(b, v, q);");
        sb_puts(&cm, "return cs_str_cmp(a, b);");
        break;
    case TY_LIST: {
        const char *e = td(t->elem);
        sb_puts(&ret, "return cs_list_retain(v);");
        sb_printf(&rel, "cs_list_release(v, %s);", e);
        sb_printf(&eq, "return cs_list_eq(a, b, %s);", e);
        sb_printf(&hash, "return cs_list_hash(v, %s);", e);
        sb_printf(&show, "cs_list_show(b, v, %s);", e);
        if (cmp) sb_printf(&cm, "return cs_list_cmp(a, b, %s);", e);
        break;
    }
    case TY_ARRAY: {
        Type *et = t->elem;
        long long n = (long long)t->alen;
        if (managed(et)) {
            sb_printf(&ret, "for (int64_t i = 0; i < %lld; i++) %s(v.e[i]); return v;", n, hname(et, "ret"));
            sb_printf(&rel, "for (int64_t i = 0; i < %lld; i++) %s(v.e[i]);", n, hname(et, "rel"));
        }
        sb_printf(&eq, "for (int64_t i = 0; i < %lld; i++) if (!%s(a.e[i], b.e[i])) return false; return true;", n, hname(et, "eq"));
        sb_printf(&hash, "uint64_t h = 0x9e3779b97f4a7c15ull; for (int64_t i = 0; i < %lld; i++) h = cs_hash_u64(h ^ %s(v.e[i])); return h;", n, hname(et, "hash"));
        sb_printf(&show, "cs_buf_putc(b, '['); for (int64_t i = 0; i < %lld; i++) { if (i) cs_buf_puts(b, \", \"); %s(b, v.e[i], true); } cs_buf_putc(b, ']');", n, hname(et, "show"));
        if (cmp) sb_printf(&cm, "for (int64_t i = 0; i < %lld; i++) { int c = %s(a.e[i], b.e[i]); if (c) return c; } return 0;", n, hname(et, "cmp"));
        break;
    }
    case TY_MAP: case TY_SET: {
        const char *d = map_tds(t);
        sb_puts(&ret, "return cs_map_retain(v);");
        sb_printf(&rel, "cs_map_release(v, %s);", d);
        sb_printf(&eq, "return cs_map_eq(a, b, %s);", d);
        sb_printf(&hash, "return cs_map_hash(v, %s);", d);
        sb_printf(&show, "cs_map_show(b, v, %s);", d);
        break;
    }
    case TY_FUNC:
        sb_puts(&ret, "return cs_clo_retain(v);");
        sb_puts(&rel, "cs_clo_release(v);");
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)(uintptr_t)v);");
        sb_puts(&show, "cs_buf_puts(b, \"<function>\");");
        break;
    case TY_WEAK:
        sb_puts(&ret, "return cs_weak_retain(v);");
        sb_puts(&rel, "cs_weak_release(v);");
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)(uintptr_t)v);");
        sb_puts(&show, "cs_buf_puts(b, v && v->obj ? \"<weak>\" : \"none\");");
        break;
    case TY_PY:
        sb_puts(&ret, "return cs_py_retain(v);");
        sb_puts(&rel, "cs_py_release(v);");
        sb_puts(&eq, "return cs_py_eq(a, b);");
        sb_puts(&hash, "return cs_py_hash(v);");
        sb_puts(&show, "cs_py_show(b, v, q);");
        break;
    case TY_FOREIGN:
        if (m) {
            sb_puts(&ret, "return cs_foreign_retain(v);");
            sb_puts(&rel, "cs_foreign_release(v);");
            sb_puts(&eq, "return a == b;");
            sb_puts(&hash, "return cs_hash_u64((uint64_t)(uintptr_t)v);");
        } else {
            sb_puts(&eq, "return memcmp(&a, &b, sizeof a) == 0;");
            sb_puts(&hash, "return cs_hash_bytes((const uint8_t *)&v, (int64_t)sizeof v);");
        }
        sb_printf(&show, "cs_buf_puts(b, \"<%s>\");", t->decl->name);
        break;
    case TY_MUTEX: case TY_ATOMIC: case TY_TASK: case TY_CHANNEL: {
        const char *k = t->kind == TY_MUTEX ? "mutex" : t->kind == TY_ATOMIC ? "atomic" : t->kind == TY_TASK ? "task" : "chan";
        sb_printf(&ret, "return cs_%s_retain(v);", k);
        sb_printf(&rel, "cs_%s_release(v);", k);
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)(uintptr_t)v);");
        sb_printf(&show, "cs_buf_puts(b, \"<%s>\");", t->kind == TY_CHANNEL ? "channel" : k);
        break;
    }
    case TY_STREAM:
        sb_puts(&ret, "return cs_gen_retain(v);");
        sb_puts(&rel, "cs_gen_release(v);");
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)(uintptr_t)v);");
        sb_puts(&show, "cs_buf_puts(b, \"<stream>\");");
        break;
    case TY_RANGE:
        sb_puts(&eq, "return a.lo == b.lo && a.hi == b.hi;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)v.lo * 31u + (uint64_t)v.hi);");
        sb_puts(&show, "cs_show_int(b, v.lo); cs_buf_puts(b, \"..\"); cs_show_int(b, v.hi);");
        break;
    case TY_TUPLE: case TY_STRUCT: {
        TypeInfo *ti = t->kind == TY_STRUCT ? type_info(t) : NULL;
        int n = ti ? ti->nfields : t->nargs;
        sb_puts(&eq, "return true");
        sb_puts(&hash, "uint64_t h = 0x9e3779b97f4a7c15ull;");
        if (ti) sb_printf(&show, "cs_buf_puts(b, \"%s{\");", t->decl->name);
        else sb_puts(&show, "cs_buf_putc(b, '(');");
        for (int i = 0; i < n; i++) {
            Type *ft = ti ? ti->fields[i].type : t->args[i];
            if (managed(ft)) {
                sb_printf(&ret, "%s(v.f%d); ", hname(ft, "ret"), i);
                sb_printf(&rel, "%s(v.f%d); ", hname(ft, "rel"), i);
            }
            sb_printf(&eq, " && %s(a.f%d, b.f%d)", hname(ft, "eq"), i, i);
            sb_printf(&hash, " h = cs_hash_u64(h ^ %s(v.f%d));", hname(ft, "hash"), i);
            if (i) sb_puts(&show, " cs_buf_puts(b, \", \");");
            if (ti) sb_printf(&show, " cs_buf_puts(b, \"%s: \");", ti->fields[i].name);
            sb_printf(&show, " %s(b, v.f%d, true);", hname(ft, "show"), i);
            if (cmp && !ti) sb_printf(&cm, "{ int c = %s(a.f%d, b.f%d); if (c) return c; } ", hname(ft, "cmp"), i, i);
        }
        if (ti && ti->nifaces) gen_box(t, ti, p, h, N, CT);
        sb_puts(&ret, "return v;");
        sb_puts(&eq, ";");
        sb_puts(&hash, " return h;");
        sb_puts(&show, ti ? " cs_buf_putc(b, '}');" : " cs_buf_putc(b, ')');");
        if (cmp && !ti) sb_puts(&cm, "return 0;");
        break;
    }
    case TY_OPT: {
        Type *e = t->elem;
        if (type_opt_is_pointer(t)) {
            if (m) {
                sb_printf(&ret, "return %s(v);", hname(e, "ret"));
                sb_printf(&rel, "%s(v);", hname(e, "rel"));
            }
            sb_printf(&eq, "if (!a || !b) return a == b; return %s(a, b);", hname(e, "eq"));
            sb_printf(&hash, "return v ? %s(v) : 7;", hname(e, "hash"));
            sb_printf(&show, "if (!v) cs_buf_puts(b, \"none\"); else %s(b, v, q);", hname(e, "show"));
        } else {
            if (m) {
                sb_printf(&ret, "if (v.has) %s(v.v); return v;", hname(e, "ret"));
                sb_printf(&rel, "if (v.has) %s(v.v);", hname(e, "rel"));
            }
            sb_printf(&eq, "if (!a.has || !b.has) return a.has == b.has; return %s(a.v, b.v);", hname(e, "eq"));
            sb_printf(&hash, "return v.has ? %s(v.v) : 7;", hname(e, "hash"));
            sb_printf(&show, "if (!v.has) cs_buf_puts(b, \"none\"); else %s(b, v.v, q);", hname(e, "show"));
        }
        break;
    }
    case TY_CLASS: {
        TypeInfo *ti = type_info(t);
        sb_printf(&ret, "return (%s)cs_obj_retain((cs_obj *)v);", CT);
        sb_puts(&rel, "cs_obj_release((cs_obj *)v);");
        sb_puts(&eq, "return a == b;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)(uintptr_t)v);");
        sb_puts(&show, "((cs_obj *)v)->cls->show(b, v);");
        // the class's own description: how to drop and show an instance, its method table, its interfaces
        sb_printf(p, "static const cs_class cls_%d;\n", N);
        if (opt_leak_check) {
            sb_printf(p, "static int64_t cs_live_%d;\n", N);
            sb_printf(&s_leaks, "    { \"%s\", &cs_live_%d },\n", type_str(t), N);
        }
        sb_printf(h, "static void drop_%d(void *o_) { %so = o_; (void)o;", N, CT);
        int tail_f = -1;
        for (int i = 0; i < ti->nfields; i++) {
            Type *ft = ti->fields[i].type;
            if (ft->kind == TY_CLASS || (ft->kind == TY_OPT && ft->elem->kind == TY_CLASS)) tail_f = i;
        }
        for (int i = 0; i < ti->nfields; i++)
            if (i != tail_f && managed(ti->fields[i].type)) sb_printf(h, " %s(o->f%d);", hname(ti->fields[i].type, "rel"), i);
        // a long chain of objects is released link by link in cs_obj_release's loop, not by a call per link
        if (tail_f >= 0) sb_printf(h, " cs_obj_tail = (cs_obj *)o->f%d;", tail_f);
        sb_puts(h, " }\n");
        if (ti->text_fn) {
            // the text the class gives itself
            sb_printf(h, "static void showobj_%d(cs_buf *b, void *o_) { %so = o_; cs_str *s_ = %s(%s); cs_show_str(b, s_, false); cs_str_release(s_); }\n",
                      N, CT, ti->text_fn->cname, retain_x(t, "o"));
        } else {
            sb_printf(h, "static void showobj_%d(cs_buf *b, void *o_) { %so = o_; (void)o; cs_buf_puts(b, \"%s{\");", N, CT, t->decl->name);
            for (int i = 0; i < ti->nfields; i++) {
                if (i) sb_puts(h, " cs_buf_puts(b, \", \");");
                sb_printf(h, " cs_buf_puts(b, \"%s: \"); %s(b, o->f%d, true);", ti->fields[i].name, hname(ti->fields[i].type, "show"), i);
            }
            sb_puts(h, " cs_buf_putc(b, '}'); }\n");
        }
        sb_printf(h, "static const void *const vtable_%d[] = {", N);
        for (int i = 0; i < ti->nvtable; i++) sb_printf(h, " (const void *)%s,", ti->vtable[i] ? ti->vtable[i]->cname : "0");
        sb_puts(h, " 0 };\n");
        for (int i = 0; i < ti->nifaces; i++) {
            Type *it = ti->ifaces[i];
            TypeInfo *ii = type_info(it);
            sb_printf(h, "static const void *const itab_%d_%d[] = {", N, it->id);
            for (int k = 0; k < ii->nmethods; k++) {
                Func *impl = NULL;
                for (int q = 0; q < ti->nmethods; q++)
                    if (ti->methods[q].name == ii->methods[k].name)
                        impl = ti->methods[q].slot >= 0 ? ti->vtable[ti->methods[q].slot] : ti->methods[q].impl;
                sb_printf(h, " (const void *)%s,", impl ? impl->cname : "0");
            }
            sb_puts(h, " 0 };\n");
        }
        sb_printf(h, "static const cs_itab_entry itabs_%d[] = {", N);
        for (int i = 0; i < ti->nifaces; i++) sb_printf(h, " { %d, itab_%d_%d },", ti->ifaces[i]->id, N, ti->ifaces[i]->id);
        sb_puts(h, " { 0, 0 } };\n");
        if (ti->parent) need(ti->parent);
        sb_printf(h, "static const cs_class cls_%d = { %s, \"%s\", drop_%d, showobj_%d, vtable_%d, itabs_%d, %d, sizeof(T%d)%s };\n", N,
                  ti->parent ? xfmt("&cls_%d", ti->parent->id) : "NULL", t->decl->name, N, N, N, N, ti->nifaces, N, opt_leak_check ? xfmt(", &cs_live_%d", N) : "");
        break;
    }
    case TY_INTERFACE:
        sb_puts(&ret, "cs_obj_retain(v.obj); return v;");
        sb_puts(&rel, "cs_obj_release(v.obj);");
        sb_puts(&eq, "return a.obj == b.obj;");
        sb_puts(&hash, "return cs_hash_u64((uint64_t)(uintptr_t)v.obj);");
        sb_puts(&show, "v.obj->cls->show(b, v.obj);");
        break;
    case TY_ENUM: {
        TypeInfo *ti = type_info(t);
        if (!type_is_boxed_enum(t)) {
            sb_puts(&eq, "return a == b;");
            sb_puts(&hash, "return cs_hash_u64((uint64_t)v);");
            sb_puts(&show, "switch (v) {");
            for (int i = 0; i < ti->ncases; i++) sb_printf(&show, " case %d: cs_buf_puts(b, \"%s\"); break;", i, ti->cases[i].name);
            sb_puts(&show, " }");
            if (ti->nifaces) gen_box(t, ti, p, h, N, CT);
            break;
        }
        if (ti->nifaces) gen_box(t, ti, p, h, N, CT);
        sb_puts(&ret, "if (v && CS_RC(v) >= 0) CS_RC_INC(v); return v;");
        sb_printf(&rel, "while (v && CS_RC(v) > 0 && CS_RC_DEC0(v)) { %s next_ = NULL; switch (v->tag) {", CT);
        sb_puts(&eq, "if (a == b) return true; if (a->tag != b->tag) return false; switch (a->tag) {");
        sb_puts(&hash, "uint64_t h = cs_hash_u64((uint64_t)v->tag + 1); switch (v->tag) {");
        sb_puts(&show, "switch (v->tag) {");
        for (int i = 0; i < ti->ncases; i++) {
            Case *c = &ti->cases[i];
            sb_printf(&rel, " case %d:", i);
            sb_printf(&eq, " case %d: return true", i);
            sb_printf(&hash, " case %d:", i);
            sb_printf(&show, " case %d: cs_buf_puts(b, \"%s\");", i, c->name);
            if (c->nfields) sb_puts(&show, " cs_buf_putc(b, '(');");
            // a long chain (a list built from cases, a deep tree's spine) must not be released by a call per link
            int tail_k = -1;
            for (int k = 0; k < c->nfields; k++) if (c->fields[k].type == t) tail_k = k;
            for (int k = 0; k < c->nfields; k++) {
                Type *ft = c->fields[k].type;
                if (k == tail_k) sb_printf(&rel, " next_ = v->u.c%d.f%d;", i, k);
                else if (managed(ft)) sb_printf(&rel, " %s(v->u.c%d.f%d);", hname(ft, "rel"), i, k);
                sb_printf(&eq, " && %s(a->u.c%d.f%d, b->u.c%d.f%d)", hname(ft, "eq"), i, k, i, k);
                sb_printf(&hash, " h = cs_hash_u64(h ^ %s(v->u.c%d.f%d));", hname(ft, "hash"), i, k);
                if (k) sb_puts(&show, " cs_buf_puts(b, \", \");");
                sb_printf(&show, " %s(b, v->u.c%d.f%d, true);", hname(ft, "show"), i, k);
            }
            if (c->nfields) sb_puts(&show, " cs_buf_putc(b, ')');");
            sb_puts(&rel, " break;");
            sb_puts(&eq, ";");
            sb_puts(&hash, " break;");
            sb_puts(&show, " break;");
            if (!c->nfields) {
                sb_printf(p, "static T%d T%d_c%d;\n", N, N, i);
                sb_printf(h, "static T%d T%d_c%d = { -1, %d };\n", N, N, i, i);
            }
        }
        sb_printf(&rel, " } cs_small_free(v, sizeof(T%d)); v = next_; }", N);
        sb_puts(&eq, " } return false;");
        sb_puts(&hash, " } return h;");
        sb_puts(&show, " }");
        break;
    }
    default:
        sb_puts(&eq, "return true;");
        sb_puts(&hash, "return 0;");
        sb_puts(&show, "cs_buf_puts(b, \"?\");");
        break;
    }
    if (order_func(t)) {
        cm.len = 0;
        char *rb = retain_x(t, "b");
        char *ra = retain_x(t, "a");
        sb_printf(&cm, "return (int)%s(%s, %s);", order_func(t)->cname, ra, rb);
    }
    if (text_func(t) && t->kind != TY_CLASS) {
        show.len = 0;
        sb_printf(&show, "cs_str *s_ = %s(%s); cs_show_str(b, s_, false); cs_str_release(s_);", text_func(t)->cname, retain_x(t, "v"));
    }
    if (m) {
        sb_printf(h, "static %s ret_%d(%s v) { %s }\n", CT, N, CT, sb_str(&ret));
        sb_printf(h, "static void rel_%d(%s v) { %s }\n", N, CT, sb_str(&rel));
        sb_printf(h, "static void tr_%d(void *p) { ret_%d(*(%s *)p); }\nstatic void tl_%d(void *p) { rel_%d(*(%s *)p); }\n", N, N, CT, N, N, CT);
    }
    sb_printf(h, "static bool eq_%d(%s a, %s b) { %s }\n", N, CT, CT, sb_str(&eq));
    sb_printf(h, "static uint64_t hash_%d(%s v) { %s }\n", N, CT, sb_str(&hash));
    sb_printf(h, "static void show_%d(cs_buf *b, %s v, bool q) { (void)q; %s }\n", N, CT, sb_str(&show));
    if (cmp) sb_printf(h, "static int cmp_%d(%s a, %s b) { %s }\nstatic int tc_%d(const void *a, const void *b) { return cmp_%d(*(%s const *)a, *(%s const *)b); }\n",
                       N, CT, CT, sb_str(&cm), N, N, CT, CT);
    sb_printf(h, "static bool te_%d(const void *a, const void *b) { return eq_%d(*(%s const *)a, *(%s const *)b); }\n", N, N, CT, CT);
    sb_printf(h, "static uint64_t th_%d(const void *a) { return hash_%d(*(%s const *)a); }\n", N, N, CT);
    sb_printf(h, "static void ts_%d(cs_buf *b, const void *a, bool q) { show_%d(b, *(%s const *)a, q); }\n", N, N, CT);
    sb_printf(h, "static const cs_tdesc td_%d = { sizeof(%s), %s, %s, te_%d, th_%d, ts_%d, %s };\n", N, CT,
              m ? xfmt("tr_%d", N) : "0", m ? xfmt("tl_%d", N) : "0", N, N, N, cmp ? xfmt("tc_%d", N) : "0");
}

// ---------------------------------------------------------------- scopes (what to release, and when)

typedef struct { const char *cname; Type *type; } EVar;
typedef struct EScope {
    struct EScope *parent;
    VEC(EVar) vars;
    int kind;        // 0 block, 1 loop body, 2 function
    int loop_id;
} EScope;
static EScope *scope;

static void push_escope(int kind, int loop_id) {
    EScope *s = xalloc(sizeof *s);
    s->parent = scope;
    s->kind = kind;
    s->loop_id = loop_id;
    scope = s;
}
static void scope_add(const char *cname, Type *t) {
    if (!managed(t)) return;
    EVar v = { cname, t };
    vec_push(scope->vars, v);
}
// Something that must happen on every way out of the scope, such as giving a lock back.
static void scope_add_action(const char *code) {
    EVar v = { code, NULL };
    vec_push(scope->vars, v);
}
static const char *evar_release(EVar *v) { return v->type ? release_s(v->type, v->cname) : v->cname; }
static void release_scope(EScope *s) {
    for (int i = s->vars.len - 1; i >= 0; i--) line("%s", evar_release(&s->vars.data[i]));
}
static void pop_escope(bool emit_release) {
    if (emit_release) release_scope(scope);
    scope = scope->parent;
}
static void release_to_function(void) {
    for (EScope *s = scope; s; s = s->parent) {
        release_scope(s);
        if (s->kind == 2) break;
    }
}
static void release_locals_only(void) {
    for (EScope *s = scope; s && s->kind != 2; s = s->parent) release_scope(s);
}
static int release_to_loop(void) {
    for (EScope *s = scope; s; s = s->parent) {
        release_scope(s);
        if (s->kind == 1) return s->loop_id;
        if (s->kind == 2) break;
    }
    return 0;
}

// ---------------------------------------------------------------- expressions

static char *ex(CExpr *e);
static void st_list(CStmt **ss, int n);
bool uq_is_fresh(CExpr *e);           // also used by the native code generator
static void uq_place(CExpr *p);

static const char *cv(CVar *v) { return v->is_ref ? xfmt("(*%s)", v->cname) : v->cname; }

static bool is_lit(CExpr *e) {
    return e->kind == CE_INT || e->kind == CE_FLOAT || e->kind == CE_BOOL || e->kind == CE_NONE || e->kind == CE_STR;
}

static bool is_path(CExpr *e) {
    switch (e->kind) {
    case CE_INT: case CE_FLOAT: case CE_BOOL: case CE_NONE: case CE_STR: case CE_VAR: return true;
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET: case CE_ENUM_GET: case CE_UPCAST: case CE_DOWNCAST:
        return is_path(e->a);
    case CE_INDEX:
        return is_path(e->a) && is_path(e->b);
    default:
        return false;
    }
}

static char *none_x(Type *t) {
    if (type_opt_is_pointer(t)) return xfmt("((%s)NULL)", ctype(t));
    return xfmt("((%s){0})", ctype(t));
}

// In a parallel task: the index must stay in the pass's own stripe, unless that was proved.
static bool par_chk(CExpr *e) { return e->par_check && !(e->par_proved && !opt_checked); }

static char *lit_x(CExpr *e) {
    Type *t = e->type;
    switch (e->kind) {
    case CE_INT:
        if (t->kind == TY_INT) return e->ival == INT64_MIN ? "INT64_MIN" : xfmt("INT64_C(%lld)", (long long)e->ival);
        if (t->kind == TY_U64) return xfmt("UINT64_C(%llu)", (unsigned long long)e->ival);
        if (t->kind == TY_ERROR) return "0";
        return xfmt("((%s)%lldLL)", ctype(t), (long long)e->ival);
    case CE_FLOAT: {
        double d = e->fval;
        const char *v = d != d ? "NAN" : (d - d != 0) ? (d > 0 ? "INFINITY" : "(-INFINITY)") : xfmt("%a", d);
        return t == t_f32 ? xfmt("((float)%s)", v) : (char *)v;
    }
    case CE_BOOL: return e->ival ? "true" : "false";
    case CE_NONE: return none_x(t);
    case CE_STR: return strlit(e->sval, e->slen);
    default: return "0";
    }
}

// A borrowed look at a path: no reference is taken.
static char *peek(CExpr *e) {
    switch (e->kind) {
    case CE_INT: case CE_FLOAT: case CE_BOOL: case CE_NONE: case CE_STR: return lit_x(e);
    case CE_VAR: return (char *)cv(e->var);
    case CE_FIELD:
        if (e->a->type->kind == TY_CLASS) return xfmt("%s->f%d", peek(e->a), e->index);
        return xfmt("%s.f%d", peek(e->a), e->index);
    case CE_TUPLE_GET:
        if (e->a->type->kind == TY_RANGE) return xfmt("%s.%s", peek(e->a), e->index == 0 ? "lo" : "hi");
        return xfmt("%s.f%d", peek(e->a), e->index);
    case CE_OPT_GET:
        return type_opt_is_pointer(e->a->type) ? peek(e->a) : xfmt("%s.v", peek(e->a));
    case CE_ENUM_GET:
        return xfmt("%s->u.c%d.f%d", peek(e->a), e->index, e->index2);
    case CE_UPCAST: case CE_DOWNCAST: {
        char *a = peek(e->a);
        return xfmt("((%s)%s)", ctype(e->type), a);
    }
    case CE_INDEX: {
        char *l = peek(e->a);
        bool is_str = e->a->type == t_string;
        char *i = peek(e->b), *idx;
        int loc = locid(e->loc);
        if (e->a->type->kind == TY_ARRAY) {
            idx = chk(e) ? xfmt("cs_idx(%s, %lld, %d, 2)", i, (long long)e->a->type->alen, loc) : i;
            if (par_chk(e)) idx = xfmt("cs_stripe(%s, %s, %s, %d)", idx, cv(e->var), ex(e->c), loc);
            return xfmt("%s.e[%s]", l, idx);
        }
        if (e->index2) idx = chk(e) ? xfmt("cs_idx_end(%s, %s->len, %d)", i, l, loc) : xfmt("(%s->len - %s)", l, i);
        else idx = chk(e) ? xfmt("cs_idx(%s, %s->len, %d, %s)", i, l, loc, is_str ? "true" : "false") : i;
        if (par_chk(e)) idx = xfmt("cs_stripe(%s, %s, %s, %d)", idx, cv(e->var), ex(e->c), loc);
        if (is_str) return xfmt("%s->d[%s]", l, idx);
        return xfmt("((%s *)%s->data)[%s]", ctype(e->type), l, idx);
    }
    default:
        return "0";
    }
}

// pre runs before the value, post after it; owned lists the temporaries of pre that post
// releases, so that they can be released too if a later operand leaves early (`try`).
typedef struct { SB pre, post; VEC(EVar) owned; } Seq;

static void seq_own(Seq *q, const char *cname, Type *t) {
    EVar v = { cname, t };
    vec_push(q->owned, v);
}
// q's temporaries from `from` on are released if what follows leaves early
static void scope_add_seq(Seq *q, int from) {
    for (int i = from; i < q->owned.len; i++) scope_add(q->owned.data[i].cname, q->owned.data[i].type);
}

static char *wrap(Type *rt, Seq *q, char *value) {
    if (q->pre.len == 0 && q->post.len == 0) return value;
    if (rt == t_void) return xfmt("({ %s %s; %s })", sb_str(&q->pre), value, sb_str(&q->post));
    if (q->post.len == 0) return xfmt("({ %s %s; })", sb_str(&q->pre), value);
    char *r = tmpn();
    return xfmt("({ %s %s %s = %s; %s %s; })", sb_str(&q->pre), ctype(rt), r, value, sb_str(&q->post), r);
}

// Can working this out change a variable or anything reachable from one?
static bool has_effects(CExpr *e) {
    if (!e) return false;
    switch (e->kind) {
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_IFACE: case CE_CALL_CLOSURE: case CE_BLOCK:
        return true;
    case CE_MAP_GET:
        if (e->empty) return true;      // may add the key
        break;
    case CE_INTR:
        switch ((Intr)e->op) {
        case I_LEN: case I_LIST_CONCAT: case I_LIST_REPEAT: case I_LIST_CONTAINS: case I_STR_CONCAT: case I_STR_CONTAINS:
        case I_STR_DECODE: case I_STR_CHARLEN: case I_STR_FROM_BYTES: case I_STR_BYTES: case I_STR_FROM_CHAR:
        case I_MAP_HAS: case I_MAP_GETOPT: case I_MAP_CAP: case I_MAP_LIVE: case I_MAP_KEY_AT: case I_MAP_VAL_AT:
        case I_RANGE_HAS: case I_PARSE_INT: case I_PARSE_FLOAT: case I_ABS: case I_CMATH:
            break;
        default:
            return true;
        }
        break;
    default: break;
    }
    if (has_effects(e->a) || has_effects(e->b) || has_effects(e->c)) return true;
    for (int i = 0; i < e->nargs; i++) if (has_effects(e->args[i])) return true;
    return false;
}

// Can working out e leave early (it holds a block that returns: `try`)?
static bool stmts_leave(CStmt **ss, int n);
static bool can_leave(CExpr *e) {
    if (!e) return false;
    if (e->kind == CE_BLOCK && stmts_leave(e->stmts, e->nstmts)) return true;
    if (can_leave(e->a) || can_leave(e->b) || can_leave(e->c)) return true;
    for (int i = 0; i < e->nargs; i++) if (can_leave(e->args[i])) return true;
    return false;
}
static bool stmts_leave(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_RETURN || s->kind == CS_TAILCALL) return true;
        if (can_leave(s->e) || can_leave(s->target) || can_leave(s->msg)) return true;
        if (stmts_leave(s->body, s->nbody) || stmts_leave(s->els, s->nels) || stmts_leave(s->step, s->nstep)) return true;
    }
    return false;
}

// A path that can be read without any test that might stop the program.
static bool is_quiet_path(CExpr *e) {
    switch (e->kind) {
    case CE_VAR: return true;
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET: case CE_ENUM_GET: case CE_UPCAST: case CE_DOWNCAST:
        return is_quiet_path(e->a);
    case CE_INDEX:
        return !chk(e) && !par_chk(e) && is_quiet_path(e->a) && (is_lit(e->b) || is_quiet_path(e->b));
    default: return false;
    }
}

// Work out operands left to right for a use that only looks at them.
// Paths after the last operand that has an effect are read in place.
static void borrow_all(CExpr **es, int n, char **codes, Seq *q) {
    int last = -1, last_eff = -1;
    for (int i = 0; i < n; i++) {
        if (!is_path(es[i])) last = i;
        if (has_effects(es[i])) last_eff = i;
    }
    push_escope(0, 0);
    for (int i = 0; i < n; i++) {
        CExpr *e = es[i];
        if (is_lit(e)) { codes[i] = lit_x(e); continue; }
        if (i > last) { codes[i] = peek(e); continue; }
        // nothing worked out later can change this, and reading it cannot stop: look at it in place
        if (i > last_eff && (managed(e->type) || e->type->kind == TY_ARRAY) && is_quiet_path(e)) { codes[i] = peek(e); continue; }
        char *t = tmpn();
        char *x = ex(e);
        sb_printf(&q->pre, "%s %s = %s; ", ctype(e->type), t, x);
        if (managed(e->type)) { sb_printf(&q->post, "%s ", release_s(e->type, t)); seq_own(q, t, e->type); }
        scope_add(t, e->type);
        codes[i] = t;
    }
    pop_escope(false);
}

static char *borrow1(CExpr *e, Seq *q) {
    char *c;
    borrow_all(&e, 1, &c, q);
    return c;
}

// An addressable copy of a borrowed operand (for run-time functions that take pointers).
static char *addr_of(CExpr *e, Seq *q) {
    char *t = tmpn();
    if (is_path(e)) {
        char *x = peek(e);
        sb_printf(&q->pre, "%s %s = %s; ", ctype(e->type), t, x);
    } else {
        char *x = ex(e);
        sb_printf(&q->pre, "%s %s = %s; ", ctype(e->type), t, x);
        if (managed(e->type)) { sb_printf(&q->post, "%s ", release_s(e->type, t)); seq_own(q, t, e->type); }
    }
    return xfmt("&%s", t);
}

// A value looked at where it lies, without copying it out: the way to one element of an array
// that may be big. Indexes on the way are worked out, and tested, in q->pre. Nothing on the way
// has an effect, so nothing can move what is looked at before it is read.
static char *look(CExpr *e, Seq *q) {
    if (is_path(e) && is_quiet_path(e)) return peek(e);
    Type *bt = e->a ? e->a->type : NULL;
    if (e->kind == CE_INDEX && (bt->kind == TY_ARRAY || bt->kind == TY_LIST) && !e->index2) {
        int loc = locid(e->loc);
        char *l, *i = tmpn();
        if (has_effects(e->b) || can_leave(e->b)) {
            // the index might change the array: the array is read first, as a value
            l = tmpn();
            char *bx = ex(e->a);
            sb_printf(&q->pre, "%s %s = %s; ", ctype(bt), l, bx);
            if (managed(bt)) { sb_printf(&q->post, "%s ", release_s(bt, l)); seq_own(q, l, bt); }
            push_escope(0, 0);
            scope_add(l, bt);
            char *ix = ex(e->b);
            pop_escope(false);
            sb_printf(&q->pre, "int64_t %s = %s; ", i, ix);
        } else {
            l = bt->kind == TY_ARRAY ? look(e->a, q) : borrow1(e->a, q);
            sb_printf(&q->pre, "int64_t %s = %s; ", i, ex(e->b));
        }
        if (bt->kind == TY_ARRAY) {
            if (chk(e)) sb_printf(&q->pre, "cs_idx(%s, %lld, %d, 2); ", i, (long long)bt->alen, loc);
        } else if (chk(e)) sb_printf(&q->pre, "cs_idx(%s, %s->len, %d, 0); ", i, l, loc);
        if (par_chk(e)) sb_printf(&q->pre, "cs_stripe(%s, %s, %s, %d); ", i, cv(e->var), ex(e->c), loc);
        if (bt->kind == TY_ARRAY) return xfmt("%s.e[%s]", l, i);
        return xfmt("((%s *)%s->data)[%s]", ctype(e->type), l, i);
    }
    if ((e->kind == CE_FIELD && bt->kind == TY_STRUCT) || (e->kind == CE_TUPLE_GET && bt->kind == TY_TUPLE))
        return xfmt("%s.f%d", look(e->a, q), e->index);
    if (e->kind == CE_FIELD && bt->kind == TY_CLASS) return xfmt("%s->f%d", borrow1(e->a, q), e->index);
    char *t = tmpn();
    char *x = ex(e);
    sb_printf(&q->pre, "%s %s = %s; ", ctype(e->type), t, x);
    if (managed(e->type)) { sb_printf(&q->post, "%s ", release_s(e->type, t)); seq_own(q, t, e->type); }
    return t;
}

// An array filled with nothing but zeros.
static bool all_zero(CExpr *e) {
    if (e->kind == CE_INT || e->kind == CE_BOOL) return e->ival == 0 && is_scalar(e->type);
    if (e->kind == CE_FLOAT) return e->fval == 0 && !__builtin_signbit(e->fval);
    if (e->kind != CE_ARRAY) return false;
    for (int i = 0; i < e->nargs; i++) if (!all_zero(e->args[i])) return false;
    return true;
}

// An array made only of numbers written in the program. It reads nothing, so it can be
// built right in the place it is assigned to, however big it is.
static bool const_array(CExpr *e) {
    if (e->kind != CE_ARRAY) return false;
    for (int i = 0; i < e->nargs; i++) {
        CExpr *a = e->args[i];
        if (!(a->kind == CE_INT || a->kind == CE_FLOAT || a->kind == CE_BOOL) && !const_array(a)) return false;
    }
    return true;
}
static void line(const char *fmt, ...);
static void fill_into(const char *l, CExpr *e) {
    if (e->kind != CE_ARRAY) { line("%s = %s;", l, lit_x(e)); return; }
    if (all_zero(e)) { line("memset(&%s, 0, sizeof %s);", l, l); return; }
    for (int i = 0; i < e->nargs; i++) fill_into(xfmt("%s.e[%d]", l, i), e->args[i]);
    if (e->index) {
        char *k = tmpn();
        line("for (int64_t %s = %d; %s < %lld; %s++) %s.e[%s] = %s.e[%s - %d];", k, e->nargs, k, (long long)e->type->alen, k, l, k, l, k, e->nargs);
    }
}

static bool through_object(CExpr *p) {
    for (;;) {
        switch (p->kind) {
        case CE_VAR: return p->var->is_global;
        case CE_FIELD:
            if (p->a->type->kind == TY_CLASS) return true;
            p = p->a;
            break;
        case CE_INDEX: case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET:
            p = p->a;
            break;
        default: return true;
        }
    }
}

static bool is_place(CExpr *p) {
    switch (p->kind) {
    case CE_VAR: return true;
    case CE_FIELD:
        if (p->a->type->kind == TY_CLASS) return true;
        return is_place(p->a);
    case CE_INDEX: return (p->a->type->kind == TY_LIST || p->a->type->kind == TY_ARRAY) && is_place(p->a);
    case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET: return is_place(p->a);
    default: return false;
    }
}

// The C lvalue for a place that is about to be changed. Storage shared with other
// values is made private first; those statements go to q->pre.
static char *lv(CExpr *p, Seq *q) {
    switch (p->kind) {
    case CE_VAR: return (char *)cv(p->var);
    case CE_FIELD:
        if (p->a->type->kind == TY_CLASS) {
            char *o_ = borrow1(p->a, q);
            return xfmt("%s->f%d", o_, p->index);
        }
        return xfmt("%s.f%d", lv(p->a, q), p->index);
    case CE_TUPLE_GET: return xfmt("%s.f%d", lv(p->a, q), p->index);
    case CE_OPT_GET: return type_opt_is_pointer(p->a->type) ? lv(p->a, q) : xfmt("%s.v", lv(p->a, q));
    case CE_INDEX: {
        int qm = q->owned.len;
        char *l = lv(p->a, q);
        char *i = tmpn();
        int loc = locid(p->loc);
        push_escope(0, 0);
        scope_add_seq(q, qm);           // released if the index leaves early
        char *bx = ex(p->b);
        pop_escope(false);
        sb_printf(&q->pre, "int64_t %s = %s; ", i, bx);
        if (p->a->type->kind == TY_ARRAY) {
            // the elements are right there: nothing to make private, and the length is a number
            if (par_chk(p)) sb_printf(&q->pre, "cs_stripe(%s, %s, %s, %d); ", i, cv(p->var), ex(p->c), loc);
            if (chk(p)) sb_printf(&q->pre, "cs_idx(%s, %lld, %d, 2); ", i, (long long)p->a->type->alen, loc);
            return xfmt("%s.e[%s]", l, i);
        }
        if (!(p->a->kind == CE_VAR && p->a->var->unique) && !p->no_cow) sb_printf(&q->pre, "cs_list_unique(&%s, %s); ", l, td(p->a->type->elem));
        if (par_chk(p)) sb_printf(&q->pre, "cs_stripe(%s, %s, %s, %d); ", i, cv(p->var), ex(p->c), loc);
        if (p->index2) sb_printf(&q->pre, "%s = %s; ", i, chk(p) ? xfmt("cs_idx_end(%s, %s->len, %d)", i, l, loc) : xfmt("%s->len - %s", l, i));
        else if (chk(p)) sb_printf(&q->pre, "cs_idx(%s, %s->len, %d, false); ", i, l, loc);
        return xfmt("((%s *)%s->data)[%s]", ctype(p->type), l, i);
    }
    case CE_MAP_GET: {
        int qm = q->owned.len;
        char *m = lv(p->a, q);
        Type *mt = p->a->type;
        char *k = tmpn(), *slot = tmpn();
        push_escope(0, 0);
        scope_add_seq(q, qm);           // released if the key leaves early
        char *kx = ex(p->b);
        pop_escope(false);
        sb_printf(&q->pre, "%s %s = %s; ", ctype(mt->elem), k, kx);
        sb_printf(&q->pre, "cs_map_unique(&%s, %s); ", m, map_tds(mt));
        char *rel = release_s(mt->elem, k);
        int lid = locid(p->loc);
        const char *tds = map_tds(mt);
        if (p->empty) {
            // a missing key gets the empty value first (SPEC 4.5); it calls nothing, so the
            // place of the map found above stays where it is while it is made
            char *z = tmpn();
            char *zx = ex(p->empty);
            sb_printf(&q->pre, "%s *%s = cs_map_find(%s, &%s, %s); if (__builtin_expect(!%s, 0)) { %s %s = %s; %s = cs_map_add(&%s, &%s, %s); *%s = %s; } %s ",
                      ctype(mt->val), slot, m, k, tds, slot, ctype(mt->val), z, zx, slot, m, k, tds, slot, z, rel);
            return xfmt("(*%s)", slot);
        }
        sb_printf(&q->pre, "%s *%s = cs_map_get(%s, &%s, %s, %d); %s ", ctype(mt->val), slot, m, k, tds, lid, rel);
        return xfmt("(*%s)", slot);
    }
    default:
        return "(*(int64_t *)0)";
    }
}

static const char *fnptr_cast(Type *ret, const char *first, CExpr **args, int from, int nargs, bool *refs) {
    SB b = {0};
    sb_printf(&b, "(%s (*)(%s", ctype(ret), first);
    for (int i = from; i < nargs; i++) sb_printf(&b, ", %s%s", ctype(args[i]->type), refs && refs[i] ? " *" : "");
    sb_puts(&b, "))");
    return xstrndup(b.data, b.len);
}

static FuncVec thunks;
static void need_thunk(Func *f) {
    for (int i = 0; i < thunks.len; i++) if (thunks.data[i] == f) return;
    vec_push(thunks, f);
    SB b = {0};
    sb_printf(&b, "static %s thunk_%d(cs_closure *self_", ctype(f->ret), f->id);
    for (int i = 0; i < f->nparams; i++) sb_printf(&b, ", %s a%d", ctype(f->params[i]->type), i);
    sb_printf(&b, ") { (void)self_; %s%s(", f->ret == t_void ? "" : "return ", f->cname);
    for (int i = 0; i < f->nparams; i++) sb_printf(&b, "%sa%d", i ? ", " : "", i);
    if (f->decl && f->decl->foreign) sb_printf(&b, "%s-1", f->nparams ? ", " : "");
    sb_printf(&b, "); }\nstatic cs_closure clo_%d = { -1, (void *)thunk_%d, NULL, 0 };\n", f->id, f->id);
    sb_puts(&s_statics, sb_str(&b));
}

static char *call_x(CExpr *e) {
    Func *f = e->fn;
    Seq q = {0};
    int n = e->nargs;
    bool is_new = f->is_ctor && n == f->nparams;        // create an object, then run the constructor on it
    bool has_recv = f->is_method && !is_new;
    char **a = xalloc(sizeof(char *) * (size_t)(n + 2));
    int nonsimple = 0;
    for (int i = 0; i < n; i++) if (!is_path(e->args[i]) || (e->refs && e->refs[i])) nonsimple++;
    bool seq = (n >= 2 || opt_trace || req_noted(e)) && nonsimple >= 1;
    SB after = {0};
    // the object is made before its arguments: it is released if one of them leaves early
    char *ob = NULL;
    if (is_new) for (int i = 0; i < n; i++) if (can_leave(e->args[i])) { ob = tmpn(); break; }
    push_escope(0, 0);
    if (ob) scope_add(ob, f->owner);
    for (int i = 0; i < n; i++) {
        CExpr *arg = e->args[i];
        bool is_ref = e->refs && e->refs[i];
        if (i == 0 && has_recv) {
            if (f->is_ctor) { a[0] = peek(arg); continue; }         // super(...): the object under construction
            if (f->owner->kind == TY_STRUCT) {
                // a struct method works on its struct through a pointer
                if (is_place(arg) && !through_object(arg) && !(arg->kind == CE_VAR && arg->var->is_tmp && 0)) {
                    int qm = q.owned.len;
                    char *l = lv(arg, &q);
                    scope_add_seq(&q, qm);      // released if a later argument leaves early
                    char *pt = tmpn();
                    sb_printf(&q.pre, "%s *%s = &%s; ", ctype(arg->type), pt, l);
                    a[0] = pt;
                } else {
                    char *t = tmpn();
                    char *x = ex(arg);
                    sb_printf(&q.pre, "%s %s = %s; ", ctype(arg->type), t, x);
                    scope_add(t, arg->type);        // released if a later argument leaves early
                    a[0] = xfmt("&%s", t);
                    if (e->by_copy && is_place(arg)) {
                        // write the changed copy back
                        Seq wq = {0};
                        char *l = lv(arg, &wq);
                        sb_printf(&after, "{ %s %s %s = %s; %s } ", sb_str(&wq.pre), release_s(arg->type, l), l, t, sb_str(&wq.post));
                    } else sb_printf(&after, "%s ", release_s(arg->type, t));
                }
                continue;
            }
        }
        if (is_ref) {
            if (!through_object(arg)) {
                int qm = q.owned.len;
                char *l = lv(arg, &q);
                scope_add_seq(&q, qm);          // released if a later argument leaves early
                char *pt = tmpn();
                sb_printf(&q.pre, "%s *%s = &%s; ", ctype(arg->type), pt, l);
                a[i] = pt;
                // the callee may have left shared storage in a list this function keeps private
                if (arg->kind == CE_VAR && arg->var->unique && arg->type->kind == TY_LIST)
                    sb_printf(&after, "cs_list_unique(&%s, %s); ", l, td(arg->type->elem));
            } else {
                // copy in, copy out
                char *t = tmpn();
                char *x = ex(arg);
                sb_printf(&q.pre, "%s %s = %s; ", ctype(arg->type), t, x);
                scope_add(t, arg->type);        // released if a later argument leaves early
                a[i] = xfmt("&%s", t);
                Seq wq = {0};
                char *l = lv(arg, &wq);
                sb_printf(&after, "{ %s %s %s = %s; %s } ", sb_str(&wq.pre), release_s(arg->type, l), l, t, sb_str(&wq.post));
            }
            continue;
        }
        if (seq && !is_lit(arg)) {
            char *t = tmpn();
            char *x = ex(arg);
            sb_printf(&q.pre, "%s %s = %s; ", ctype(arg->type), t, x);
            scope_add(t, arg->type);
            a[i] = t;
        } else a[i] = ex(arg);
    }
    pop_escope(false);
    sb_puts(&q.post, sb_str(&after));
    SB args = {0};
    for (int i = 0; i < n; i++) sb_printf(&args, "%s%s", i ? ", " : "", a[i]);
    if (f->decl && f->decl->foreign) sb_printf(&args, "%s%d", n ? ", " : "", locid(e->loc));     // a stop inside names the call, not the declaration
    if (is_new) {
        Type *ct = f->owner;
        if (!ob) ob = tmpn();
        return xfmt("({ %s%s = cs_small_alloc0(sizeof(T%d)); ((cs_obj *)%s)->rc = 1; ((cs_obj *)%s)->cls = &cls_%d; CS_LEAK_NEW(&cls_%d); %s %s; %s; })",
                    ctype(ct), ob, ct->id, ob, ob, ct->id, ct->id, sb_str(&q.pre),
                    traced(t_void, e, xfmt("%s(%s%s%s)", f->cname, ob, n ? ", " : "", sb_str(&args))), ob);
    }
    char *callee = (char *)f->cname;
    if (e->kind == CE_CALL_VIRT && f->has_overrides) {
        // the receiver is needed twice: once to find the method, once as the argument
        char *r = tmpn();
        sb_printf(&q.pre, "%s %s = %s; ", ctype(e->args[0]->type), r, a[0]);
        SB args2 = {0};
        sb_puts(&args2, r);
        for (int i = 1; i < n; i++) sb_printf(&args2, ", %s", a[i]);
        callee = xfmt("(%s((cs_obj *)%s)->cls->vtable[%d])", fnptr_cast(f->ret, ctype(e->args[0]->type), e->args, 1, n, e->refs), r, f->slot);
        return wrap(f->ret, &q, traced(f->ret, e, xfmt("%s(%s)", callee, sb_str(&args2))));
    }
    Type *rt = f->is_ctor ? t_void : f->ret;
    return wrap(rt, &q, traced(rt, e, xfmt("%s(%s)", callee, sb_str(&args))));
}

static char *map_put_x(char *m, Type *mt, CExpr *key, char *val) {
    // m: lvalue of the map; val: C name holding the owned value (NULL for a set)
    char *k = tmpn(), *ex_ = tmpn(), *slot = tmpn();
    SB b = {0};
    char *kx = ex(key);
    sb_printf(&b, "%s %s = %s; bool %s; ", ctype(mt->elem), k, kx, ex_);
    if (mt->kind == TY_SET) {
        char *rel = release_s(mt->elem, k);
        const char *tds = map_tds(mt);
        sb_printf(&b, "cs_map_put(&%s, &%s, %s, &%s); if (%s) { %s } ", m, k, tds, ex_, ex_, rel);
    } else {
        char *rel_v = release_s(mt->val, xfmt("(*%s)", slot));
        char *rel_k = release_s(mt->elem, k);
        const char *tds = map_tds(mt);
        sb_printf(&b, "%s *%s = cs_map_put(&%s, &%s, %s, &%s); if (%s) { %s %s } *%s = %s; ", ctype(mt->val), slot, m, k, tds, ex_, ex_,
                  rel_k, rel_v, slot, val);
    }
    return xstrndup(b.data, b.len);
}

// ---------------------------------------------------------------- foreign code

// C functions are called directly; the header that declares them is included at the top
// of the generated file. C++ is reached through a wrapper file that this compiler also
// writes: one `extern "C"` function per declaration, built with the C++ compiler.
static SB s_cpp;                     // the wrapper file's functions
static VEC(TypeDecl *) cpp_types;

static const char *cpp_elem(Type *t) { return ctype(t); }      // the fixed-width names are the same in C++

static void cpp_type(TypeDecl *d) {
    for (int i = 0; i < cpp_types.len; i++) if (cpp_types.data[i] == d) return;
    vec_push(cpp_types, d);
    sb_printf(&s_protos, "extern void *csw_new_%s(int loc);\nextern void csw_del_%s(void *p);\n", d->name, d->name);
    sb_printf(&s_cpp, "typedef %s csw_T_%s;\n", d->foreign_raw, d->name);
    sb_printf(&s_cpp, "extern \"C\" void *csw_new_%s(int loc_) { CSW_TRY return new csw_T_%s(); CSW_CATCH return 0; }\n", d->name, d->name);
    sb_printf(&s_cpp, "extern \"C\" void csw_del_%s(void *p) { delete (csw_T_%s *)p; }\n", d->name, d->name);
}

// The call written out from the declaration: `name(a1, a2)`, `a0.name(a1)`, or the given expression with $n filled in.
static char *foreign_expr(FuncDecl *d, char **args, int n) {
    SB b = {0};
    int off = d->recv_type ? 0 : 1;          // $0 is the object of a method; parameters start at $1
    if (d->tmpl) {
        for (const char *c = d->tmpl; *c; c++) {
            if (*c != '$') { sb_putc(&b, *c); continue; }
            char *end;
            int k = (int)strtol(c + 1, &end, 10) - off;
            sb_printf(&b, "(%s)", k >= 0 && k < n ? args[k] : "0");
            c = end - 1;
        }
    } else {
        int first = 0;
        if (d->recv_type) { sb_printf(&b, "%s.%s(", args[0], d->name); first = 1; }
        else sb_printf(&b, "%s(", d->name);
        for (int i = first; i < n; i++) sb_printf(&b, "%s%s", i > first ? ", " : "", args[i]);
        sb_putc(&b, ')');
    }
    return xstrndup(b.data, b.len);
}

static char *foreign_call_c(CExpr *e) {
    Func *f = e->fn;
    FuncDecl *d = f->decl;
    char **args = xalloc(sizeof(char *) * (size_t)(f->nparams + 1));
    for (int i = 0; i < f->nparams; i++) {
        CVar *p = f->params[i];
        Type *t = p->type;
        const char *n = p->cname;
        if (t->kind == TY_LIST) {
            if (p->is_ref) {
                const char *ce = ctype(t->elem);
                const char *te = td(t->elem);
                args[i] = xfmt("(cs_list_unique(%s, %s), (%s *)(*%s)->data)", n, te, ce, n);
            } else args[i] = xfmt("((%s *)%s->data)", ctype(t->elem), n);
        }
        else if (p->is_ref) args[i] = (char *)n;
        else if (t == t_string) args[i] = xfmt("cs_c_str(%s, loc_)", n);
        else if (t->kind == TY_OPT && t->elem == t_string) args[i] = xfmt("(%s ? cs_c_str(%s, loc_) : NULL)", n, n);
        else if (t->kind == TY_OPT) args[i] = xfmt("(%s.has ? %s.v : NULL)", n, n);
        else args[i] = (char *)n;
    }
    char *call = foreign_expr(d, args, f->nparams);
    Type *rt = f->ret;
    if (rt == t_void) return xfmt("(void)(%s)", call);
    if (rt == t_bool) return xfmt("((%s) != 0)", call);
    if (rt == t_string) return xfmt("cs_str_from_c(%s, loc_)", call);
    if (rt->kind == TY_OPT && rt->elem == t_string) return xfmt("cs_str_from_c_opt(%s)", call);
    if (rt->kind == TY_OPT) {
        char *r = tmpn();
        const char *ct = ctype(rt);
        const char *ce = ctype(rt->elem);
        return xfmt("({ %s %s = %s; (%s){ %s != NULL, %s }; })", ce, r, call, ct, r, r);
    }
    if (rt->kind == TY_FOREIGN) return call;
    return xfmt("((%s)(%s))", ctype(rt), call);
}

static char *foreign_call_cpp(CExpr *e) {
    Func *f = e->fn;
    FuncDecl *d = f->decl;
    Type *rt = f->ret;
    SB proto = {0}, cdef = {0}, cargs = {0}, pre = {0};
    char **args = xalloc(sizeof(char *) * (size_t)(f->nparams + 1));
    const char *cret = rt == t_void ? "void" : rt == t_string ? "char *" : rt->kind == TY_FOREIGN ? "void *" : rt->kind == TY_LIST ? xfmt("%s *", cpp_elem(rt->elem)) : ctype(rt);
    for (int i = 0; i < f->nparams; i++) {
        CVar *p = f->params[i];
        Type *t = p->type;
        const char *n = p->cname;
        args[i] = xfmt("a%d", i);
        if (t == t_string) {
            sb_printf(&proto, "const char *p%d, int64_t n%d, ", i, i);
            sb_printf(&cargs, "(const char *)%s->d, %s->len, ", n, n);
            sb_printf(&pre, "std::string a%d(p%d, (size_t)n%d); ", i, i, i);
        } else if (t->kind == TY_LIST) {
            sb_printf(&proto, "const %s *p%d, int64_t n%d, ", cpp_elem(t->elem), i, i);
            sb_printf(&cargs, "(const %s *)%s->data, %s->len, ", ctype(t->elem), n, n);
            sb_printf(&pre, "std::vector<%s> a%d(p%d, p%d + n%d); ", cpp_elem(t->elem), i, i, i, i);
        } else if (t->kind == TY_FOREIGN) {
            cpp_type(t->decl);
            sb_printf(&proto, "void *p%d, ", i);
            sb_printf(&cargs, "%s%s->obj, ", p->is_ref ? "(*" : "(", xfmt("%s)", n));
            sb_printf(&pre, "csw_T_%s &a%d = *(csw_T_%s *)p%d; ", t->decl->name, i, t->decl->name, i);
        } else if (p->is_ref) {
            sb_printf(&proto, "%s *p%d, ", ctype(t), i);
            sb_printf(&cargs, "%s, ", n);
            sb_printf(&pre, "%s &a%d = *p%d; ", ctype(t), i, i);
        } else {
            sb_printf(&proto, "%s a%d, ", ctype(t), i);
            sb_printf(&cargs, "%s, ", n);
        }
    }
    if (rt == t_string || rt->kind == TY_LIST) sb_puts(&proto, "int64_t *len_, ");
    sb_puts(&proto, "int loc_");
    sb_printf(&s_protos, "extern %s csw_%d(%s);\n", cret, f->id, sb_str(&proto));
    char *call = foreign_expr(d, args, f->nparams);
    sb_printf(&cdef, "extern \"C\" %s csw_%d(%s) { CSW_TRY %s", cret, f->id, sb_str(&proto), sb_str(&pre));
    if (rt == t_void) sb_printf(&cdef, "%s; return;", call);
    else if (rt == t_string)
        sb_printf(&cdef, "std::string r_ = %s; char *b_ = (char *)malloc(r_.size() + 1); memcpy(b_, r_.data(), r_.size()); *len_ = (int64_t)r_.size(); return b_;", call);
    else if (rt->kind == TY_LIST) {
        const char *ce = cpp_elem(rt->elem);      // the same type five times: worked out once
        sb_printf(&cdef, "auto &&c_ = %s; std::vector<%s> r_(c_.begin(), c_.end()); %s *b_ = (%s *)malloc(r_.size() * sizeof(%s) + 1); "
                         "if (!r_.empty()) memcpy(b_, r_.data(), r_.size() * sizeof(%s)); *len_ = (int64_t)r_.size(); return b_;",
                  call, ce, ce, ce, ce, ce);
    }
    else if (rt->kind == TY_FOREIGN) { cpp_type(rt->decl); sb_printf(&cdef, "return new csw_T_%s(%s);", rt->decl->name, call); }
    else sb_printf(&cdef, "return (%s)(%s);", cret, call);
    sb_printf(&cdef, " CSW_CATCH %s}\n", rt == t_void ? "" : "return 0; ");
    sb_puts(&s_cpp, sb_str(&cdef));
    char *r = tmpn(), *n = tmpn(), *v = tmpn();
    if (rt == t_string)
        return xfmt("({ int64_t %s; char *%s = csw_%d(%s&%s, loc_); cs_str *%s = cs_str_new(%s, %s); free(%s); %s; })", n, r, f->id, sb_str(&cargs), n, v, r, n, r, v);
    if (rt->kind == TY_LIST) {
        const char *ce = ctype(rt->elem);         // the same type twice: worked out once
        const char *te = td(rt->elem);
        return xfmt("({ int64_t %s; %s *%s = csw_%d(%s&%s, loc_); cs_list *%s = cs_list_new(%s, %s); if (%s) memcpy(%s->data, %s, (size_t)%s * sizeof(%s)); %s->len = %s; free(%s); %s; })",
                    n, ce, r, f->id, sb_str(&cargs), n, v, te, n, n, v, r, n, ce, v, n, r, v);
    }
    if (rt->kind == TY_FOREIGN) return xfmt("cs_foreign_new(csw_%d(%sloc_), csw_del_%s)", f->id, sb_str(&cargs), rt->decl->name);
    return xfmt("csw_%d(%sloc_)", f->id, sb_str(&cargs));
}

// Python. For every CSafe type that crosses over, two functions: topy_N makes a Python
// copy of a value, frompy_N tests a Python value and makes a CSafe one from it.
static void py_helpers(Type *t) {
    if (t->emit_state & 4) return;
    t->emit_state |= 4;
    int N = t->id;
    const char *CT = ctype(t);
    sb_printf(&s_protos, "static PyObject *topy_%d(%s v, int loc);\nstatic %s frompy_%d(PyObject *o, int loc);\n", N, CT, CT, N);
    SB to = {0}, from = {0};
    switch (t->kind) {
    case TY_PY:
        sb_puts(&to, "return cs_py_retain(v);");
        sb_puts(&from, "return cs_py_retain(o);");
        break;
    case TY_BOOL:
        sb_puts(&to, "return PyBool_FromLong(v);");
        sb_puts(&from, "return cs_py_to_bool(o, loc);");
        break;
    case TY_U64:
        sb_puts(&to, "return cs_py_check(PyLong_FromUnsignedLongLong(v), loc);");
        sb_puts(&from, "return cs_py_to_u64(o, loc);");
        break;
    case TY_INT: case TY_I8: case TY_I16: case TY_I32: case TY_U8: case TY_U16: case TY_U32: {
        int bits = type_bits(t);
        bool sg = type_is_signed(t);
        sb_puts(&to, "return cs_py_check(PyLong_FromLongLong((long long)v), loc);");
        if (bits == 64) sb_printf(&from, "return cs_py_to_int(o, INT64_MIN, INT64_MAX, \"%s\", loc);", type_str(t));
        else if (sg) sb_printf(&from, "return (%s)cs_py_to_int(o, -(INT64_C(1) << %d), (INT64_C(1) << %d) - 1, \"%s\", loc);", CT, bits - 1, bits - 1, type_str(t));
        else sb_printf(&from, "return (%s)cs_py_to_int(o, 0, (INT64_C(1) << %d) - 1, \"%s\", loc);", CT, bits, type_str(t));
        break;
    }
    case TY_FLOAT: case TY_F32:
        sb_puts(&to, "return cs_py_check(PyFloat_FromDouble((double)v), loc);");
        sb_printf(&from, "return (%s)cs_py_to_float(o, loc);", CT);
        break;
    case TY_CHAR:
        sb_puts(&to, "return cs_py_check(PyUnicode_FromOrdinal((int)v), loc);");
        sb_puts(&from, "return cs_py_to_char(o, loc);");
        break;
    case TY_STRING:
        sb_puts(&to, "return cs_py_from_str(v, loc);");
        sb_puts(&from, "return cs_py_to_str(o, loc);");
        break;
    case TY_LIST: {
        Type *et = t->elem;
        py_helpers(et);
        sb_printf(&to, "PyObject *l = cs_py_check(PyList_New((Py_ssize_t)v->len), loc); for (int64_t i = 0; i < v->len; i++) PyList_SET_ITEM(l, i, topy_%d(((%s *)v->data)[i], loc)); return l;", et->id, ctype(et));
        const char *cet = ctype(et);
        const char *tet = td(et);
        sb_printf(&from, "PyObject *f = cs_py_items(o, \"a list\", loc); int64_t n = (int64_t)PySequence_Fast_GET_SIZE(f); cs_list *l = cs_list_new(%s, n); "
                         "for (int64_t i = 0; i < n; i++) { ((%s *)l->data)[i] = frompy_%d(PySequence_Fast_GET_ITEM(f, i), loc); l->len = i + 1; } Py_DECREF(f); return l;",
                  tet, cet, et->id);
        break;
    }
    case TY_TUPLE:
        sb_printf(&to, "PyObject *t = cs_py_check(PyTuple_New(%d), loc);", t->nargs);
        sb_printf(&from, "PyObject *f = cs_py_items(o, \"a tuple\", loc); if (PySequence_Fast_GET_SIZE(f) != %d) cs_stopf(loc, \"a Python sequence of %%d items cannot become a tuple of %d\", (int)PySequence_Fast_GET_SIZE(f)); %s r;",
                  t->nargs, t->nargs, CT);
        for (int i = 0; i < t->nargs; i++) {
            py_helpers(t->args[i]);
            sb_printf(&to, " PyTuple_SET_ITEM(t, %d, topy_%d(v.f%d, loc));", i, t->args[i]->id, i);
            sb_printf(&from, " r.f%d = frompy_%d(PySequence_Fast_GET_ITEM(f, %d), loc);", i, t->args[i]->id, i);
        }
        sb_puts(&to, " return t;");
        sb_puts(&from, " Py_DECREF(f); return r;");
        break;
    case TY_OPT: {
        Type *et = t->elem;
        py_helpers(et);
        if (type_opt_is_pointer(t)) {
            sb_printf(&to, "if (!v) Py_RETURN_NONE; return topy_%d(v, loc);", et->id);
            sb_printf(&from, "if (o == Py_None) return NULL; return frompy_%d(o, loc);", et->id);
        } else {
            sb_printf(&to, "if (!v.has) Py_RETURN_NONE; return topy_%d(v.v, loc);", et->id);
            sb_printf(&from, "if (o == Py_None) return (%s){0}; return (%s){ true, frompy_%d(o, loc) };", CT, CT, et->id);
        }
        break;
    }
    case TY_MAP: {
        Type *kt = t->elem, *vt = t->val;
        py_helpers(kt);
        py_helpers(vt);
        // map_tds(t) three times, ctype(vt), ctype(kt): the first call registers both types, the others change nothing
        const char *d = map_tds(t);
        const char *cvt = ctype(vt);
        const char *ckt = ctype(kt);
        sb_printf(&to, "PyObject *d = cs_py_check(PyDict_New(), loc); int64_t n = cs_map_cap(v); for (int64_t i = 0; i < n; i++) { if (!cs_map_live(v, i, %s)) continue; "
                       "PyObject *k = topy_%d(*(%s *)cs_map_key_at(v, i, %s), loc), *x = topy_%d(*(%s *)cs_map_val_at(v, i, %s), loc); "
                       "if (PyDict_SetItem(d, k, x) != 0) cs_py_fail(loc); Py_DECREF(k); Py_DECREF(x); } return d;",
                  d, kt->id, ckt, d, vt->id, cvt, d);
        char *rel_v = release_s(vt, "(*slot)");
        char *rel_k = release_s(kt, "kk");
        sb_printf(&from, "if (!PyDict_Check(o)) cs_py_wrong(o, \"a map\", loc); cs_map *m = cs_map_new(); PyObject *k, *x; Py_ssize_t pos = 0; "
                         "while (PyDict_Next(o, &pos, &k, &x)) { %s kk = frompy_%d(k, loc); bool ex; %s *slot = cs_map_put(&m, &kk, %s, &ex); "
                         "if (ex) { %s %s } *slot = frompy_%d(x, loc); } return m;",
                  ckt, kt->id, cvt, d, rel_k, rel_v, vt->id);
        break;
    }
    default:
        sb_puts(&to, "cs_stopf(loc, \"internal error: this type cannot cross to Python\");");
        sb_puts(&from, "cs_stopf(loc, \"internal error: this type cannot cross from Python\");");
        break;
    }
    sb_printf(&s_helpers, "static PyObject *topy_%d_(%s v, int loc) { %s }\n", N, CT, sb_str(&to));
    sb_printf(&s_helpers, "static PyObject *topy_%d(%s v, int loc) { CS_PY_IN; PyObject *r_ = topy_%d_(v, loc); CS_PY_OUT; return r_; }\n", N, CT, N);
    sb_printf(&s_helpers, "static %s frompy_%d_(PyObject *o, int loc) { %s }\n", CT, N, sb_str(&from));
    sb_printf(&s_helpers, "static %s frompy_%d(PyObject *o, int loc) { CS_PY_IN; %s r_ = frompy_%d_(o, loc); CS_PY_OUT; return r_; }\n", CT, N, CT, N);
}

static const char *py_cmp_name(int op) {
    switch (op) {
    case OP_EQ: return "Py_EQ";
    case OP_NE: return "Py_NE";
    case OP_LT: return "Py_LT";
    case OP_LE: return "Py_LE";
    case OP_GT: return "Py_GT";
    default: return "Py_GE";
    }
}

static char *foreign_call_x(CExpr *e) {
    return e->fn->decl->foreign == FOREIGN_CPP ? foreign_call_cpp(e) : foreign_call_c(e);
}

// The intrinsics that are a plain call of the run-time library: every argument is borrowed,
// then come the type descriptors the flags ask for; the result is owned.
enum { PF_TD_BYTE = 1, PF_TD_STRING = 2, PF_TD_INT = 4 };
static const struct { Intr op; const char *fn; int flags; } plain_intrs[] = {
    { I_FD_OPEN, "cs_fd_open", 0 },
    { I_FD_READ, "cs_fd_read", PF_TD_BYTE },
    { I_FD_WRITE, "cs_fd_write", 0 },
    { I_FD_WRITE_TEXT, "cs_fd_write_text", 0 },
    { I_FD_SEEK, "cs_fd_seek", 0 },
    { I_FD_TELL, "cs_fd_tell", 0 },
    { I_FD_SYNC, "cs_fd_sync", 0 },
    { I_FD_CLOSE, "cs_fd_close", 0 },
    { I_OS_ERROR, "cs_os_error", 0 },
    { I_MAKE_DIR, "cs_make_dir", 0 },
    { I_PROC_RUN, "cs_proc_run", PF_TD_STRING },
    { I_PROC_START, "cs_proc_start", PF_TD_INT },
    { I_PROC_WAIT, "cs_proc_wait", 0 },
};

// `a + b` on text, perhaps in a chain of `+`, where some part is made by a text form
// (`string(n)`, `"{x}..."`): one text form of all the parts, so that they go into one buffer
// and only the result is allocated. The parts are worked out left to right as before. NULL
// when no part is a text form. (The native code generator uses it too.)
typedef VEC(CExpr *) PartVec;
static void concat_parts(CExpr *e, PartVec *args, NameVec *fmts, bool *any) {
    if (e->kind == CE_INTR && e->op == I_STR_CONCAT && e->nargs == 2) {
        concat_parts(e->args[0], args, fmts, any);
        concat_parts(e->args[1], args, fmts, any);
    } else if (e->kind == CE_STRBUILD) {
        *any = true;
        for (int i = 0; i < e->nargs; i++) {
            vec_push(*args, e->args[i]);
            vec_push(*fmts, e->fmts ? e->fmts[i] : NULL);
        }
    } else {
        vec_push(*args, e);
        vec_push(*fmts, (const char *)NULL);
    }
}
CExpr *concat_build(CExpr *e) {
    PartVec args = {0};
    NameVec fmts = {0};
    bool any = false;
    concat_parts(e, &args, &fmts, &any);
    if (!any) return NULL;
    CExpr *s = xalloc(sizeof *s);
    s->kind = CE_STRBUILD;
    s->type = t_string;
    s->loc = e->loc;
    s->nargs = args.len;
    s->args = args.data;
    s->fmts = fmts.data;
    return s;
}
static char *strbuild_x(CExpr *e);

static char *intr_x(CExpr *e) {
    Seq q = {0};
    char *c[4] = {0};
    int loc = locid(e->loc);
    CExpr **a = e->args;
    for (size_t i = 0; i < sizeof plain_intrs / sizeof plain_intrs[0]; i++) {
        if (plain_intrs[i].op != (Intr)e->op) continue;
        borrow_all(a, e->nargs, c, &q);
        SB call = {0};
        sb_printf(&call, "%s(", plain_intrs[i].fn);
        for (int k = 0; k < e->nargs; k++) sb_printf(&call, "%s%s", k ? ", " : "", c[k]);
        int fl = plain_intrs[i].flags;
        const char *tds[3] = { fl & PF_TD_BYTE ? td(t_byte) : NULL, fl & PF_TD_STRING ? td(t_string) : NULL, fl & PF_TD_INT ? td(t_int) : NULL };
        bool first = e->nargs == 0;
        for (int k = 0; k < 3; k++) if (tds[k]) { sb_printf(&call, "%s%s", first ? "" : ", ", tds[k]); first = false; }
        sb_puts(&call, ")");
        return wrap(e->type, &q, sb_str(&call));
    }
    switch ((Intr)e->op) {
    case I_LEN:
        borrow_all(a, 1, c, &q);
        switch (a[0]->type->kind) {
        case TY_MAP: case TY_SET: return wrap(t_int, &q, xfmt("%s->count", c[0]));
        case TY_RANGE: return wrap(t_int, &q, xfmt("cs_range_len(%s)", c[0]));
        default: return wrap(t_int, &q, xfmt("%s->len", c[0]));
        }
    case I_LIST_PUSH: {
        Type *et = a[0]->type->elem;
        char *l = lv(a[0], &q), *v = tmpn();
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // what the place needed is released if the value leaves early
        char *x = ex(a[1]);
        pop_escope(false);
        sb_printf(&q.pre, "%s %s = %s; ", ctype(et), v, x);
        const char *te = td(et);
        return wrap(t_void, &q, xfmt("*(%s *)cs_list_push_slot(&%s, %s) = %s", ctype(et), l, te, v));
    }
    case I_LIST_POP: {
        Type *et = a[0]->type->elem;
        char *l = lv(a[0], &q), *r = tmpn();
        const char *te = td(et);
        sb_printf(&q.pre, "%s %s; cs_list_pop(&%s, %s, &%s, %d); ", ctype(et), r, l, te, r, loc);
        return wrap(et, &q, r);
    }
    case I_LIST_INSERT: {
        Type *et = a[0]->type->elem;
        char *l = lv(a[0], &q), *i = tmpn(), *v = tmpn();
        push_escope(0, 0);
        scope_add_seq(&q, 0);
        char *x2 = ex(a[2]);
        const char *cet = ctype(et);
        char *x1 = ex(a[1]);
        pop_escope(false);
        sb_printf(&q.pre, "int64_t %s = %s; %s %s = %s; ", i, x1, cet, v, x2);
        const char *te = td(et);
        return wrap(t_void, &q, xfmt("*(%s *)cs_list_insert_slot(&%s, %s, %s, %d) = %s", ctype(et), l, te, i, loc, v));
    }
    case I_LIST_REMOVE_AT: {
        Type *et = a[0]->type->elem;
        char *l = lv(a[0], &q), *r = tmpn(), *i = tmpn();
        const char *te = td(et);
        const char *cet = ctype(et);
        push_escope(0, 0);
        scope_add_seq(&q, 0);
        char *x1 = ex(a[1]);
        pop_escope(false);
        sb_printf(&q.pre, "int64_t %s = %s; %s %s; cs_list_remove_at(&%s, %s, %s, &%s, %d); ", i, x1, cet, r, l, te, i, r, loc);
        return wrap(et, &q, r);
    }
    case I_LIST_CLEAR: {
        char *l = lv(a[0], &q);
        return wrap(t_void, &q, xfmt("cs_list_clear(&%s, %s)", l, td(a[0]->type->elem)));
    }
    case I_LIST_CONCAT:
        borrow_all(a, 2, c, &q);
        return wrap(e->type, &q, xfmt("cs_list_concat(%s, %s, %s)", c[0], c[1], td(e->type->elem)));
    case I_LIST_REPEAT:
        borrow_all(a, 2, c, &q);
        return wrap(e->type, &q, xfmt("cs_list_repeat(%s, %s, %s, %d)", c[0], c[1], td(e->type->elem), loc));
    case I_LIST_CONTAINS: {
        char *l = borrow1(a[0], &q);
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // the list is released if the element leaves early
        char *v = addr_of(a[1], &q);
        pop_escope(false);
        return wrap(t_bool, &q, xfmt("cs_list_contains(%s, %s, %s)", l, v, td(a[0]->type->elem)));
    }
    case I_STR_CONCAT: {
        CExpr *b = concat_build(e);
        if (b) return strbuild_x(b);
        borrow_all(a, 2, c, &q);
        return wrap(t_string, &q, xfmt("cs_str_concat(%s, %s)", c[0], c[1]));
    }
    case I_STR_CONTAINS:
        borrow_all(a, 2, c, &q);
        return wrap(t_bool, &q, xfmt("cs_str_contains(%s, %s)", c[0], c[1]));
    case I_STR_DECODE:
        borrow_all(a, 2, c, &q);
        return wrap(t_char, &q, xfmt("cs_str_decode(%s, %s)", c[0], c[1]));
    case I_STR_CHARLEN:
        borrow_all(a, 2, c, &q);
        return wrap(t_int, &q, xfmt("cs_str_charlen(%s, %s)", c[0], c[1]));
    case I_STR_FROM_BYTES:
        borrow_all(a, 1, c, &q);
        return wrap(t_string, &q, xfmt("cs_str_new(%s->data, %s->len)", c[0], c[0]));
    case I_STR_BYTES: {
        borrow_all(a, 1, c, &q);
        char *l = tmpn();
        sb_printf(&q.pre, "cs_list *%s = cs_list_new(%s, %s->len); if (%s->len) memcpy(%s->data, %s->d, (size_t)%s->len); %s->len = %s->len; ",
                  l, td(t_byte), c[0], c[0], l, c[0], c[0], l, c[0]);
        return wrap(e->type, &q, l);
    }
    case I_STR_FROM_CHAR:
        borrow_all(a, 1, c, &q);
        return wrap(t_string, &q, xfmt("cs_str_from_char(%s)", c[0]));
    case I_MAP_HAS: {
        char *m = borrow1(a[0], &q);
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // the map is released if the key leaves early
        char *k = addr_of(a[1], &q);
        pop_escope(false);
        return wrap(t_bool, &q, xfmt("cs_map_has(%s, %s, %s)", m, k, map_tds(a[0]->type)));
    }
    case I_MAP_GETOPT: {
        Type *mt = a[0]->type, *vt = mt->val;
        char *m = borrow1(a[0], &q);
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // the map is released if the key leaves early
        char *k = addr_of(a[1], &q);
        pop_escope(false);
        char *p = tmpn();
        const char *tds = map_tds(mt);
        sb_printf(&q.pre, "%s *%s = cs_map_find(%s, %s, %s); ", ctype(vt), p, m, k, tds);
        char *got = retain_x(vt, xfmt("(*%s)", p));
        if (type_opt_is_pointer(e->type)) return wrap(e->type, &q, xfmt("(%s ? %s : NULL)", p, got));
        const char *ct = ctype(e->type);       // twice the same type: worked out once
        return wrap(e->type, &q, xfmt("(%s ? (%s){ true, %s } : (%s){0})", p, ct, got, ct));
    }
    case I_MAP_SET: {
        Type *mt = a[0]->type;
        char *m = lv(a[0], &q), *v = tmpn();
        // the key is worked out before the value, as written (in the C that is written; this compiler,
        // like GCC always did, takes the value's expression first)
        char *kt = tmpn();
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // released if the key or the value leaves early
        push_escope(0, 0);
        scope_add(kt, mt->elem);        // (the key, if the value does)
        char *vx = ex(a[2]);
        pop_escope(false);
        const char *cvt = ctype(mt->val);
        char *kx = ex(a[1]);
        pop_escope(false);
        sb_printf(&q.pre, "%s %s = %s; %s %s = %s; ", ctype(mt->elem), kt, kx, cvt, v, vx);
        char *ex_ = tmpn(), *slot = tmpn();
        char *rel_v = release_s(mt->val, xfmt("(*%s)", slot));
        char *rel_k = release_s(mt->elem, kt);
        const char *tds = map_tds(mt);
        sb_printf(&q.pre, "bool %s; %s *%s = cs_map_put(&%s, &%s, %s, &%s); if (%s) { %s %s } ", ex_, ctype(mt->val), slot, m, kt, tds, ex_, ex_,
                  rel_k, rel_v);
        return wrap(t_void, &q, xfmt("*%s = %s", slot, v));
    }
    case I_MAP_REMOVE: {
        Type *mt = a[0]->type;
        char *m = lv(a[0], &q);
        push_escope(0, 0);
        scope_add_seq(&q, 0);
        char *k = addr_of(a[1], &q);
        pop_escope(false);
        return wrap(t_void, &q, xfmt("cs_map_remove(&%s, %s, %s)", m, k, map_tds(mt)));
    }
    case I_MAP_CLEAR: {
        char *m = lv(a[0], &q);
        return wrap(t_void, &q, xfmt("cs_map_clear(&%s, %s)", m, map_tds(a[0]->type)));
    }
    case I_MAP_CAP:
        borrow_all(a, 1, c, &q);
        return wrap(t_int, &q, xfmt("cs_map_cap(%s)", c[0]));
    case I_MAP_LIVE:
        borrow_all(a, 2, c, &q);
        return wrap(t_bool, &q, xfmt("cs_map_live(%s, %s, %s)", c[0], c[1], map_tds(a[0]->type)));
    case I_MAP_KEY_AT: case I_MAP_VAL_AT: {
        borrow_all(a, 2, c, &q);
        Type *mt = a[0]->type;
        bool key = e->op == I_MAP_KEY_AT;
        Type *rt = key ? mt->elem : mt->val;
        const char *tds = map_tds(mt);
        return wrap(rt, &q, retain_x(rt, xfmt("(*(%s *)cs_map_%s_at(%s, %s, %s))", ctype(rt), key ? "key" : "val", c[0], c[1], tds)));
    }
    case I_SET_ADD: {
        Type *mt = a[0]->type;
        char *m = lv(a[0], &q);
        push_escope(0, 0);
        scope_add_seq(&q, 0);
        char *put = map_put_x(m, mt, a[1], NULL);
        pop_escope(false);
        sb_puts(&q.pre, put);
        return wrap(t_void, &q, "(void)0");
    }
    case I_RANGE_HAS: {
        borrow_all(a, 2, c, &q);
        char *r = tmpn(), *x = tmpn();
        sb_printf(&q.pre, "cs_range %s = %s; int64_t %s = %s; ", r, c[0], x, c[1]);
        return wrap(t_bool, &q, xfmt("(%s >= %s.lo && %s < %s.hi)", x, r, x, r));
    }
    case I_PRINT: case I_WRITE:
        borrow_all(a, 1, c, &q);
        return wrap(t_void, &q, xfmt("cs_print(%s, %s)", c[0], e->op == I_PRINT ? "true" : "false"));
    case I_EPRINT:
        borrow_all(a, 1, c, &q);
        return wrap(t_void, &q, xfmt("cs_eprint(%s)", c[0]));
    case I_READ_LINE: return "cs_read_line()";
    case I_READ_ALL: return "cs_read_all()";
    case I_PARSE_INT: case I_PARSE_FLOAT: {
        borrow_all(a, 1, c, &q);
        char *v = tmpn(), *ok = tmpn();
        bool is_int = e->op == I_PARSE_INT;
        sb_printf(&q.pre, "%s %s = 0; bool %s = cs_parse_%s(%s, &%s); ", is_int ? "int64_t" : "double", v, ok, is_int ? "int" : "float", c[0], v);
        return wrap(e->type, &q, xfmt("((%s){ %s, %s })", ctype(e->type), ok, v));
    }
    case I_ABS: {
        borrow_all(a, 1, c, &q);
        Type *t = e->type;
        if (type_is_float(t)) return wrap(t, &q, xfmt("fabs(%s)", c[0]));
        if (!type_is_signed(t)) return wrap(t, &q, c[0]);
        char *v = tmpn();
        sb_printf(&q.pre, "%s %s = %s; ", ctype(t), v, c[0]);
        return wrap(t, &q, xfmt("(%s < 0 ? CS_NEG(%s, %d, %s, %s, %d) : %s)", v, ctype(t), arith_code(t, AR_ABS), int_min(t), v, loc, v));
    }
    case I_CMATH:
        borrow_all(a, e->nargs, c, &q);
        if (e->nargs == 1) return wrap(t_float, &q, xfmt("%s(%s)", e->sval, c[0]));
        return wrap(t_float, &q, xfmt("%s(%s, %s)", e->sval, c[0], c[1]));
    case I_EXIT:
        borrow_all(a, 1, c, &q);
        return wrap(t_void, &q, xfmt("cs_exit(%s)", c[0]));
    case I_ARGS: return xfmt("cs_args(%s)", td(t_string));
    case I_CLOCK: return "cs_clock()";
    case I_NOW: return "cs_now()";
    case I_SLEEP:
        borrow_all(a, 1, c, &q);
        return wrap(t_void, &q, xfmt("cs_sleep(%s)", c[0]));
    case I_SEED:
        borrow_all(a, 1, c, &q);
        return wrap(t_void, &q, xfmt("cs_seed(%s)", c[0]));
    case I_LIST_DIR:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_list_dir(%s, %s)", c[0], td(t_string)));
    case I_APPEND_FILE:
        borrow_all(a, 2, c, &q);
        return wrap(t_bool, &q, xfmt("cs_append_file(%s, %s)", c[0], c[1]));
    case I_FILE_EXISTS:
        borrow_all(a, 1, c, &q);
        return wrap(t_bool, &q, xfmt("cs_file_exists(%s)", c[0]));
    case I_REMOVE_FILE:
        borrow_all(a, 1, c, &q);
        return wrap(t_bool, &q, xfmt("cs_remove_file(%s)", c[0]));
    case I_RANDOM: return "cs_random()";
    case I_PY_IMPORT:
        return xfmt("cs_py_import(\"%s\", %d)", c_escape(e->sval, e->slen), loc);
    case I_PY_GETATTR:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_py_getattr(%s, \"%s\", %d)", c[0], c_escape(e->sval, e->slen), loc));
    case I_PY_SETATTR:
        borrow_all(a, 2, c, &q);
        return wrap(t_void, &q, xfmt("cs_py_setattr(%s, \"%s\", %s, %d)", c[0], c_escape(e->sval, e->slen), c[1], loc));
    case I_PY_CALL: {
        char **cc = xalloc(sizeof(char *) * (size_t)(e->nargs + 1));
        borrow_all(a, e->nargs, cc, &q);
        SB args = {0};
        for (int i = 1; i < e->nargs; i++) sb_printf(&args, "%s%s", i > 1 ? ", " : "", cc[i]);
        if (e->nargs == 1) return wrap(e->type, &q, xfmt("cs_py_call(%s, NULL, 0, %d)", cc[0], loc));
        return wrap(e->type, &q, xfmt("cs_py_call(%s, (PyObject *[]){ %s }, %d, %d)", cc[0], sb_str(&args), e->nargs - 1, loc));
    }
    case I_PY_GETITEM:
        borrow_all(a, 2, c, &q);
        return wrap(e->type, &q, xfmt("cs_py_getitem(%s, %s, %d)", c[0], c[1], loc));
    case I_PY_SETITEM:
        borrow_all(a, 3, c, &q);
        return wrap(t_void, &q, xfmt("cs_py_setitem(%s, %s, %s, %d)", c[0], c[1], c[2], loc));
    case I_PY_TO:
        py_helpers(e->type);
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("frompy_%d(%s, %d)", e->type->id, c[0], loc));
    case I_PY_FROM:
        py_helpers(a[0]->type);
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("topy_%d(%s, %d)", a[0]->type->id, c[0], loc));
    case I_PY_BINOP: {
        borrow_all(a, 2, c, &q);
        int op = (int)e->ival;
        return wrap(e->type, &q, xfmt("cs_py_binop('%c', %s, %s, %d)", op == OP_ADD ? '+' : op == OP_SUB ? '-' : op == OP_MUL ? '*' : op == OP_DIV ? '/' : '%', c[0], c[1], loc));
    }
    case I_PY_CMP:
        borrow_all(a, 2, c, &q);
        return wrap(t_bool, &q, xfmt("cs_py_cmp(%s, %s, %s, %d)", py_cmp_name((int)e->ival), c[0], c[1], loc));
    case I_PY_LEN:
        borrow_all(a, 1, c, &q);
        return wrap(t_int, &q, xfmt("cs_py_len(%s, %d)", c[0], loc));
    case I_PY_ITER:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_py_iter(%s, %d)", c[0], loc));
    case I_PY_NEXT:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_py_next(%s, %d)", c[0], loc));
    case I_WEAK_NEW:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_weak_of((cs_obj *)%s)", c[0]));
    case I_WEAK_GET:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("((%s)cs_weak_get(%s))", ctype(e->type), c[0]));
    case I_PY_ATTEMPT:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_py_attempt(%s)", c[0]));
    case I_FOREIGN: return foreign_call_x(e);
    case I_CPP_NEW: {
        TypeDecl *d = e->type->decl;
        cpp_type(d);
        return xfmt("cs_foreign_new(csw_new_%s(%d), csw_del_%s)", d->name, loc, d->name);
    }
    case I_PAR_FOR:
        borrow_all(a, 2, c, &q);
        return wrap(t_void, &q, xfmt("cs_parallel_for(%s, %s)", c[0], c[1]));
    case I_PAR_RUN:
        borrow_all(a, 1, c, &q);
        return wrap(t_void, &q, xfmt("cs_parallel_run(%s)", c[0]));
    case I_PAR_CHUNKS:
        borrow_all(a, 1, c, &q);
        return wrap(t_int, &q, xfmt("cs_par_chunks(%s)", c[0]));
    case I_LIST_UNIQUE: {
        char *l = lv(a[0], &q);
        return wrap(t_void, &q, xfmt("cs_list_unique(&%s, %s)", l, td(a[0]->type->elem)));
    }
    case I_LIST_EXTEND: {
        char *other = tmpn();
        sb_printf(&q.pre, "cs_list *%s = %s; ", other, ex(a[1]));
        sb_printf(&q.post, "%s ", release_s(a[1]->type, other));
        if (managed(a[1]->type)) seq_own(&q, other, a[1]->type);
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // the list to add is released if the place leaves early
        char *l = lv(a[0], &q);
        pop_escope(false);
        return wrap(t_void, &q, xfmt("cs_list_extend(&%s, %s, %s)", l, other, td(a[0]->type->elem)));
    }
    case I_MUTEX_NEW: {
        char *v = tmpn();
        char *x = ex(a[0]);
        sb_printf(&q.pre, "%s %s = %s; ", ctype(a[0]->type), v, x);
        return wrap(e->type, &q, xfmt("cs_mutex_new(%s, &%s)", td(a[0]->type), v));
    }
    case I_SPAWN:
        borrow_all(a, 1, c, &q);
        return wrap(t_void, &q, xfmt("cs_spawn_task(%s, %d)", c[0], loc));
    case I_TASK_NEW:
        return xfmt("cs_task_new(%s)", e->type->elem == t_void ? "NULL" : td(e->type->elem));
    case I_TASK_PUT: {
        // the task is the spawned function's own copy, which nothing changes; the result moves into it
        borrow_all(a, 1, c, &q);
        if (e->nargs == 1) return wrap(t_void, &q, xfmt("cs_task_put(%s, NULL)", c[0]));
        char *v = tmpn();
        char *x = ex(a[1]);
        sb_printf(&q.pre, "%s %s = %s; ", ctype(a[1]->type), v, x);
        return wrap(t_void, &q, xfmt("cs_task_put(%s, &%s)", c[0], v));
    }
    case I_TASK_JOIN: {
        borrow_all(a, 1, c, &q);
        if (e->type == t_void) return wrap(t_void, &q, xfmt("cs_task_join(%s, NULL, %d)", c[0], loc));
        char *r = tmpn();
        sb_printf(&q.pre, "%s %s; ", ctype(e->type), r);
        return wrap(e->type, &q, xfmt("(cs_task_join(%s, &%s, %d), %s)", c[0], r, loc, r));
    }
    case I_CHAN_NEW:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_chan_new(%s, %s, %d)", c[0], td(e->type->elem), loc));
    case I_CHAN_SEND: {
        // the channel takes a holding of its own on the value
        borrow_all(a, 2, c, &q);
        char *v = tmpn();
        sb_printf(&q.pre, "%s %s = %s; ", ctype(a[1]->type), v, retain_x(a[1]->type, c[1]));
        return wrap(t_void, &q, xfmt("cs_chan_send(%s, &%s, %d)", c[0], v, loc));
    }
    case I_CHAN_RECEIVE: case I_CHAN_TRY: {
        Type *ot = e->type;
        char *r = tmpn();
        const char *w = e->op == I_CHAN_RECEIVE ? "true" : "false";
        borrow_all(a, 1, c, &q);
        if (type_opt_is_pointer(ot)) {
            sb_printf(&q.pre, "%s %s = NULL; ", ctype(ot), r);
            return wrap(ot, &q, xfmt("(cs_chan_receive(%s, &%s, %s, %d), %s)", c[0], r, w, loc, r));
        }
        sb_printf(&q.pre, "%s %s = {0}; ", ctype(ot), r);
        return wrap(ot, &q, xfmt("(%s.has = cs_chan_receive(%s, &%s.v, %s, %d), %s)", r, c[0], r, w, loc, r));
    }
    case I_CHAN_CLOSE:
        borrow_all(a, 1, c, &q);
        return wrap(t_void, &q, xfmt("cs_chan_close(%s, %d)", c[0], loc));
    case I_ATOMIC_NEW:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_atomic_new(%s)", c[0]));
    case I_ATOMIC_GET:
        borrow_all(a, 1, c, &q);
        return wrap(t_int, &q, xfmt("cs_atomic_get(%s)", c[0]));
    case I_ATOMIC_ADD:
        borrow_all(a, 2, c, &q);
        return wrap(t_int, &q, xfmt("cs_atomic_add(%s, %s)", c[0], c[1]));
    case I_ATOMIC_SET:
        borrow_all(a, 2, c, &q);
        return wrap(t_void, &q, xfmt("cs_atomic_set(%s, %s)", c[0], c[1]));
    case I_STREAM_NEXT: {
        // the stream is held for the length of the call: the generator's body is free to drop other holders
        Type *ot = e->type;
        char *g = tmpn(), *r = tmpn();
        int lid = locid(e->loc);
        const char *cot = ctype(ot);
        char *gx = ex(a[0]);
        if (type_opt_is_pointer(ot))
            return xfmt("({ cs_gen *%s = %s; %s %s = NULL; if (!cs_gen_next(%s, &%s, %d)) %s = NULL; cs_gen_release(%s); %s; })",
                        g, gx, cot, r, g, r, lid, r, g, r);
        return xfmt("({ cs_gen *%s = %s; %s %s = {0}; %s.has = cs_gen_next(%s, &%s.v, %d); cs_gen_release(%s); %s; })",
                    g, gx, cot, r, r, g, r, lid, g, r);
    }
    case I_ENV:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_env(%s)", c[0]));
    case I_READ_FILE:
        borrow_all(a, 1, c, &q);
        return wrap(e->type, &q, xfmt("cs_read_file(%s)", c[0]));
    case I_WRITE_FILE:
        borrow_all(a, 2, c, &q);
        return wrap(t_bool, &q, xfmt("cs_write_file(%s, %s)", c[0], c[1]));
    default:
        return "0";
    }
}

static char *conv_x(CExpr *e) {
    Type *from = e->a->type, *to = e->type;
    char *v = ex(e->a);
    int loc = locid(e->loc);
    const char *CT = ctype(to);
    if (type_is_float(to)) return xfmt("((%s)(%s))", CT, v);
    if (type_is_float(from)) {
        const char *lo, *hi;
        switch (to->kind) {
        case TY_I8: lo = "-128.0"; hi = "127.0"; break;
        case TY_I16: lo = "-32768.0"; hi = "32767.0"; break;
        case TY_I32: lo = "-2147483648.0"; hi = "2147483647.0"; break;
        case TY_U8: lo = "0.0"; hi = "255.0"; break;
        case TY_U16: lo = "0.0"; hi = "65535.0"; break;
        case TY_U32: lo = "0.0"; hi = "4294967295.0"; break;
        case TY_U64: lo = "0.0"; hi = "18446744073709549568.0"; break;
        default: lo = "-9223372036854775808.0"; hi = "9223372036854774784.0"; break;
        }
        return xfmt("((%s)cs_f2i_check(trunc((double)(%s)), %s, %s, \"%s\", %d))", CT, v, lo, hi, type_str(to), loc);
    }
    if (!chk(e)) return xfmt("((%s)(%s))", CT, v);
    const char *lo, *hi;
    switch (to->kind) {
    case TY_I8: lo = "INT8_MIN"; hi = "INT8_MAX"; break;
    case TY_I16: lo = "INT16_MIN"; hi = "INT16_MAX"; break;
    case TY_I32: lo = "INT32_MIN"; hi = "INT32_MAX"; break;
    case TY_U8: lo = "0"; hi = "UINT8_MAX"; break;
    case TY_U16: lo = "0"; hi = "UINT16_MAX"; break;
    case TY_U32: lo = "0"; hi = "UINT32_MAX"; break;
    case TY_U64: lo = "0"; hi = "UINT64_MAX"; break;
    case TY_CHAR: lo = "0"; hi = "0x10FFFF"; break;
    default: lo = "INT64_MIN"; hi = "INT64_MAX"; break;
    }
    return xfmt("CS_CONV(%s, %s, %s, %s, \"%s\", %d)", CT, lo, hi, v, type_str(to), loc);
}

static char *strbuild_x(CExpr *e) {
    char *b = tmpn();
    SB s = {0};
    sb_printf(&s, "({ cs_buf %s; %s.p = NULL; %s.len = %s.cap = 0; ", b, b, b, b);
    // a part that can leave early: every part is worked out before the buffer is filled
    char **pre = NULL;
    if (can_leave(e)) {
        pre = xalloc(sizeof(char *) * (size_t)(e->nargs + 1));
        push_escope(0, 0);
        for (int i = 0; i < e->nargs; i++) {
            CExpr *p = e->args[i];
            if (is_lit(p)) continue;
            pre[i] = tmpn();
            char *x = ex(p);
            sb_printf(&s, "%s %s = %s; ", ctype(p->type), pre[i], x);
            scope_add(pre[i], p->type);
        }
        pop_escope(false);
    }
    for (int i = 0; i < e->nargs; i++) {
        CExpr *p = e->args[i];
        const char *fmt = e->fmts ? e->fmts[i] : NULL;
        if (p->kind == CE_STR && !fmt) {
            if (p->slen) sb_printf(&s, "cs_buf_put(&%s, \"%s\", %d); ", b, c_escape(p->sval, p->slen), p->slen);
            continue;
        }
        Seq q = {0};
        char *v;
        if (pre && pre[i]) {
            v = pre[i];
            if (managed(p->type)) sb_printf(&q.post, "%s ", release_s(p->type, v));
        } else v = borrow1(p, &q);
        Type *t = p->type;
        sb_printf(&s, "{ %s", sb_str(&q.pre));
        if (fmt) {
            int width = 0, prec = -1;
            bool hex = false;
            const char *f = fmt;
            while (*f >= '0' && *f <= '9') width = width * 10 + (*f++ - '0');
            if (*f == '.') { f++; prec = 0; while (*f >= '0' && *f <= '9') prec = prec * 10 + (*f++ - '0'); }
            if (*f == 'x') hex = true;
            char *st = tmpn();
            sb_printf(&s, "int64_t %s = %s.len; ", st, b);
            if (hex) sb_printf(&s, "cs_show_hex(&%s, (uint64_t)%s); ", b, v);
            else if (prec >= 0) sb_printf(&s, "cs_show_fixed(&%s, (double)%s, %d); ", b, v, prec);
            else sb_printf(&s, "%s(&%s, %s, false); ", hname(t, "show"), b, v);
            if (width) sb_printf(&s, "cs_pad(&%s, %s, %d, %s); ", b, st, width, type_is_number(t) ? "false" : "true");
        } else {
            sb_printf(&s, "%s(&%s, %s, false); ", hname(t, "show"), b, v);
        }
        sb_printf(&s, "%s } ", sb_str(&q.post));
    }
    sb_printf(&s, "cs_buf_take(&%s); })", b);
    return xstrndup(s.data, s.len);
}

static char *block_x(CExpr *e) {
    SB sb = {0};
    SB *save = o;
    o = &sb;
    push_escope(0, 0);
    st_list(e->stmts, e->nstmts);
    char *r = NULL;
    if (e->a && e->type != t_void) {
        r = tmpn();
        char *x = ex(e->a);
        line("%s %s = %s;", ctype(e->type), r, x);
    } else if (e->a) {
        line("%s;", ex(e->a));
    }
    pop_escope(true);
    o = save;
    if (r) return xfmt("({ %s %s; })", sb_str(&sb), r);
    return xfmt("({ %s })", sb_str(&sb));
}

static char *ex(CExpr *e) {
    Type *t = e->type;
    if (t->kind == TY_ERROR) return "0";
    if (is_path(e)) {
        if (e->kind == CE_STR || e->kind == CE_NONE) return peek(e);
        return retain_x(t, peek(e));
    }
    int loc = locid(e->loc);
    Seq q = {0};
    char *c[4] = {0};
    switch (e->kind) {
    case CE_MAP_GET: {
        Type *mt = e->a->type;
        if (e->empty) {
            // read as part of a change (`m[k] += f()`): a missing key gets the empty value now
            char *l = lv(e, &q);
            return wrap(t, &q, retain_x(t, l));
        }
        char *m = borrow1(e->a, &q);
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // the map is released if the key leaves early
        char *k = addr_of(e->b, &q);
        pop_escope(false);
        const char *tds = map_tds(mt);
        return wrap(t, &q, retain_x(t, xfmt("(*(%s *)cs_map_get(%s, %s, %s, %d))", ctype(t), m, k, tds, loc)));
    }
    case CE_FIELD: case CE_TUPLE_GET: case CE_ENUM_GET: case CE_INDEX: {
        // the base is a temporary: take the part out, then let the rest go
        CExpr tmpv = *e;
        CVar fake = {0};
        char *b = tmpn();
        if (e->kind == CE_INDEX && e->a->type->kind == TY_ARRAY) return wrap(t, &q, retain_x(t, look(e, &q)));
        if (e->kind == CE_INDEX) {
            CExpr *ops[2] = { e->a, e->b };
            borrow_all(ops, 2, c, &q);
            bool is_str = e->a->type == t_string;
            char *idx = e->index2 ? (chk(e) ? xfmt("cs_idx_end(%s, %s->len, %d)", c[1], c[0], loc) : xfmt("(%s->len - %s)", c[0], c[1]))
                                  : (chk(e) ? xfmt("cs_idx(%s, %s->len, %d, %s)", c[1], c[0], loc, is_str ? "true" : "false") : c[1]);
            if (is_str) return wrap(t, &q, xfmt("%s->d[%s]", c[0], idx));
            return wrap(t, &q, retain_x(t, xfmt("((%s *)%s->data)[%s]", ctype(t), c[0], idx)));
        }
        char *bx = ex(e->a);
        sb_printf(&q.pre, "%s %s = %s; ", ctype(e->a->type), b, bx);
        if (managed(e->a->type)) sb_printf(&q.post, "%s ", release_s(e->a->type, b));
        fake.cname = b;
        fake.type = e->a->type;
        CExpr base = { .kind = CE_VAR, .type = e->a->type, .var = &fake };
        tmpv.a = &base;
        return wrap(t, &q, retain_x(t, peek(&tmpv)));
    }
    case CE_OPT_GET:
        if (type_opt_is_pointer(e->a->type)) return ex(e->a);
        return xfmt("(%s).v", ex(e->a));
    case CE_UPCAST: case CE_DOWNCAST: {
        char *x = ex(e->a);
        return xfmt("((%s)%s)", ctype(t), x);
    }
    case CE_UNOP: {
        char *x = ex(e->a);
        if (e->op == OP_BITNOT) return xfmt("((%s)~(%s))", ctype(t), x);
        if (chk(e) && type_is_int(t)) return xfmt("CS_NEG(%s, %d, %s, %s, %d)", ctype(t), arith_code(t, AR_NEG), int_min(t), x, loc);
        return xfmt("(-(%s))", x);
    }
    case CE_BINOP: {
        CExpr *ops[2] = { e->a, e->b };
        borrow_all(ops, 2, c, &q);
        const char *CT = ctype(t);
        char *r;
        if (type_is_float(t)) {
            const char *op = e->op == OP_ADD ? "+" : e->op == OP_SUB ? "-" : e->op == OP_MUL ? "*" : "/";
            if (e->op == OP_MOD) r = xfmt("fmod(%s, %s)", c[0], c[1]);
            else r = xfmt("(%s %s %s)", c[0], op, c[1]);
            return wrap(t, &q, r);
        }
        bool sg = type_is_signed(t);
        switch (e->op) {
        case OP_ADD: case OP_SUB: case OP_MUL: {
            const char *nm = e->op == OP_ADD ? "ADD" : e->op == OP_SUB ? "SUB" : "MUL";
            const char *op = e->op == OP_ADD ? "+" : e->op == OP_SUB ? "-" : "*";
            if (e->wrapping) r = xfmt("CS_WRAP(%s, %s, %s, %s, %s)", CT, uint_of(t), c[0], op, c[1]);
            else if (chk(e)) {
                // A sum that does not fit gives the stop one operand, from which it works out the other.
                // Which one is kept costs nothing: a number, or a variable that lives on anyway; and of
                // two worked-out values the left one, as the right one is where the sum goes.
                bool keep_left = e->op == OP_ADD && (e->a->kind == CE_INT || (e->b->kind != CE_INT && e->b->kind != CE_VAR && e->a->kind != CE_VAR));
                r = xfmt("CS_%s%s(%s, %d, %s, %s, %d)", nm, keep_left ? "L" : "", CT, arith_code(t, 0), c[0], c[1], loc);
            }
            else r = xfmt("(%s %s %s)", c[0], op, c[1]);
            break;
        }
        case OP_DIV: case OP_MOD: {
            const char *nm = e->op == OP_DIV ? "DIV" : "MOD";
            if (!chk(e)) r = xfmt("((%s)(%s %s %s))", CT, c[0], e->op == OP_DIV ? "/" : "%", c[1]);
            else if (sg) r = xfmt("CS_%sS(%s, %d, %s, %s, %s, %d)", nm, CT, arith_code(t, 0), int_min(t), c[0], c[1], loc);
            else r = xfmt("CS_%sU(%s, %d, %s, %s, %d)", nm, CT, arith_code(t, 0), c[0], c[1], loc);
            break;
        }
        case OP_SHL:
            r = chk(e) ? xfmt("CS_SHL(%s, %s, %d, %s, %s, %d)", CT, uint_of(t), type_bits(t), c[0], c[1], loc) : xfmt("((%s)((%s)%s << %s))", CT, uint_of(t), c[0], c[1]);
            break;
        case OP_SHR:
            r = chk(e) ? xfmt("CS_SHR(%s, %d, %s, %s, %d)", CT, type_bits(t), c[0], c[1], loc) : xfmt("((%s)(%s >> %s))", CT, c[0], c[1]);
            break;
        case OP_BAND: r = xfmt("((%s)(%s & %s))", CT, c[0], c[1]); break;
        case OP_BOR: r = xfmt("((%s)(%s | %s))", CT, c[0], c[1]); break;
        default: r = xfmt("((%s)(%s ^ %s))", CT, c[0], c[1]); break;
        }
        return wrap(t, &q, r);
    }
    case CE_CMP: {
        CExpr *ops[2] = { e->a, e->b };
        borrow_all(ops, 2, c, &q);
        Type *ot = e->a->type;
        const char *op = e->op == OP_EQ ? "==" : e->op == OP_NE ? "!=" : e->op == OP_LT ? "<" : e->op == OP_LE ? "<=" : e->op == OP_GT ? ">" : ">=";
        if (is_scalar(ot)) return wrap(t_bool, &q, xfmt("(%s %s %s)", c[0], op, c[1]));
        if (e->op == OP_EQ) return wrap(t_bool, &q, xfmt("%s(%s, %s)", hname(ot, "eq"), c[0], c[1]));
        if (e->op == OP_NE) return wrap(t_bool, &q, xfmt("(!%s(%s, %s))", hname(ot, "eq"), c[0], c[1]));
        return wrap(t_bool, &q, xfmt("(%s(%s, %s) %s 0)", hname(ot, "cmp"), c[0], c[1], op));
    }
    case CE_AND: {
        char *xb = ex(e->b);
        char *xa = ex(e->a);
        return xfmt("(%s && %s)", xa, xb);
    }
    case CE_OR: {
        char *xb = ex(e->b);
        char *xa = ex(e->a);
        return xfmt("(%s || %s)", xa, xb);
    }
    case CE_NOT: return xfmt("(!%s)", ex(e->a));
    case CE_COND: {
        char *xc = ex(e->c);
        char *xb = ex(e->b);
        char *xa = ex(e->a);
        return xfmt("(%s ? %s : %s)", xa, xb, xc);
    }
    case CE_CALL: case CE_CALL_VIRT: return call_x(e);
    case CE_CALL_IFACE: {
        char *r = tmpn();
        sb_printf(&q.pre, "cs_iface %s = %s; ", r, ex(e->args[0]));
        SB args = {0};
        sb_printf(&args, "%s.obj", r);
        // what is already worked out is released if a later argument leaves early (`try`)
        push_escope(0, 0);
        scope_add(r, e->args[0]->type);
        for (int i = 1; i < e->nargs; i++) {
            char *tn = tmpn();
            if (e->refs && e->refs[i]) {
                char *l = lv(e->args[i], &q);
                sb_printf(&q.pre, "%s *%s = &%s; ", ctype(e->args[i]->type), tn, l);
            } else {
                char *x = ex(e->args[i]);
                sb_printf(&q.pre, "%s %s = %s; ", ctype(e->args[i]->type), tn, x);
                scope_add(tn, e->args[i]->type);
            }
            sb_printf(&args, ", %s", tn);
        }
        pop_escope(false);
        return wrap(t, &q, traced(t, e, xfmt("(%s%s.tab[%d])(%s)", fnptr_cast(t, "void *", e->args, 1, e->nargs, e->refs), r, e->index, sb_str(&args))));
    }
    case CE_CALL_CLOSURE: {
        char *f = borrow1(e->a, &q);
        if (is_path(e->a) && e->nargs) {
            // the function value is read before its arguments are worked out
            char *fv = tmpn();
            sb_printf(&q.pre, "cs_closure *%s = %s; ", fv, f);
            f = fv;
        }
        SB args = {0};
        sb_puts(&args, f);
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // a function value worked out here
        for (int i = 0; i < e->nargs; i++) {
            char *tn = tmpn();
            char *x = ex(e->args[i]);
            sb_printf(&q.pre, "%s %s = %s; ", ctype(e->args[i]->type), tn, x);
            scope_add(tn, e->args[i]->type);
            sb_printf(&args, ", %s", tn);
        }
        pop_escope(false);
        return wrap(t, &q, traced(t, e, xfmt("(%s%s->fn)(%s)", fnptr_cast(t, "cs_closure *", e->args, 0, e->nargs, NULL), f, sb_str(&args))));
    }
    case CE_INTR: return intr_x(e);
    case CE_LIST: {
        Type *et = t->elem;
        char *l = tmpn();
        SB s = {0};
        sb_printf(&s, "({ cs_list *%s = cs_list_new(%s, %d); ", l, td(et), e->nargs);
        push_escope(0, 0);
        scope_add(l, t);
        for (int i = 0; i < e->nargs; i++) {
            char *x = ex(e->args[i]);
            sb_printf(&s, "((%s *)%s->data)[%d] = %s; %s->len = %d; ", ctype(et), l, i, x, l, i + 1);
        }
        pop_escope(false);
        sb_printf(&s, "%s; })", l);
        return xstrndup(s.data, s.len);
    }
    case CE_MAP: case CE_SET: {
        char *m = tmpn();
        SB s = {0};
        sb_printf(&s, "({ cs_map *%s = cs_map_new(); ", m);
        push_escope(0, 0);
        scope_add(m, t);
        if (e->kind == CE_SET) {
            for (int i = 0; i < e->nargs; i++) sb_printf(&s, "{ %s } ", map_put_x(m, t, e->args[i], NULL));
        } else {
            for (int i = 0; i + 1 < e->nargs; i += 2) {
                char *kt = tmpn(), *v = tmpn(), *ex_ = tmpn(), *slot = tmpn();
                char *kx = ex(e->args[i]);
                push_escope(0, 0);
                scope_add(kt, t->elem);             // the key is released if the value leaves early
                char *vx = ex(e->args[i + 1]);
                pop_escope(false);
                char *rel_v = release_s(t->val, xfmt("(*%s)", slot));
                char *rel_k = release_s(t->elem, kt);
                const char *tds = map_tds(t);
                const char *cvt = ctype(t->val);        // twice the same type: worked out once
                sb_printf(&s, "{ %s %s = %s; %s %s = %s; bool %s; %s *%s = cs_map_put(&%s, &%s, %s, &%s); if (%s) { %s %s } *%s = %s; } ",
                          ctype(t->elem), kt, kx, cvt, v, vx, ex_, cvt, slot, m, kt, tds, ex_, ex_,
                          rel_k, rel_v, slot, v);
            }
        }
        pop_escope(false);
        sb_printf(&s, "%s; })", m);
        return xstrndup(s.data, s.len);
    }
    case CE_ARRAY: {
        char *r = tmpn();
        SB s = {0};
        const char *ct = ctype(t);
        if (!e->index) {
            sb_printf(&s, "({ %s %s = {0}; ", ct, r);
            push_escope(0, 0);
            scope_add(r, t);
            for (int i = 0; i < e->nargs; i++) sb_printf(&s, "%s.e[%d] = %s; ", r, i, ex(e->args[i]));
            pop_escope(false);
            sb_printf(&s, "%s; })", r);
            return xstrndup(s.data, s.len);
        }
        if (all_zero(e)) return xfmt("((%s){0})", ct);
        // the same few values over and over: worked out once, then copied into place
        Type *et = t->elem;
        sb_puts(&s, "({ ");
        char **pv = xalloc(sizeof(char *) * (size_t)e->nargs);
        push_escope(0, 0);
        for (int i = 0; i < e->nargs; i++) {
            pv[i] = tmpn();
            sb_printf(&s, "%s %s = %s; ", ctype(et), pv[i], ex(e->args[i]));
            scope_add(pv[i], et);
        }
        pop_escope(false);
        char *k = tmpn();
        sb_printf(&s, "%s %s; for (int64_t %s = 0; %s < %lld; %s += %d) { ", ct, r, k, k, (long long)t->alen, k, e->nargs);
        for (int i = 0; i < e->nargs; i++) sb_printf(&s, "%s.e[%s + %d] = %s; ", r, k, i, retain_x(et, pv[i]));
        sb_puts(&s, "} ");
        for (int i = 0; i < e->nargs; i++) sb_printf(&s, "%s ", release_s(et, pv[i]));
        sb_printf(&s, "%s; })", r);
        return xstrndup(s.data, s.len);
    }
    case CE_TUPLE: case CE_STRUCT: {
        char *r = tmpn();
        SB s = {0};
        sb_printf(&s, "({ %s %s = {0}; ", ctype(t), r);
        push_escope(0, 0);
        scope_add(r, t);
        for (int i = 0; i < e->nargs; i++) sb_printf(&s, "%s.f%d = %s; ", r, i, ex(e->args[i]));
        pop_escope(false);
        sb_printf(&s, "%s; })", r);
        return xstrndup(s.data, s.len);
    }
    case CE_ENUM: {
        if (!type_is_boxed_enum(t)) return xfmt("((int32_t)%d)", e->index);
        if (e->nargs == 0) { need(t); return xfmt("(&T%d_c%d)", t->id, e->index); }
        char *r = tmpn();
        SB s = {0};
        sb_printf(&s, "({ %s%s = cs_small_alloc0(sizeof(T%d)); %s->rc = 1; %s->tag = %d; ", ctype(t), r, t->id, r, r, e->index);
        push_escope(0, 0);
        scope_add(r, t);
        for (int i = 0; i < e->nargs; i++) sb_printf(&s, "%s->u.c%d.f%d = %s; ", r, e->index, i, ex(e->args[i]));
        pop_escope(false);
        sb_printf(&s, "%s; })", r);
        return xstrndup(s.data, s.len);
    }
    case CE_NEW: {
        char *r = tmpn();
        SB s = {0};
        sb_printf(&s, "({ %s%s = cs_small_alloc0(sizeof(T%d)); ((cs_obj *)%s)->rc = 1; ((cs_obj *)%s)->cls = &cls_%d; CS_LEAK_NEW(&cls_%d); ", ctype(t), r, t->id, r, r, t->id, t->id);
        push_escope(0, 0);
        scope_add(r, t);
        for (int i = 0; i < e->nargs; i++) sb_printf(&s, "%s->f%d = %s; ", r, i, ex(e->args[i]));
        pop_escope(false);
        sb_printf(&s, "%s; })", r);
        return xstrndup(s.data, s.len);
    }
    case CE_CLOSURE: {
        Func *f = e->fn;
        if (f->ncaptures == 0) return xfmt("(&clo_%d)", f->id);
        char *r = tmpn();
        SB s = {0};
        sb_printf(&s, "({ struct Clo_%d *%s = cs_small_alloc0(sizeof(struct Clo_%d)); %s->hdr.rc = 1; %s->hdr.fn = (void *)%s; %s->hdr.drop = dropclo_%d; %s->hdr.size = sizeof(struct Clo_%d); ",
                  f->id, r, f->id, r, r, f->cname, r, f->id, r, f->id);
        for (int i = 0; i < f->ncaptures; i++) {
            if (e->refs && e->refs[i]) sb_printf(&s, "%s->c%d = &%s; ", r, f->captures[i]->id, cv(e->args[i]->var));
            else sb_printf(&s, "%s->c%d = %s; ", r, f->captures[i]->id, ex(e->args[i]));
        }
        sb_printf(&s, "(cs_closure *)%s; })", r);
        return xstrndup(s.data, s.len);
    }
    case CE_FUNCREF:
        need_thunk(e->fn);
        return xfmt("(&clo_%d)", e->fn->id);
    case CE_CONV: return conv_x(e);
    case CE_OPT_WRAP: {
        if (type_opt_is_pointer(t)) return ex(e->a);
        char *x = ex(e->a);
        return xfmt("((%s){ true, %s })", ctype(t), x);
    }
    case CE_OPT_HAS: {
        char *v = borrow1(e->a, &q);
        if (type_opt_is_pointer(e->a->type)) return wrap(t_bool, &q, xfmt("(%s != NULL)", v));
        return wrap(t_bool, &q, xfmt("%s.has", v));
    }
    case CE_ENUM_TAG: {
        char *v = borrow1(e->a, &q);
        if (type_is_boxed_enum(e->a->type)) return wrap(t_int, &q, xfmt("((int64_t)%s->tag)", v));
        return wrap(t_int, &q, xfmt("((int64_t)%s)", v));
    }
    case CE_IS: {
        char *v = borrow1(e->a, &q);
        need(e->type2);
        return wrap(t_bool, &q, xfmt("cs_obj_is((cs_obj *)%s, &cls_%d)", v, e->type2->id));
    }
    case CE_TO_IFACE: {
        char *v = tmpn();
        if (e->a->type->kind == TY_STRUCT || e->a->type->kind == TY_ENUM) {
            int sid = e->a->type->id;
            need(e->a->type);
            if (can_leave(e->a)) {
                // it can leave early: worked out before the box exists
                char *sv = tmpn();
                char *x = ex(e->a);
                return xfmt("({ %s %s = %s; struct B%d *%s = cs_small_alloc0(sizeof(struct B%d)); %s->hdr.rc = 1; %s->hdr.cls = &cls_%d; CS_LEAK_NEW(&cls_%d); %s->v = %s; (cs_iface){ (cs_obj *)%s, cs_find_itab(&cls_%d, %d) }; })",
                            ctype(e->a->type), sv, x, sid, v, sid, v, v, sid, sid, v, sv, v, sid, t->id);
            }
            return xfmt("({ struct B%d *%s = cs_small_alloc0(sizeof(struct B%d)); %s->hdr.rc = 1; %s->hdr.cls = &cls_%d; CS_LEAK_NEW(&cls_%d); %s->v = %s; (cs_iface){ (cs_obj *)%s, cs_find_itab(&cls_%d, %d) }; })",
                        sid, v, sid, v, v, sid, sid, v, ex(e->a), v, sid, t->id);
        }
        char *x = ex(e->a);
        sb_printf(&q.pre, "%s %s = %s; ", ctype(e->a->type), v, x);
        return wrap(t, &q, xfmt("((cs_iface){ (cs_obj *)%s, cs_find_itab(((cs_obj *)%s)->cls, %d) })", v, v, t->id));
    }
    case CE_BLOCK: return block_x(e);
    case CE_STRBUILD: return strbuild_x(e);
    case CE_RANGE: {
        char *r = tmpn();
        char *xb = ex(e->b);
        char *xa = ex(e->a);
        return xfmt("({ cs_range %s; %s.lo = %s; %s.hi = %s; %s; })", r, r, xa, r, xb, r);
    }
    case CE_SLICE: {
        char *b = borrow1(e->a, &q);
        char *base = tmpn(), *lo = tmpn(), *hi = tmpn();
        push_escope(0, 0);
        scope_add_seq(&q, 0);           // released if a bound leaves early
        char *hx = e->c ? ex(e->c) : xfmt("%s->len", base);
        char *lx = e->b ? ex(e->b) : "0";
        pop_escope(false);
        sb_printf(&q.pre, "%s %s = %s; int64_t %s = %s; int64_t %s = %s; ", ctype(e->a->type), base, b, lo, lx, hi, hx);
        if (e->a->type == t_string) return wrap(t, &q, xfmt("cs_str_slice(%s, %s, %s, %d, %s)", base, lo, hi, loc, chk(e) ? "true" : "false"));
        return wrap(t, &q, xfmt("cs_list_slice(%s, %s, %s, %s, %d, %s)", base, lo, hi, td(t->elem), loc, chk(e) ? "true" : "false"));
    }
    default:
        return "0";
    }
}

// ---------------------------------------------------------------- statements

static void st(CStmt *s);

// Generators. A generator's variables live in a block of saved state (`g_`), its body
// becomes a function that continues from where the last `yield` left off, and dropping
// an unfinished generator releases whatever was alive at that `yield`.
static int gen_nyields;
static SB gen_drop;
static bool in_frame(CVar *v) { return fn->is_generator && strncmp(v->cname, "g_->", 4) == 0; }
static void gen_collect(CStmt **ss, int n, VarVec *out) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_LET && s->var->type && s->var->type->kind != TY_ERROR && s->var->type != t_void) vec_push(*out, s->var);
        if (s->kind == CS_EXPR && s->e->kind == CE_BLOCK && !s->e->a) gen_collect(s->e->stmts, s->e->nstmts, out);
        gen_collect(s->body, s->nbody, out);
        gen_collect(s->els, s->nels, out);
        gen_collect(s->step, s->nstep, out);
    }
}

static void st_list(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) st(ss[i]);
}

static void st_block(CStmt **ss, int n) {
    line("{");
    push_escope(0, 0);
    st_list(ss, n);
    pop_escope(true);
    line("}");
}

// In `target op= value`: the node that reads the target, and whether anything else in the
// expression could change what the target lives in.
static CExpr **find_place_read(CExpr **pe, bool *others_have_effects) {
    CExpr *e = *pe;
    if (!e) return NULL;
    if (e->place_read) return pe;
    CExpr **found = NULL;
    CExpr **kids[3] = { &e->a, &e->b, &e->c };
    for (int i = 0; i < 3; i++) {
        if (!*kids[i]) continue;
        CExpr **f = find_place_read(kids[i], others_have_effects);
        if (f) found = f; else if (has_effects(*kids[i])) *others_have_effects = true;
    }
    for (int i = 0; i < e->nargs; i++) {
        CExpr **f = find_place_read(&e->args[i], others_have_effects);
        if (f) found = f; else if (has_effects(e->args[i])) *others_have_effects = true;
    }
    if (e->kind == CE_BLOCK || e->kind == CE_CALL || e->kind == CE_CALL_VIRT || e->kind == CE_CALL_CLOSURE || e->kind == CE_CALL_IFACE) *others_have_effects = true;
    return found;
}

// `s = s + p1 + ... + pn` on text (str_append_parts): the pieces are worked out, then added
// one by one to the storage of s, which cs_str_append changes in place when s is its only
// user. A piece read straight from a variable is held (counted) while that happens, because
// it may be the very string that is growing; a single piece need not be, cs_str_append
// allows for that.
static bool st_append(CStmt *s, CExpr **parts, int n) {
    CExpr *target = s->target;
    if (target->kind != CE_VAR)
        for (int i = 0; i < n; i++) if (can_leave(parts[i])) return false;
    Seq q = {0}, p = {0};
    const char *dst = NULL;
    char *slot = NULL, *codes[8];
    if (target->kind == CE_VAR) dst = cv(target->var);
    else {
        char *l = lv(target, &q);
        slot = tmpn();
        sb_printf(&q.pre, "cs_str **%s = &%s; ", slot, l);
        dst = xfmt("(*%s)", slot);
    }
    push_escope(0, 0);
    for (int i = 0; i < n; i++) {
        CExpr *e = parts[i];
        if (is_lit(e)) { codes[i] = lit_x(e); continue; }
        if (n == 1 && is_path(e)) { codes[i] = peek(e); continue; }
        char *t = tmpn();
        char *x = ex(e);
        sb_printf(&p.pre, "cs_str *%s = %s; ", t, x);
        sb_printf(&p.post, "%s ", release_s(t_string, t));
        scope_add(t, t_string);
        codes[i] = t;
    }
    pop_escope(false);
    SB b = {0};
    for (int i = 0; i < n; i++) sb_printf(&b, "%s = cs_str_append(%s, %s); ", dst, dst, codes[i]);
    line("{ %s%s%s%s%s}", sb_str(&q.pre), sb_str(&p.pre), sb_str(&b), sb_str(&p.post), sb_str(&q.post));
    return true;
}

static void st_assign(CStmt *s) {
    CExpr *target = s->target;
    Type *t = target->type;
    if (t->kind == TY_ERROR) return;
    if (t == t_string) {
        CExpr *parts[8];
        int n = str_append_parts(s, parts, 8);
        if (n && st_append(s, parts, n)) return;
    }
    if (s->compound && target->kind != CE_VAR) {
        // find the target once, then read and write through that
        bool effects = false;
        CExpr **rd = find_place_read(&s->e, &effects);
        if (rd && !effects) {
            Seq q = {0};
            char *l = lv(target, &q);
            char *slot = tmpn();
            CVar fake = {0};
            fake.cname = xfmt("(*%s)", slot);
            fake.type = t;
            CExpr fakev = { .kind = CE_VAR, .type = t, .var = &fake, .loc = target->loc };
            CExpr *saved = *rd;
            *rd = &fakev;
            char *n = tmpn();
            char *rel = release_s(t, xfmt("(*%s)", slot));
            char *x = ex(s->e);
            const char *ct = ctype(t);          // twice the same type: worked out once
            line("{ %s %s *%s = &%s; %s %s = %s; %s *%s = %s; %s }", sb_str(&q.pre), ct, slot, l, ct, n, x,
                 rel, slot, n, sb_str(&q.post));
            *rd = saved;
            return;
        }
    }
    if (target->kind == CE_MAP_GET) {
        Type *mt = target->a->type;
        Seq q = {0};
        char *v = tmpn();
        char *x = ex(s->e);
        line("{ %s %s = %s;", ctype(t), v, x);
        push_escope(0, 0);
        scope_add(v, t);                // the value is released if the place or the key leaves early
        char *m = lv(target->a, &q);
        scope_add_seq(&q, 0);
        line("%s", sb_str(&q.pre));
        char *kt = tmpn(), *ex_ = tmpn(), *slot = tmpn();
        const char *tds = map_tds(mt);
        const char *cvt = ctype(mt->val);
        char *kx = ex(target->b);
        pop_escope(false);
        line("%s %s = %s; bool %s; %s *%s = cs_map_put(&%s, &%s, %s, &%s);", ctype(mt->elem), kt, kx, ex_, cvt, slot, m, kt, tds, ex_);
        char *rel_v = release_s(mt->val, xfmt("(*%s)", slot));
        char *rel_k = release_s(mt->elem, kt);
        line("if (%s) { %s %s } *%s = %s; %s }", ex_, rel_k, rel_v, slot, v, sb_str(&q.post));
        return;
    }
    if (const_array(s->e)) {
        Seq q = {0};
        char *l = lv(target, &q);
        char *p = tmpn();
        line("{ %s %s *%s = &%s;", sb_str(&q.pre), ctype(t), p, l);
        fill_into(xfmt("(*%s)", p), s->e);
        line("%s }", sb_str(&q.post));
        return;
    }
    char *val = ex(s->e);
    if (target->kind == CE_VAR) {
        const char *v = cv(target->var);
        if (!managed(t)) { line("%s = %s;", v, val); return; }
        char *n = tmpn();
        char *rel = release_s(t, v);
        line("{ %s %s = %s; %s %s = %s; }", ctype(t), n, val, rel, v, n);
        if (target->var->unique && t->kind == TY_LIST && !uq_is_fresh(s->e)) line("cs_list_unique(&%s, %s);", v, td(t->elem));
        return;
    }
    Seq q = {0};
    char *n = tmpn();
    line("{ %s %s = %s;", ctype(t), n, val);
    push_escope(0, 0);
    scope_add(n, t);                    // the value is released if the place's index leaves early
    char *l = lv(target, &q);
    pop_escope(false);
    line("%s", sb_str(&q.pre));
    line("%s %s = %s; %s }", release_s(t, l), l, n, sb_str(&q.post));
}

static bool sig_compatible(Func *a, Func *b) {
    if (a->nparams != b->nparams || a->ret != b->ret || a->is_method != b->is_method) return false;
    for (int i = 0; i < a->nparams; i++) if (a->params[i]->type != b->params[i]->type) return false;
    return true;
}

static void st(CStmt *s) {
    switch (s->kind) {
    case CS_LET: {
        CVar *v = s->var;
        Type *t = v->type;
        if (!t || t->kind == TY_ERROR || t == t_void) return;
        if (in_frame(v)) {
            // a generator's variable lives in its saved state, not on the stack
            if (s->e) line("%s = %s;", v->cname, ex(s->e));
            else line("memset(&%s, 0, sizeof %s);", v->cname, v->cname);
        }
        else if (s->e && const_array(s->e) && !all_zero(s->e)) {
            line("%s %s;", ctype(t), v->cname);
            fill_into(v->cname, s->e);
        }
        else if (s->e) {
            char *x = ex(s->e);
            line("%s %s = %s;", ctype(t), v->cname, x);
        }
        else line("%s %s = %s;", ctype(t), v->cname, zero(t));
        scope_add(v->cname, t);
        if (v->unique && t->kind == TY_LIST && s->e && !uq_is_fresh(s->e)) line("cs_list_unique(&%s, %s);", v->cname, td(t->elem));
        return;
    }
    case CS_ASSIGN:
        st_assign(s);
        return;
    case CS_EXPR: {
        CExpr *e = s->e;
        if (e->kind == CE_BLOCK && !e->a) { st_block(e->stmts, e->nstmts); return; }
        char *c = ex(e);
        if (e->type == t_void) line("%s;", c);
        else if (managed(e->type)) {
            char *n = tmpn();
            char *rel = release_s(e->type, n);
            line("{ %s %s = %s; %s }", ctype(e->type), n, c, rel);
        }
        else line("(void)%s;", c);
        return;
    }
    case CS_IF:
        line("if (%s) {", ex(s->e));
        push_escope(0, 0);
        st_list(s->body, s->nbody);
        pop_escope(true);
        if (s->nels) {
            line("} else {");
            push_escope(0, 0);
            st_list(s->els, s->nels);
            pop_escope(true);
        }
        line("}");
        return;
    case CS_LOOP: {
        int id = ++loop_counter;
        line("for (;;) {");
        if (s->e) line("if (!%s) break;", ex(s->e));
        line("{");
        push_escope(1, id);
        st_list(s->body, s->nbody);
        pop_escope(true);
        line("}");
        line("cs_cont_%d: ;", id);
        if (s->nstep) st_block(s->step, s->nstep);
        line("}");
        return;
    }
    case CS_BREAK:
        line("{");
        release_to_loop();
        line("break; }");
        return;
    case CS_CONTINUE: {
        line("{");
        int id = release_to_loop();
        line("goto cs_cont_%d; }", id);
        return;
    }
    case CS_YIELD: {
        // hand back the value, remember where to continue, and come back in at the label
        int k = ++gen_nyields;
        char *n = tmpn();
        const char *cy = ctype(fn->yield_type);         // twice the same type: worked out once, before the value
        char *x = ex(s->e);
        line("{ %s %s = %s; *(%s *)out_ = %s; g_->hdr.state = %d; return true; cs_y%d: ; }", cy, n, x, cy, n, k, k);
        sb_printf(&gen_drop, "    case %d:", k);
        for (EScope *sc = scope; sc; sc = sc->parent)
            for (int i = sc->vars.len - 1; i >= 0; i--) sb_printf(&gen_drop, " %s", evar_release(&sc->vars.data[i]));
        sb_puts(&gen_drop, " break;\n");
        return;
    }
    case CS_RETURN:
        if (fn->is_generator) {
            line("{");
            release_to_function();
            line("g_->hdr.state = -1; return false; }");
            return;
        }
        line("{");
        if (s->e && !fn->is_ctor && fn->ret != t_void) {
            char *n = tmpn();
            char *x = ex(s->e);
            line("%s %s = %s;", ctype(fn->ret), n, x);
            release_to_function();
            line("return %s; }", n);
        } else {
            if (s->e) line("%s;", ex(s->e));
            release_to_function();
            line("return; }");
        }
        return;
    case CS_TAILCALL: {
        CExpr *c = s->e;
        Func *g = c->fn;
        int off = g->is_method ? 1 : 0;
        line("{");
        char **a = xalloc(sizeof(char *) * (size_t)(c->nargs + 1));
        for (int i = off; i < c->nargs; i++) {
            if (c->refs && c->refs[i]) { a[i] = (char *)c->args[i]->var->cname; continue; }
            a[i] = tmpn();
            char *x = ex(c->args[i]);
            line("%s %s = %s;", ctype(c->args[i]->type), a[i], x);
        }
        if (g == fn) {
            release_locals_only();
            for (int i = off; i < c->nargs; i++) {
                CVar *p = fn->params[i - off];
                if (p->is_ref) continue;
                line("%s %s = %s;", release_s(p->type, p->cname), p->cname, a[i]);
            }
            if (req_noted(c)) line("cs_from_ = %d;", locid(c->loc) + 1);
            line("goto cs_top; }");
        } else {
            SB args = {0};
            char *recv = NULL;
            if (off) {
                if (g->owner->kind == TY_STRUCT) recv = "v_this";
                else {
                    recv = tmpn();
                    char *x = ex(c->args[0]);
                    line("%s %s = %s;", ctype(c->args[0]->type), recv, x);
                }
                sb_puts(&args, recv);
            }
            for (int i = off; i < c->nargs; i++) sb_printf(&args, "%s%s", args.len ? ", " : "", a[i]);
            release_to_function();
            bool can = sig_compatible(fn, g) && !(c->kind == CE_CALL_VIRT && g->has_overrides);
            if (req_noted(c)) line("CS_REQ_FROM(%d);", locid(c->loc));
            line("%sreturn %s(%s); }", can ? "CS_TAIL " : "", g->cname, sb_str(&args));
        }
        return;
    }
    case CS_BLOCK:
        st_block(s->body, s->nbody);
        return;
    case CS_CHECK: {
        if (s->proved && !opt_checked) return;
        int loc = locid(s->loc);
        // what foreign code gives back is tested in its wrapper; the stop names the call, as the wrapper's other stops do
        const char *L = fn && fn->decl && fn->decl->foreign && s->stop == STOP_TYPE ? "loc_" : xfmt("%d", loc);
        // a `requires` names the call that failed it, when the call noted its place (cs_stop_requires)
        const char *stop = xfmt("cs_stop_check(%s, %d)", L, s->stop);
        if (s->stop == STOP_REQUIRES && fn && fn->decl && fn->decl->foreign) stop = xfmt("cs_stop_requires(%d, loc_ + 1)", loc);
        else if (s->stop == STOP_REQUIRES && fn && req_tested(fn)) stop = xfmt("cs_stop_requires(%d, cs_from_)", loc);
        char *c = ex(s->e);
        StopValue vals[STOP_VALUES_MAX];
        int nv = stop_values(s->e, vals);
        if (nv) {
            // the values in the condition, for the note of the stop: read only once it has failed
            line("if (__builtin_expect(!%s, 0)) {", c);
            for (int i = 0; i < nv; i++) {
                Type *vt = vals[i].e->type;
                char *x = ex(vals[i].e);
                char *n = tmpn();
                line("%s %s = %s; cs_note_val(\"%s\", %s, &%s);", ctype(vt), n, x, c_escape(vals[i].label, (int)strlen(vals[i].label)), td(vt), n);
            }
            if (s->msg) {
                char *m = tmpn();
                char *mx = ex(s->msg);
                line("cs_str *%s = %s; cs_stopf(%s, \"%%.*s\", (int)%s->len, (const char *)%s->d);", m, mx, L, m, m);
            } else line("%s;", stop);
            line("}");
        } else if (s->msg) {
            char *m = tmpn();
            line("if (__builtin_expect(!%s, 0)) { cs_str *%s = %s; cs_stopf(%s, \"%%.*s\", (int)%s->len, (const char *)%s->d); }", c, m, ex(s->msg), L, m, m);
        } else line("if (__builtin_expect(!%s, 0)) %s;", c, stop);
        return;
    }
    case CS_UNREACHABLE:
        line("cs_unreachable(%d);", locid(s->loc));
        return;
    case CS_LOCK: {
        char *m = tmpn();
        Type *vt = s->var->type;
        int lid = locid(s->loc);
        char *x = ex(s->e);
        line("{ cs_mutex *%s = %s; cs_mutex_lock(%s, %d);", m, x, m, lid);
        const char *cvt = ctype(vt);            // twice the same type: worked out once
        line("%s *%s = (%s *)%s->val;", cvt, s->var->cname, cvt, m);
        push_escope(0, 0);
        scope_add_action(xfmt("cs_mutex_unlock(%s); cs_mutex_release(%s);", m, m));
        st_list(s->body, s->nbody);
        pop_escope(true);
        line("}");
        return;
    }
    }
}

// ---------------------------------------------------------------- locals that are never shared

// A local list, map or set that always holds freshly made storage, and is only ever
// looked at in place, cannot be sharing that storage with anything. Changing it then
// needs no "is this shared?" test, which matters in inner loops.
static VarVec uq_cands, uq_bad, uq_written;
typedef struct { CVar *outer, *inner; } UqDep;
static VEC(UqDep) uq_deps;

static bool uq_type(Type *t) { return t && (t->kind == TY_LIST || t->kind == TY_MAP || t->kind == TY_SET); }
static void uq_disqualify(CVar *v) { if (v && uq_type(v->type)) vec_push(uq_bad, v); }
static void uq_stmts(CStmt **ss, int n);

// Does e always produce storage nothing else holds? `dep` receives a variable it depends on.
static bool uq_fresh(CExpr *e, CVar **dep) {
    *dep = NULL;
    switch (e->kind) {
    case CE_LIST: case CE_MAP: case CE_SET: return true;
    case CE_SLICE: return e->type->kind == TY_LIST;
    case CE_INTR: return e->op == I_LIST_REPEAT || e->op == I_LIST_CONCAT || e->op == I_STR_BYTES;
    case CE_BLOCK:
        if (e->a && e->a->kind == CE_VAR) {
            for (int i = 0; i < e->nstmts; i++)
                if (e->stmts[i]->kind == CS_LET && e->stmts[i]->var == e->a->var) { *dep = e->a->var; return true; }
        }
        return false;
    default: return false;
    }
}

static void uq_expr(CExpr *e, bool borrowed) {
    if (!e) return;
    switch (e->kind) {
    case CE_VAR:
        if (!borrowed) uq_disqualify(e->var);
        return;
    case CE_INDEX: case CE_SLICE: case CE_MAP_GET:
        uq_expr(e->a, true);
        uq_expr(e->b, e->kind == CE_MAP_GET);
        uq_expr(e->c, false);
        return;
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET: case CE_ENUM_GET: case CE_UPCAST: case CE_DOWNCAST:
    case CE_OPT_HAS: case CE_ENUM_TAG: case CE_IS:
        uq_expr(e->a, true);
        return;
    case CE_CMP:
        uq_expr(e->a, true);
        uq_expr(e->b, true);
        return;
    case CE_STRBUILD:
        for (int i = 0; i < e->nargs; i++) uq_expr(e->args[i], true);
        return;
    case CE_INTR:
        switch ((Intr)e->op) {
        case I_LEN: case I_LIST_POP: case I_LIST_CLEAR: case I_LIST_CONCAT: case I_LIST_REPEAT: case I_LIST_CONTAINS:
        case I_STR_CONCAT: case I_STR_CONTAINS: case I_STR_DECODE: case I_STR_CHARLEN: case I_STR_FROM_BYTES: case I_STR_BYTES:
        case I_MAP_HAS: case I_MAP_GETOPT: case I_MAP_REMOVE: case I_MAP_CLEAR: case I_MAP_CAP: case I_MAP_LIVE:
        case I_MAP_KEY_AT: case I_MAP_VAL_AT: case I_RANGE_HAS: case I_PRINT: case I_WRITE: case I_EPRINT: case I_LIST_REMOVE_AT:
            for (int i = 0; i < e->nargs; i++) uq_expr(e->args[i], true);
            return;
        case I_LIST_PUSH: case I_LIST_INSERT: case I_MAP_SET: case I_SET_ADD: case I_LIST_EXTEND: case I_LIST_UNIQUE:
            uq_expr(e->args[0], true);
            for (int i = 1; i < e->nargs; i++) uq_expr(e->args[i], false);
            return;
        default:
            for (int i = 0; i < e->nargs; i++) uq_expr(e->args[i], false);
            return;
        }
    case CE_BLOCK:
        uq_stmts(e->stmts, e->nstmts);
        if (e->a && e->a->kind == CE_VAR) {
            // handing back a variable the block itself declared is its last use
            for (int i = 0; i < e->nstmts; i++) if (e->stmts[i]->kind == CS_LET && e->stmts[i]->var == e->a->var) return;
        }
        uq_expr(e->a, false);
        return;
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_IFACE:
        for (int i = 0; i < e->nargs; i++) {
            if (e->refs && e->refs[i]) {
                // passed by ref: it is made private again after the call
                if (e->args[i]->kind == CE_VAR) continue;
                uq_place(e->args[i]);
                continue;
            }
            uq_expr(e->args[i], false);
        }
        return;
    default:
        uq_expr(e->a, false);
        uq_expr(e->b, false);
        uq_expr(e->c, false);
        for (int i = 0; i < e->nargs; i++) uq_expr(e->args[i], false);
        return;
    }
}

static void uq_place(CExpr *p) {
    switch (p->kind) {
    case CE_VAR: return;
    case CE_INDEX: case CE_MAP_GET:
        if (p->kind == CE_INDEX && p->a->kind == CE_VAR) vec_push(uq_written, p->a->var);
        uq_place(p->a);
        uq_expr(p->b, false);
        return;
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET:
        if (p->a->type->kind == TY_CLASS) uq_expr(p->a, true); else uq_place(p->a);
        return;
    default: uq_expr(p, false); return;
    }
}

static void uq_assigned(CVar *v, CExpr *e) {
    if (!uq_type(v->type)) return;
    CVar *dep;
    if ((v->is_param && !v->is_ref) || v->is_global) { uq_disqualify(v); return; }
    vec_push(uq_cands, v);
    // a value that might be shared is made private right after the assignment (see st_assign)
    if (uq_fresh(e, &dep) && dep) { UqDep d = { v, dep }; vec_push(uq_deps, d); }
}

bool uq_is_fresh(CExpr *e) {
    CVar *dep;
    return uq_fresh(e, &dep);
}

static void uq_stmts(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        switch (s->kind) {
        case CS_LET:
            if (!s->e) { uq_disqualify(s->var); break; }
            if (s->var->is_snapshot && s->e->kind == CE_VAR) break;      // a loop looking at the variable: no lasting share
            uq_expr(s->e, false);
            uq_assigned(s->var, s->e);
            break;
        case CS_ASSIGN:
            uq_expr(s->e, false);
            if (s->target->kind == CE_VAR) uq_assigned(s->target->var, s->e);
            else uq_place(s->target);
            break;
        case CS_RETURN:
            if (s->e && s->e->kind == CE_VAR) break;                     // the variable's last use
            uq_expr(s->e, false);
            break;
        default:
            uq_expr(s->e, false);
            uq_expr(s->msg, false);
            break;
        }
        uq_stmts(s->body, s->nbody);
        uq_stmts(s->els, s->nels);
        uq_stmts(s->step, s->nstep);
    }
}

void find_unique_locals(Func *f) {
    uq_cands.len = uq_bad.len = uq_deps.len = uq_written.len = 0;
    for (int i = 0; i < f->nparams; i++)
        if (f->params[i]->is_ref && f->params[i]->type->kind == TY_LIST) vec_push(uq_cands, f->params[i]);
    uq_stmts(f->body, f->nbody);
    // only worth keeping private if it is actually written in place
    for (int i = 0; i < uq_cands.len; i++) {
        CVar *v = uq_cands.data[i];
        v->unique = false;
        if (v->type->kind != TY_LIST) { v->unique = true; continue; }
        for (int k = 0; k < uq_written.len; k++) if (uq_written.data[k] == v) v->unique = true;
    }
    for (int i = 0; i < uq_bad.len; i++) uq_bad.data[i]->unique = false;
    for (bool changed = true; changed; ) {
        changed = false;
        for (int i = 0; i < uq_deps.len; i++)
            if (uq_deps.data[i].outer->unique && !uq_deps.data[i].inner->unique) { uq_deps.data[i].outer->unique = false; changed = true; }
    }
}

// ---------------------------------------------------------------- functions

static char *signature(Func *f) {
    SB b = {0};
    bool first = true;
    sb_printf(&b, "static %s %s(", f->is_ctor ? "void" : ctype(f->ret), f->cname);
    if (f->is_lambda) { sb_puts(&b, "cs_closure *self_"); first = false; }
    if (f->this_var) {
        Type *ot = f->owner;
        const char *tt = ot->kind == TY_STRUCT ? xfmt("T%d *", ot->id) : ctype(ot);
        sb_printf(&b, "%s%sv_this", tt, tt[strlen(tt) - 1] == '*' ? "" : " ");
        (void)ctype(ot);
        first = false;
    }
    for (int i = 0; i < f->nparams; i++) {
        CVar *p = f->params[i];
        sb_printf(&b, "%s%s %s%s", first ? "" : ", ", ctype(p->type), p->is_ref ? "*" : "", p->cname);
        first = false;
    }
    if (f->decl && f->decl->foreign) { sb_printf(&b, "%sint loc_", first ? "" : ", "); first = false; }
    if (first) sb_puts(&b, "void");
    sb_puts(&b, ")");
    return xstrndup(b.data, b.len);
}

static void emit_generator(Func *f) {
    SB body = {0}, frame = {0}, make = {0};
    o = &body;
    scope = NULL;
    find_unique_locals(f);
    push_escope(2, 0);
    char *sig = signature(f);
    int id = f->id;
    gen_nyields = 0;
    gen_drop.len = 0;
    sb_printf(&frame, "struct Gen_%d { cs_gen hdr;", id);
    sb_printf(&make, "%s {\n    struct Gen_%d *g_ = (struct Gen_%d *)cs_gen_new(sizeof(struct Gen_%d), gen_%d, gendrop_%d);\n", sig, id, id, id, id, id);
    line("struct Gen_%d *g_ = (struct Gen_%d *)gb_;", id, id);
    if (f->this_var) {
        Type *ot = f->owner;
        if (ot->kind == TY_STRUCT) {
            // works on its own copy of the struct
            sb_printf(&frame, " T%d v_this;", ot->id);
            sb_printf(&make, "    g_->v_this = %s;\n", retain_x(ot, "(*v_this)"));
            line("T%d *v_this = &g_->v_this; (void)v_this;", ot->id);
        } else {
            sb_printf(&frame, " %s v_this;", ctype(ot));
            sb_puts(&make, "    g_->v_this = v_this;\n");
            line("%s v_this = g_->v_this; (void)v_this;", ctype(ot));
        }
        scope_add("g_->v_this", ot);
    }
    for (int i = 0; i < f->nparams; i++) {
        CVar *p = f->params[i];
        sb_printf(&frame, " %s l%d;", ctype(p->type), p->id);
        sb_printf(&make, "    g_->l%d = %s;\n", p->id, p->cname);
        p->cname = xfmt("g_->l%d", p->id);
        scope_add(p->cname, p->type);
    }
    VarVec locals = {0};
    gen_collect(f->body, f->nbody, &locals);
    for (int i = 0; i < locals.len; i++) {
        CVar *v = locals.data[i];
        sb_printf(&frame, " %s l%d;", ctype(v->type), v->id);
        v->cname = xfmt("g_->l%d", v->id);
    }
    sb_puts(&frame, " };\n");
    sb_puts(&make, "    return &g_->hdr;\n}\n\n");
    // not started yet: only the arguments are alive
    sb_puts(&gen_drop, "    case 0:");
    for (int i = scope->vars.len - 1; i >= 0; i--) sb_printf(&gen_drop, " %s", release_s(scope->vars.data[i].type, scope->vars.data[i].cname));
    sb_puts(&gen_drop, " break;\n");
    SB entry = {0};
    o = &entry;
    st_list(f->body, f->nbody);
    release_scope(scope);
    line("g_->hdr.state = -1; return false;");
    o = &body;
    line("int st_ = g_->hdr.state; g_->hdr.state = -2;");
    line("switch (st_) {");
    line("case 0: break;");
    for (int k = 1; k <= gen_nyields; k++) line("case %d: goto cs_y%d;", k, k);
    line("default: g_->hdr.state = st_; return false;");
    line("}");
    sb_puts(&body, sb_str(&entry));
    scope = NULL;
    sb_printf(&s_fprotos, "%s;\nstatic bool gen_%d(cs_gen *gb_, void *out_);\nstatic void gendrop_%d(cs_gen *gb_);\n", sig, id, id);
    sb_puts(&s_statics, sb_str(&frame));
    sb_printf(&s_funcs, "static bool gen_%d(cs_gen *gb_, void *out_) {\n%s}\n\n", id, sb_str(&body));
    sb_printf(&s_funcs, "static void gendrop_%d(cs_gen *gb_) {\n    struct Gen_%d *g_ = (struct Gen_%d *)gb_; (void)g_;\n    switch (g_->hdr.state) {\n%s    default: break;\n    }\n}\n\n", id, id, id, sb_str(&gen_drop));
    sb_puts(&s_funcs, sb_str(&make));
}

static void emit_func(Func *f) {
    fn = f;
    if (f->is_generator) { emit_generator(f); return; }
    SB body = {0};
    o = &body;
    scope = NULL;
    find_unique_locals(f);
    push_escope(2, 0);
    if (f->is_lambda) {
        for (int i = 0; i < f->ncaptures; i++) f->captures[i]->cname = xfmt("env_->c%d", f->captures[i]->id);
        if (f->ncaptures) line("struct Clo_%d *env_ = (struct Clo_%d *)self_;", f->id, f->id);
    }
    if (f->this_var && (f->owner->kind == TY_CLASS || f->owner->kind == TY_ENUM) && !f->is_ctor) scope_add("v_this", f->owner);
    for (int i = 0; i < f->nparams; i++)
        if (!f->params[i]->is_ref) scope_add(f->params[i]->cname, f->params[i]->type);
    for (int i = 0; i < f->nparams; i++) {
        CVar *pv = f->params[i];
        if (pv->is_ref && pv->unique && pv->type->kind == TY_LIST) line("cs_list_unique(%s, %s);", pv->cname, td(pv->type->elem));
    }
    if (req_tested(f)) line("int32_t cs_from_ = CS_REQ_TAKE(); (void)cs_from_;");    // the call that may fail the `requires`
    if (f->has_self_tail) line("cs_top: ;");
    st_list(f->body, f->nbody);
    if (f->is_ctor || f->ret == t_void) release_scope(scope);
    else line("cs_unreachable(-1);");
    scope = NULL;
    sb_printf(&s_fprotos, "%s;\n", signature(f));
    sb_printf(&s_funcs, "%s {\n%s}\n\n", signature(f), sb_str(&body));
    if (f->is_lambda) {
        if (f->ncaptures == 0) {
            sb_printf(&s_statics, "static cs_closure clo_%d = { -1, (void *)%s, NULL, 0 };\n", f->id, f->cname);
        } else {
            SB st_ = {0};
            sb_printf(&st_, "struct Clo_%d { cs_closure hdr;", f->id);
            for (int i = 0; i < f->ncaptures; i++) sb_printf(&st_, " %s %sc%d;", ctype(f->captures[i]->type), f->captures[i]->is_ref ? "*" : "", f->captures[i]->id);
            sb_printf(&st_, " };\nstatic void dropclo_%d(cs_closure *c_) { struct Clo_%d *c = (struct Clo_%d *)c_; (void)c;", f->id, f->id, f->id);
            for (int i = 0; i < f->ncaptures; i++)
                if (!f->captures[i]->is_ref) sb_printf(&st_, " %s", release_s(f->captures[i]->type, xfmt("c->c%d", f->captures[i]->id)));
            sb_puts(&st_, " }\n");
            sb_puts(&s_statics, sb_str(&st_));
        }
    }
}

char *emit_c_program(void) {
    for (int i = 0; i < all_funcs.len; i++) {
        Func *f = all_funcs.data[i];
        if (f->state != 2) continue;
        if (f->decl && f->decl->is_test && !opt_tests) continue;      // tests are checked, but not part of the program
        emit_func(f);
    }
    emit_func(init_func);

    // main
    SB mainb = {0};
    // (the program runs in a function of its own, never made part of `main`: a big array among
    // its variables must be met after the run time is ready to report running out of stack)
    sb_puts(&mainb, "static __attribute__((noinline)) int cs_run(void) {\n");
    if (program_uses_python) sb_puts(&mainb, "    cs_py_start();\n");
    sb_puts(&mainb, "    cs_init_globals();\n");
    if (main_func) {
        const char *arg = main_func->nparams ? xfmt("cs_args(%s)", td(t_string)) : "";
        const char *fin = program_uses_python ? "    cs_py_finish();\n" : "";
        if (program_uses_spawn) fin = xfmt("    cs_wait_tasks();\n%s", fin);        // `main` has returned: the tasks it spawned finish first
        if (opt_leak_check) fin = xfmt("    cs_release_globals();\n    cs_leak_report(cs_leak_tab, (int)(sizeof cs_leak_tab / sizeof cs_leak_tab[0]) - 1);\n%s", fin);
        if (main_func->ret == t_void) sb_printf(&mainb, "    %s(%s);\n    fflush(stdout);\n%s    return 0;\n", main_func->cname, arg, fin);
        else sb_printf(&mainb, "    int64_t r = %s(%s);\n    fflush(stdout);\n%s    return (int)r;\n", main_func->cname, arg, fin);
    }
    else sb_puts(&mainb, "    return 0;\n");
    sb_puts(&mainb, "}\nint main(int argc, char **argv) {\n    cs_rt_init(argc, argv);\n    cs_locp = cs_locs_data;\n    return cs_run();\n}\n");

    SB globals = {0};
    for (int i = 0; i < all_globals.len; i++) {
        CVar *g = all_globals.data[i];
        if (g->type->kind == TY_ERROR) continue;
        sb_printf(&globals, "static %s %s;\n", ctype(g->type), g->cname);
    }

    // helper functions for every type that came up; generating them can bring in more types
    for (int i = 0; i < needed.len; i++) gen_helpers(needed.data[i]);

    SB out = {0};
    sb_puts(&out, "// Generated by the CSafe compiler. Do not edit.\n");
    if (program_uses_threads) sb_puts(&out, "#define CS_PARALLEL 1\n");
    if (program_uses_python) sb_puts(&out, "#define CS_PYTHON 1\n");
    if (program_uses_weak) sb_puts(&out, "#define CS_WEAK 1\n");
    if (opt_leak_check) sb_puts(&out, "#define CS_LEAK_CHECK 1\n");
    if (opt_trace) sb_puts(&out, "#define CS_TRACE 1\n");
    if (foreign_imports.len) sb_puts(&out, "#define CS_FOREIGN 1\n");
    sb_puts(&out, "#include \"csafe_rt.h\"\n");
    SB cpp = {0};
    for (int i = 0; i < foreign_imports.len; i++) {
        ImportDecl *im = foreign_imports.data[i];
        if (im->foreign == FOREIGN_PYTHON) continue;
        for (int k = 0; k < im->nheaders; k++) {
            const char *h = im->headers[k];
            const char *line = h[0] == '<' ? xfmt("#include %s\n", h) : xfmt("#include \"%s\"\n", h);
            sb_puts(im->foreign == FOREIGN_C ? &out : &cpp, line);
        }
    }
    sb_puts(&out, "\n");
    if (s_cpp.len) {
        SB w = {0};
        sb_puts(&w, "// Generated by the CSafe compiler: the way into the C++ code this program imports. Do not edit.\n"
                    "#include <cstdint>\n#include <cstdlib>\n#include <cstring>\n#include <exception>\n#include <string>\n#include <vector>\n");
        sb_puts(&w, sb_str(&cpp));
        sb_puts(&w, "extern \"C\" void cs_foreign_fail(const char *what, int loc);\n"
                    "#define CSW_TRY try {\n"
                    "#define CSW_CATCH } catch (const std::exception &e_) { cs_foreign_fail(e_.what(), loc_); } catch (...) { cs_foreign_fail(\"an exception that is not a std::exception\", loc_); }\n");
        sb_puts(&w, sb_str(&s_cpp));
        foreign_cpp_source = sb_str(&w);
    }
    sb_puts(&out, sb_str(&s_fwd));
    sb_puts(&out, sb_str(&s_defs));
    sb_puts(&out, "\n");
    sb_puts(&out, sb_str(&s_lits));
    sb_puts(&out, sb_str(&s_protos));
    sb_puts(&out, sb_str(&s_fprotos));
    sb_puts(&out, sb_str(&globals));
    sb_puts(&out, sb_str(&s_statics));
    sb_puts(&out, "\n");
    sb_puts(&out, sb_str(&s_helpers));
    sb_puts(&out, "\n");
    sb_puts(&out, sb_str(&s_funcs));
    if (opt_leak_check) {
        // at the end of the program: let go of the globals, then say what is still alive
        sb_puts(&out, "static void cs_release_globals(void) {\n");
        for (int i = all_globals.len - 1; i >= 0; i--) {
            CVar *g = all_globals.data[i];
            if (g->type->kind != TY_ERROR && managed(g->type)) sb_printf(&out, "    %s\n", release_s(g->type, g->cname));
        }
        sb_printf(&out, "}\nstatic const cs_leak_ent cs_leak_tab[] = {\n%s    { NULL, NULL }\n};\n\n", sb_str(&s_leaks));
    }
    sb_puts(&out, "static const cs_loc cs_locs_data[] = {\n");
    for (int i = 0; i < locs.len; i++) {
        // the line of source and the marker under it are written out here: the program has them to show when it stops
        const char *text = "", *mark = "", *in = loc_fns.data[i];
        source_excerpt(locs.data[i], &text, &mark);
        sb_printf(&out, "    { \"%s\", %d, %d, \"%s\", \"%s\", \"%s\" },\n", c_escape(src_path(locs.data[i].file), (int)strlen(src_path(locs.data[i].file))),
                  locs.data[i].line, locs.data[i].col, c_escape(text, (int)strlen(text)), c_escape(mark, (int)strlen(mark)), c_escape(in, (int)strlen(in)));
    }
    sb_puts(&out, "    { \"\", 0, 0, \"\", \"\", \"\" }\n};\n\n");
    sb_puts(&out, sb_str(&mainb));
    return sb_str(&out);
}
