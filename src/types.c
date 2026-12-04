// Type construction. Every distinct type exists exactly once, so types are
// compared with ==.
#include "core.h"

Type *t_error, *t_void, *t_bool, *t_int, *t_float, *t_char, *t_string, *t_byte, *t_none,
     *t_empty_list, *t_empty_braces, *t_range, *t_i8, *t_i16, *t_i32, *t_u16, *t_u32, *t_u64, *t_f32;
TypeVec all_types;

#define TBUCKETS 4096
static Type *buckets[TBUCKETS];

static Type *mk(TyKind k) {
    Type *t = xalloc(sizeof *t);
    t->kind = k;
    t->id = all_types.len;
    vec_push(all_types, t);
    return t;
}

static Type *intern_type(TyKind kind, Type *elem, Type *val, Type **args, int nargs, Type *ret,
                         TypeDecl *decl, const char *name) {
    uintptr_t h = (uintptr_t)kind * 31 + (uintptr_t)elem * 17 + (uintptr_t)val * 13 + (uintptr_t)ret * 7 +
                  (uintptr_t)decl * 5 + (uintptr_t)name * 3;
    for (int i = 0; i < nargs; i++) h = h * 1000003u + (uintptr_t)args[i];
    Type **b = &buckets[(h >> 4) % TBUCKETS];
    for (Type *t = *b; t; t = t->next) {
        if (t->kind != kind || t->elem != elem || t->val != val || t->ret != ret || t->decl != decl ||
            t->name != name || t->nargs != nargs) continue;
        bool same = true;
        for (int i = 0; i < nargs; i++) if (t->args[i] != args[i]) { same = false; break; }
        if (same) return t;
    }
    Type *t = mk(kind);
    t->elem = elem;
    t->val = val;
    t->ret = ret;
    t->decl = decl;
    t->name = name;
    t->nargs = nargs;
    if (nargs) {
        t->args = xalloc(sizeof(Type *) * (size_t)nargs);
        memcpy(t->args, args, sizeof(Type *) * (size_t)nargs);
    }
    t->next = *b;
    *b = t;
    return t;
}

void types_init(void) {
    t_error = mk(TY_ERROR);
    t_void = mk(TY_VOID);
    t_bool = mk(TY_BOOL);
    t_int = mk(TY_INT);
    t_i8 = mk(TY_I8);
    t_i16 = mk(TY_I16);
    t_i32 = mk(TY_I32);
    t_byte = mk(TY_U8);
    t_u16 = mk(TY_U16);
    t_u32 = mk(TY_U32);
    t_u64 = mk(TY_U64);
    t_float = mk(TY_FLOAT);
    t_f32 = mk(TY_F32);
    t_char = mk(TY_CHAR);
    t_string = mk(TY_STRING);
    t_none = mk(TY_NONE);
    t_empty_list = mk(TY_EMPTY_LIST);
    t_empty_braces = mk(TY_EMPTY_BRACES);
    t_range = mk(TY_RANGE);
    t_py = mk(TY_PY);
}

// An array type is known by its element type and its length.
Type *type_array(Type *elem, int64_t n) {
    if (elem->kind == TY_ERROR) return elem;
    static Type *abuckets[1024];
    Type **b = &abuckets[(((uintptr_t)elem >> 4) * 31 + (uintptr_t)n) % 1024];
    for (Type *t = *b; t; t = t->next) if (t->elem == elem && t->alen == n) return t;
    Type *t = mk(TY_ARRAY);
    t->elem = elem;
    t->alen = n;
    t->next = *b;
    *b = t;
    return t;
}

// About how many bytes a value takes where it is stored: used to refuse arrays too big to lay out.
static int bytes_depth;      // (a struct that holds itself is reported elsewhere: no endless counting here)
static int64_t type_bytes_(Type *t);
int64_t type_bytes(Type *t) {
    if (bytes_depth > 40) return 8;
    bytes_depth++;
    int64_t r = type_bytes_(t);
    bytes_depth--;
    return r;
}
static int64_t type_bytes_(Type *t) {
    switch (t->kind) {
    case TY_BOOL: case TY_I8: case TY_U8: return 1;
    case TY_I16: case TY_U16: return 2;
    case TY_I32: case TY_U32: case TY_F32: case TY_CHAR: return 4;
    case TY_RANGE: case TY_INTERFACE: return 16;
    case TY_ARRAY: {
        int64_t e = type_bytes(t->elem), r;
        if (__builtin_mul_overflow(e, t->alen, &r)) return INT64_MAX;
        return r;
    }
    case TY_TUPLE: {
        int64_t r = 0;
        for (int i = 0; i < t->nargs; i++) if (__builtin_add_overflow(r, type_bytes(t->args[i]), &r)) return INT64_MAX;
        return r;
    }
    case TY_OPT: {
        int64_t r;
        if (__builtin_add_overflow(type_bytes(t->elem), 8, &r)) return INT64_MAX;
        return r;
    }
    case TY_STRUCT: {
        // (a struct whose fields are still being read is counted by its declaration)
        if (!t->info || t->info->state != 2) return 8 * (int64_t)(t->decl->nfields ? t->decl->nfields : 1);
        TypeInfo *ti = t->info;
        int64_t r = 0;
        for (int i = 0; i < ti->nfields; i++) if (__builtin_add_overflow(r, type_bytes(ti->fields[i].type), &r)) return INT64_MAX;
        return r ? r : 1;
    }
    default: return 8;
    }
}

Type *type_list(Type *elem) { return intern_type(TY_LIST, elem, NULL, NULL, 0, NULL, NULL, NULL); }
Type *type_set(Type *elem) { return intern_type(TY_SET, elem, NULL, NULL, 0, NULL, NULL, NULL); }
Type *type_map(Type *key, Type *val) { return intern_type(TY_MAP, key, val, NULL, 0, NULL, NULL, NULL); }
Type *type_opt(Type *elem) {
    if (elem->kind == TY_ERROR) return elem;
    return intern_type(TY_OPT, elem, NULL, NULL, 0, NULL, NULL, NULL);
}
Type *type_stream(Type *elem) { return intern_type(TY_STREAM, elem, NULL, NULL, 0, NULL, NULL, NULL); }
Type *type_weak(Type *cls) { return intern_type(TY_WEAK, cls, NULL, NULL, 0, NULL, NULL, NULL); }
Type *type_foreign(TypeDecl *d) { return intern_type(TY_FOREIGN, NULL, NULL, NULL, 0, NULL, d, NULL); }
Type *type_mutex(Type *elem) { return intern_type(TY_MUTEX, elem, NULL, NULL, 0, NULL, NULL, NULL); }
Type *type_atomic(Type *elem) { return intern_type(TY_ATOMIC, elem, NULL, NULL, 0, NULL, NULL, NULL); }
Type *type_task(Type *result) { return intern_type(TY_TASK, result, NULL, NULL, 0, NULL, NULL, NULL); }
Type *type_channel(Type *elem) { return intern_type(TY_CHANNEL, elem, NULL, NULL, 0, NULL, NULL, NULL); }
Type *type_tuple(Type **parts, int n) { return intern_type(TY_TUPLE, NULL, NULL, parts, n, NULL, NULL, NULL); }
Type *type_func(Type **params, int n, Type *ret) { return intern_type(TY_FUNC, NULL, NULL, params, n, ret, NULL, NULL); }
Type *type_nominal(TypeDecl *decl, Type **args, int n) {
    TyKind k = decl->kind == D_STRUCT ? TY_STRUCT : decl->kind == D_CLASS ? TY_CLASS :
               decl->kind == D_ENUM ? TY_ENUM : TY_INTERFACE;
    return intern_type(k, NULL, NULL, args, n, NULL, decl, NULL);
}
Type *type_param(const char *name, void *owner, int index) {
    (void)index;
    return intern_type(TY_PARAM, NULL, NULL, NULL, 0, NULL, (TypeDecl *)owner, name);
}

// ---------------------------------------------------------------- types with a condition

// `type Index = int where value >= 0` makes a type of its own, shaped exactly like `int`, so
// that code which asks what kind of type it has (a list, a whole number) needs no change.
// It is never one of the types made by intern_type, so `==` tells it apart from its base.
static TypeVec cond_types;
void (*type_cond_made)(Type *t);

Type *type_cond(TypeDecl *alias, Type *base, Type **cargs, int n) {
    if (base->kind == TY_ERROR) return base;
    for (int i = 0; i < cond_types.len; i++) {
        Type *t = cond_types.data[i];
        if (t->cdecl != alias || t->base != base || t->ncargs != n) continue;
        bool same = true;
        for (int k = 0; k < n; k++) if (t->cargs[k] != cargs[k]) same = false;
        if (same) return t;
    }
    Type *t = mk(base->kind);
    t->elem = base->elem;
    t->val = base->val;
    t->args = base->args;
    t->nargs = base->nargs;
    t->ret = base->ret;
    t->decl = base->decl;
    t->name = base->name;
    t->cdecl = alias;
    t->base = base;
    t->ncargs = n;
    if (n) {
        t->cargs = xalloc(sizeof(Type *) * (size_t)n);
        memcpy(t->cargs, cargs, sizeof(Type *) * (size_t)n);
    }
    vec_push(cond_types, t);
    if (type_cond_made) type_cond_made(t);
    return t;
}

Type *type_strip(Type *t) {
    while (t && t->cdecl) t = t->base;
    return t;
}

bool type_has_cond(Type *t) {
    if (!t) return false;
    if (t->cdecl) return true;
    switch (t->kind) {
    case TY_LIST: case TY_SET: case TY_OPT: case TY_STREAM: case TY_MUTEX: case TY_WEAK: case TY_ATOMIC: case TY_TASK: case TY_CHANNEL:
        return type_has_cond(t->elem);
    case TY_MAP: return type_has_cond(t->elem) || type_has_cond(t->val);
    case TY_TUPLE: case TY_FUNC:
        for (int i = 0; i < t->nargs; i++) if (type_has_cond(t->args[i])) return true;
        return t->kind == TY_FUNC && type_has_cond(t->ret);
    default: return false;         // a struct, class or enum is a type of its own, whatever its type arguments
    }
}

Type *type_erase(Type *t) {
    if (!t) return t;
    if (t->erased) return t->erased;
    Type *r = t;
    if (t->cdecl) r = type_erase(t->base);
    else if (type_has_cond(t)) {
        Type *args[64];
        int na = t->nargs < 64 ? t->nargs : 64;
        for (int i = 0; i < na; i++) args[i] = type_erase(t->args[i]);
        switch (t->kind) {
        case TY_LIST: r = type_list(type_erase(t->elem)); break;
        case TY_SET: r = type_set(type_erase(t->elem)); break;
        case TY_OPT: r = type_opt(type_erase(t->elem)); break;
        case TY_STREAM: r = type_stream(type_erase(t->elem)); break;
        case TY_MUTEX: r = type_mutex(type_erase(t->elem)); break;
        case TY_WEAK: r = type_weak(type_erase(t->elem)); break;
        case TY_ATOMIC: r = type_atomic(type_erase(t->elem)); break;
        case TY_TASK: r = type_task(type_erase(t->elem)); break;
        case TY_CHANNEL: r = type_channel(type_erase(t->elem)); break;
        case TY_MAP: r = type_map(type_erase(t->elem), type_erase(t->val)); break;
        case TY_TUPLE: r = type_tuple(args, na); break;
        case TY_FUNC: r = type_func(args, na, type_erase(t->ret)); break;
        default: break;
        }
    }
    t->erased = r;
    return r;
}

bool type_is_int(Type *t) { return t->kind >= TY_INT && t->kind <= TY_U64; }
bool type_is_float(Type *t) { return t->kind == TY_FLOAT || t->kind == TY_F32; }
bool type_is_number(Type *t) { return type_is_int(t) || type_is_float(t); }
bool type_is_signed(Type *t) { return t->kind == TY_INT || t->kind == TY_I8 || t->kind == TY_I16 || t->kind == TY_I32; }
int type_bits(Type *t) {
    switch (t->kind) {
    case TY_I8: case TY_U8: return 8;
    case TY_I16: case TY_U16: return 16;
    case TY_I32: case TY_U32: case TY_F32: case TY_CHAR: return 32;
    default: return 64;
    }
}

TypeDecl *result_decl;

bool type_is_or(Type *t) { return t && t->kind == TY_ENUM && result_decl && t->decl == result_decl; }

// A type as it is written where it is part of another: an `or` type in parentheses, as in
// `map[string, (int or string)]`; with `func`, a function type too, as in `(int => int)[]`.
static const char *type_str_in(Type *t, bool func) {
    const char *s = type_str(t);
    return ((func && t->kind == TY_FUNC) || type_is_or(t)) && !t->cdecl ? xfmt("(%s)", s) : s;
}
#define type_str_part(t) type_str_in(t, false)
const char *type_str_side(Type *t) { return type_str_in(t, true); }

const char *type_str(Type *t) {
    if (!t) return "?";
    if (t->text) return t->text;
    const char *s = "?";
    switch (t->kind) {
    case TY_ERROR: s = "?"; break;
    case TY_VOID: s = "void"; break;
    case TY_BOOL: s = "bool"; break;
    case TY_INT: s = "int"; break;
    case TY_I8: s = "i8"; break;
    case TY_I16: s = "i16"; break;
    case TY_I32: s = "i32"; break;
    case TY_U8: s = "byte"; break;
    case TY_U16: s = "u16"; break;
    case TY_U32: s = "u32"; break;
    case TY_U64: s = "u64"; break;
    case TY_FLOAT: s = "float"; break;
    case TY_F32: s = "f32"; break;
    case TY_CHAR: s = "char"; break;
    case TY_STRING: s = "string"; break;
    case TY_NONE: s = "none"; break;
    case TY_EMPTY_LIST: s = "[]"; break;
    case TY_EMPTY_BRACES: s = "{}"; break;
    case TY_RANGE: s = "range"; break;
    case TY_LIST: case TY_ARRAY: {
        // the suffixes are written in the order of the indexes: `float[4][3]` is 4 rows of 3
        SB b = {0};
        Type *base = t;
        while (base->kind == TY_LIST || base->kind == TY_ARRAY) base = base->elem;
        sb_puts(&b, type_str_in(base, true));
        for (Type *d = t; d->kind == TY_LIST || d->kind == TY_ARRAY; d = d->elem) {
            if (d->kind == TY_LIST) sb_puts(&b, "[]"); else sb_printf(&b, "[%lld]", (long long)d->alen);
        }
        s = xstrndup(b.data, b.len);
        break;
    }
    case TY_SET: s = xfmt("set[%s]", type_str_part(t->elem)); break;
    case TY_MAP: s = xfmt("map[%s, %s]", type_str_part(t->elem), type_str_part(t->val)); break;
    case TY_OPT: s = xfmt("%s?", type_str_in(t->elem, true)); break;
    case TY_STREAM: s = xfmt("stream[%s]", type_str_part(t->elem)); break;
    case TY_MUTEX: s = xfmt("Mutex[%s]", type_str_part(t->elem)); break;
    case TY_ATOMIC: s = xfmt("Atomic[%s]", type_str_part(t->elem)); break;
    case TY_TASK: s = xfmt("Task[%s]", type_str_part(t->elem)); break;
    case TY_CHANNEL: s = xfmt("Channel[%s]", type_str_part(t->elem)); break;
    case TY_TUPLE: {
        SB b = {0};
        sb_putc(&b, '(');
        for (int i = 0; i < t->nargs; i++) { if (i) sb_puts(&b, ", "); sb_puts(&b, type_str(t->args[i])); }
        sb_putc(&b, ')');
        s = xstrndup(b.data, b.len);
        break;
    }
    case TY_FUNC: {
        SB b = {0};
        if (t->nargs == 1 && t->args[0]->kind != TY_TUPLE && t->args[0]->kind != TY_FUNC && !type_is_or(t->args[0])) sb_puts(&b, type_str(t->args[0]));
        else {
            sb_putc(&b, '(');
            for (int i = 0; i < t->nargs; i++) { if (i) sb_puts(&b, ", "); sb_puts(&b, type_str(t->args[i])); }
            sb_putc(&b, ')');
        }
        sb_puts(&b, " => ");
        sb_puts(&b, type_str(t->ret));
        s = xstrndup(b.data, b.len);
        break;
    }
    case TY_STRUCT: case TY_CLASS: case TY_ENUM: case TY_INTERFACE: {
        if (type_is_or(t)) { s = xfmt("%s or %s", type_str_in(t->args[0], true), type_str_in(t->args[1], true)); break; }
        if (t->nargs == 0) { s = t->decl->name; break; }
        SB b = {0};
        sb_puts(&b, t->decl->name);
        sb_putc(&b, '[');
        for (int i = 0; i < t->nargs; i++) { if (i) sb_puts(&b, ", "); sb_puts(&b, type_str_part(t->args[i])); }
        sb_putc(&b, ']');
        s = xstrndup(b.data, b.len);
        break;
    }
    case TY_PARAM: s = t->name; break;
    case TY_FOREIGN: s = t->decl->name; break;
    case TY_PY: s = "Py"; break;
    case TY_WEAK: s = xfmt("weak %s?", type_str(t->elem)); break;
    }
    if (t->cdecl) {
        SB b = {0};
        sb_puts(&b, t->cdecl->name);
        for (int i = 0; i < t->ncargs; i++) { sb_puts(&b, i ? ", " : "["); sb_puts(&b, type_str_part(t->cargs[i])); }
        if (t->ncargs) sb_putc(&b, ']');
        s = xstrndup(b.data, b.len);
    }
    t->text = s;
    return s;
}

bool type_has_param(Type *t) {
    if (!t) return false;
    if (t->kind == TY_PARAM) return true;
    if (t->cdecl) {
        for (int i = 0; i < t->ncargs; i++) if (type_has_param(t->cargs[i])) return true;
        return type_has_param(t->base);
    }
    if (t->elem && type_has_param(t->elem)) return true;
    if (t->val && type_has_param(t->val)) return true;
    if (t->ret && type_has_param(t->ret)) return true;
    for (int i = 0; i < t->nargs; i++) if (type_has_param(t->args[i])) return true;
    return false;
}

Type *type_subst(Type *t, Type **from, Type **to, int n) {
    if (!t || n == 0) return t;
    if (t->kind == TY_PARAM) {
        for (int i = 0; i < n; i++) if (from[i] == t) return to[i] ? to[i] : t;
        return t;
    }
    if (!type_has_param(t)) return t;
    if (t->cdecl) {
        Type *cargs[64];
        int nc = t->ncargs < 64 ? t->ncargs : 64;
        for (int i = 0; i < nc; i++) cargs[i] = type_subst(t->cargs[i], from, to, n);
        return type_cond(t->cdecl, type_subst(t->base, from, to, n), cargs, nc);
    }
    Type *args[64];
    int na = t->nargs < 64 ? t->nargs : 64;
    for (int i = 0; i < na; i++) args[i] = type_subst(t->args[i], from, to, n);
    switch (t->kind) {
    case TY_LIST: return type_list(type_subst(t->elem, from, to, n));
    case TY_ARRAY: return type_array(type_subst(t->elem, from, to, n), t->alen);
    case TY_SET: return type_set(type_subst(t->elem, from, to, n));
    case TY_OPT: return type_opt(type_subst(t->elem, from, to, n));
    case TY_STREAM: return type_stream(type_subst(t->elem, from, to, n));
    case TY_MUTEX: return type_mutex(type_subst(t->elem, from, to, n));
    case TY_WEAK: return type_weak(type_subst(t->elem, from, to, n));
    case TY_ATOMIC: return type_atomic(type_subst(t->elem, from, to, n));
    case TY_TASK: return type_task(type_subst(t->elem, from, to, n));
    case TY_CHANNEL: return type_channel(type_subst(t->elem, from, to, n));
    case TY_MAP: {
        Type *v = type_subst(t->val, from, to, n);
        Type *k = type_subst(t->elem, from, to, n);
        return type_map(k, v);
    }
    case TY_TUPLE: return type_tuple(args, na);
    case TY_FUNC: return type_func(args, na, type_subst(t->ret, from, to, n));
    case TY_STRUCT: case TY_CLASS: case TY_ENUM: case TY_INTERFACE: return type_nominal(t->decl, args, na);
    default: return t;
    }
}

bool type_is_managed(Type *t) {
    if (t->managed) return t->managed == 2;
    bool m = false;
    switch (t->kind) {
    case TY_STRING: case TY_LIST: case TY_MAP: case TY_SET: case TY_FUNC: case TY_STREAM: case TY_MUTEX: case TY_ATOMIC:
    case TY_CLASS: case TY_INTERFACE: case TY_PY: case TY_WEAK: case TY_TASK: case TY_CHANNEL:
        m = true;
        break;
    case TY_FOREIGN:
        m = t->decl->foreign == FOREIGN_CPP;      // a C++ object is held through a counted handle
        break;
    case TY_ENUM:
        m = type_is_boxed_enum(t);
        break;
    case TY_OPT: case TY_ARRAY:
        m = type_is_managed(t->elem);
        break;
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) if (type_is_managed(t->args[i])) m = true;
        break;
    case TY_STRUCT: {
        TypeInfo *ti = type_info(t);
        t->managed = 1;      // guards against a struct that (wrongly) contains itself
        for (int i = 0; i < ti->nfields; i++) if (type_is_managed(ti->fields[i].type)) m = true;
        break;
    }
    default: break;
    }
    t->managed = m ? 2 : 1;
    return m;
}

// ---------------------------------------------------------------- erasing conditions

extern Func *init_func;
// A condition is only for the checker and the prover: once they are done, `Index` is `int`
// everywhere, so the code generators never meet a type with a condition.
static void erase_stmts(CStmt **ss, int n);
static void erase_var(CVar *v) {
    if (!v) return;
    v->type = type_erase(v->type);
    v->narrowed = type_erase(v->narrowed);
}
static void erase_expr(CExpr *e) {
    if (!e) return;
    e->type = type_erase(e->type);
    e->full = NULL;
    e->type2 = type_erase(e->type2);
    erase_var(e->var);
    erase_expr(e->a);
    erase_expr(e->b);
    erase_expr(e->c);
    for (int i = 0; i < e->nargs; i++) erase_expr(e->args[i]);
    erase_stmts(e->stmts, e->nstmts);
    erase_expr(e->empty);
}
static void erase_stmts(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (!s) continue;
        erase_var(s->var);
        erase_expr(s->e);
        erase_expr(s->target);
        erase_expr(s->msg);
        erase_stmts(s->body, s->nbody);
        erase_stmts(s->els, s->nels);
        erase_stmts(s->step, s->nstep);
    }
}
static void erase_func(Func *f) {
    for (int i = 0; i < f->nparams; i++) erase_var(f->params[i]);
    erase_var(f->this_var);
    erase_var(f->ens_result);
    for (int i = 0; i < f->ncaptures; i++) erase_var(f->captures[i]);
    f->ret = type_erase(f->ret);
    f->ftype = type_erase(f->ftype);
    f->yield_type = type_erase(f->yield_type);
    erase_stmts(f->body, f->nbody);
    erase_stmts(f->req, f->nreq);
    for (int i = 0; i < f->nens; i++) erase_expr(f->ens[i]);
}

void erase_conditions(void) {
    for (int i = 0; i < all_funcs.len; i++) erase_func(all_funcs.data[i]);
    if (init_func) erase_func(init_func);
    for (int i = 0; i < all_globals.len; i++) {
        CVar *g = all_globals.data[i];
        erase_var(g);
        erase_expr(g->ginit);
        erase_expr(g->alias);
    }
    for (int i = 0; i < all_types.len; i++) {
        Type *t = all_types.data[i];
        if (t->cdecl || !t->info) continue;
        TypeInfo *ti = t->info;
        for (int k = 0; k < ti->nfields; k++) ti->fields[k].type = type_erase(ti->fields[k].type);
        for (int c = 0; c < ti->ncases; c++)
            for (int k = 0; k < ti->cases[c].nfields; k++) ti->cases[c].fields[k].type = type_erase(ti->cases[c].fields[k].type);
    }
}
