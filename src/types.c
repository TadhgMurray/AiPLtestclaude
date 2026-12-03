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
        if (base->kind == TY_FUNC) sb_printf(&b, "(%s)", type_str(base)); else sb_puts(&b, type_str(base));
        for (Type *d = t; d->kind == TY_LIST || d->kind == TY_ARRAY; d = d->elem) {
            if (d->kind == TY_LIST) sb_puts(&b, "[]"); else sb_printf(&b, "[%lld]", (long long)d->alen);
        }
        s = xstrndup(b.data, b.len);
        break;
    }
    case TY_SET: s = xfmt("set[%s]", type_str(t->elem)); break;
    case TY_MAP: s = xfmt("map[%s, %s]", type_str(t->elem), type_str(t->val)); break;
    case TY_OPT:
        s = t->elem->kind == TY_FUNC ? xfmt("(%s)?", type_str(t->elem)) : xfmt("%s?", type_str(t->elem));
        break;
    case TY_STREAM: s = xfmt("stream[%s]", type_str(t->elem)); break;
    case TY_MUTEX: s = xfmt("Mutex[%s]", type_str(t->elem)); break;
    case TY_ATOMIC: s = xfmt("Atomic[%s]", type_str(t->elem)); break;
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
        if (t->nargs == 1 && t->args[0]->kind != TY_TUPLE && t->args[0]->kind != TY_FUNC) sb_puts(&b, type_str(t->args[0]));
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
        if (t->nargs == 0) { s = t->decl->name; break; }
        SB b = {0};
        sb_puts(&b, t->decl->name);
        sb_putc(&b, '[');
        for (int i = 0; i < t->nargs; i++) { if (i) sb_puts(&b, ", "); sb_puts(&b, type_str(t->args[i])); }
        sb_putc(&b, ']');
        s = xstrndup(b.data, b.len);
        break;
    }
    case TY_PARAM: s = t->name; break;
    case TY_FOREIGN: s = t->decl->name; break;
    case TY_PY: s = "Py"; break;
    case TY_WEAK: s = xfmt("weak %s?", type_str(t->elem)); break;
    }
    t->text = s;
    return s;
}

bool type_has_param(Type *t) {
    if (!t) return false;
    if (t->kind == TY_PARAM) return true;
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
    case TY_CLASS: case TY_INTERFACE: case TY_PY: case TY_WEAK:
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
