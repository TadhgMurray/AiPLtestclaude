// Checker, part 3: expressions, conversions between types, and places that can be assigned.
#include "check.h"
#include <math.h>

// ---------------------------------------------------------------- building core expressions

CExpr *ce_new(CEKind k, Type *t, Loc loc) {
    CExpr *e = xalloc(sizeof *e);
    e->kind = k;
    e->type = t;
    e->loc = loc;
    return e;
}
CExpr *ce_var(CVar *v, Loc loc) { CExpr *e = ce_new(CE_VAR, v->type, loc); e->var = v; return e; }
CExpr *ce_int(int64_t v, Type *t, Loc loc) { CExpr *e = ce_new(CE_INT, t, loc); e->ival = v; return e; }
CExpr *ce_bool(bool v, Loc loc) { CExpr *e = ce_new(CE_BOOL, t_bool, loc); e->ival = v; return e; }
CExpr *ce_str(const char *s, int len, Loc loc) { CExpr *e = ce_new(CE_STR, t_string, loc); e->sval = s; e->slen = len; return e; }

CExpr *ce_intr(int op, Type *t, Loc loc, int nargs, ...) {
    CExpr *e = ce_new(CE_INTR, t, loc);
    e->op = op;
    e->nargs = nargs;
    e->args = xalloc(sizeof(CExpr *) * (size_t)(nargs + 1));
    va_list ap;
    va_start(ap, nargs);
    for (int i = 0; i < nargs; i++) e->args[i] = va_arg(ap, CExpr *);
    va_end(ap);
    e->checked = true;
    return e;
}

CExpr *ce_bin(int op, CExpr *a, CExpr *b, Type *t, Loc loc) {
    CExpr *e = ce_new(CE_BINOP, t, loc);
    e->op = op;
    e->a = a;
    e->b = b;
    e->checked = type_is_int(t);
    return e;
}
CExpr *ce_cmp(int op, CExpr *a, CExpr *b, Loc loc) {
    CExpr *e = ce_new(CE_CMP, t_bool, loc);
    e->op = op;
    e->a = a;
    e->b = b;
    return e;
}
CExpr *ce_not(CExpr *a) {
    if (a->kind == CE_BOOL) return ce_bool(!a->ival, a->loc);
    CExpr *e = ce_new(CE_NOT, t_bool, a->loc);
    e->a = a;
    return e;
}
CExpr *ce_and(CExpr *a, CExpr *b) {
    if (!a) return b;
    if (!b) return a;
    CExpr *e = ce_new(CE_AND, t_bool, a->loc);
    e->a = a;
    e->b = b;
    return e;
}
// Reading a field. A `weak` field holds a cell; what is read is the object, if it is still there.
CExpr *field_read(CExpr *a, int index, Type *t, Loc loc) {
    CExpr *f = ce_field(a, index, t, loc);
    if (t->kind != TY_WEAK) return f;
    return ce_intr(I_WEAK_GET, type_opt(t->elem), loc, 1, f);
}

CExpr *ce_field(CExpr *a, int index, Type *t, Loc loc) {
    CExpr *e = ce_new(CE_FIELD, t, loc);
    e->a = a;
    e->index = index;
    return e;
}
CExpr *ce_index(CExpr *a, CExpr *i, Type *t, bool checked, Loc loc) {
    CExpr *e = ce_new(CE_INDEX, t, loc);
    e->a = a;
    e->b = i;
    e->checked = checked;
    return e;
}
CExpr *ce_block(StmtVec stmts, CExpr *value, Type *t, Loc loc) {
    CExpr *e = ce_new(CE_BLOCK, t, loc);
    e->stmts = stmts.data;
    e->nstmts = stmts.len;
    e->a = value;
    return e;
}

CExpr *ce_copy(CExpr *e) {
    if (!e) return NULL;
    CExpr *c = xalloc(sizeof *c);
    *c = *e;
    c->a = ce_copy(e->a);
    c->b = ce_copy(e->b);
    c->c = ce_copy(e->c);
    if (e->nargs) {
        c->args = xalloc(sizeof(CExpr *) * (size_t)e->nargs);
        for (int i = 0; i < e->nargs; i++) c->args[i] = ce_copy(e->args[i]);
    }
    return c;
}

static CExpr *ce_error(Loc loc) { return ce_new(CE_INT, t_error, loc); }

bool is_pure(CExpr *e) {
    if (!e) return true;
    switch (e->kind) {
    case CE_INT: case CE_FLOAT: case CE_BOOL: case CE_STR: case CE_NONE: return true;
    case CE_VAR: return true;
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET: case CE_UPCAST: case CE_DOWNCAST: return is_pure(e->a);
    default: return false;
    }
}

CExpr *to_tmp(FnCtx *ctx, CExpr *e) {
    if (e->kind == CE_VAR || e->kind == CE_INT || e->kind == CE_BOOL || e->kind == CE_FLOAT) return e;
    CVar *t = new_tmp(ctx, e->type);
    emit(ctx, cs_let(t, e, e->loc));
    return ce_var(t, e->loc);
}

// Make a place safe to mention twice: anything with an effect is worked out once, up front.
CExpr *stabilize_place(FnCtx *ctx, CExpr *p) {
    switch (p->kind) {
    case CE_VAR: return p;
    case CE_FIELD:
        if (p->a->type->kind == TY_CLASS) { if (!is_pure(p->a)) p->a = to_tmp(ctx, p->a); }
        else p->a = stabilize_place(ctx, p->a);
        return p;
    case CE_INDEX: case CE_MAP_GET:
        p->a = stabilize_place(ctx, p->a);
        if (!is_pure(p->b)) p->b = to_tmp(ctx, p->b);
        return p;
    case CE_TUPLE_GET: case CE_OPT_GET: case CE_UPCAST: case CE_DOWNCAST:
        p->a = stabilize_place(ctx, p->a);
        return p;
    default:
        return to_tmp(ctx, p);
    }
}

CVar *place_root(CExpr *p) {
    for (;;) {
        switch (p->kind) {
        case CE_VAR: return p->var;
        case CE_FIELD:
            if (p->a->type->kind == TY_CLASS) return NULL;
            p = p->a;
            break;
        case CE_INDEX: case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET:
            p = p->a;
            break;
        default: return NULL;
        }
    }
}

bool place_through_object(CExpr *p) {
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

bool expr_mentions(Expr *e, const char *name) {
    if (!e) return false;
    if (e->kind == E_IDENT && e->name == name) return true;
    if (expr_mentions(e->a, name) || expr_mentions(e->b, name) || expr_mentions(e->c, name)) return true;
    for (int i = 0; i < e->nitems; i++) {
        if (e->items && expr_mentions(e->items[i], name)) return true;
        if (e->vals && expr_mentions(e->vals[i], name)) return true;
    }
    for (int i = 0; i < e->nparts; i++) if (e->parts[i].is_expr && expr_mentions(e->parts[i].e, name)) return true;
    if (e->body_expr && expr_mentions(e->body_expr, name)) return true;
    for (int i = 0; i < e->ncomps; i++)
        if (expr_mentions(e->comps[i].iter, name) || expr_mentions(e->comps[i].cond, name)) return true;
    for (int i = 0; i < e->narms; i++)
        if (expr_mentions(e->arms[i].guard, name) || expr_mentions(e->arms[i].value, name)) return true;
    return false;
}

// ---------------------------------------------------------------- conversions between types

static bool int_fits(int64_t v, Type *t, bool is_u64_bits) {
    switch (t->kind) {
    case TY_INT: return !is_u64_bits;
    case TY_I8: return !is_u64_bits && v >= -128 && v <= 127;
    case TY_I16: return !is_u64_bits && v >= -32768 && v <= 32767;
    case TY_I32: return !is_u64_bits && v >= INT32_MIN && v <= INT32_MAX;
    case TY_U8: return !is_u64_bits && v >= 0 && v <= 255;
    case TY_U16: return !is_u64_bits && v >= 0 && v <= 65535;
    case TY_U32: return !is_u64_bits && v >= 0 && v <= (int64_t)UINT32_MAX;
    case TY_U64: return is_u64_bits || v >= 0;
    default: return false;
    }
}

// Does every value of whole-number type `from` fit in `to`?
static bool int_widens(Type *from, Type *to) {
    if (from == to) return true;
    int fb = type_bits(from), tb = type_bits(to);
    bool fs = type_is_signed(from), ts = type_is_signed(to);
    if (fs == ts) return tb >= fb;
    if (!fs && ts) return tb > fb;
    return false;
}

// ---------------------------------------------------------------- types with a condition (SPEC 5.6)

// Can a value of type `from` be used as a `to` as it is? It can when `to` asks no more than
// `from` already says: a condition can always be dropped, and kept only where it is known.
// Values are copied, so a list of `Index` is a list of `int` too; a function may be used
// where one that takes less or gives more is wanted.
bool cond_free(Type *from, Type *to) {
    if (from == to) return true;
    if (from->cdecl && cond_free(from->base, to)) return true;
    if (to->cdecl || from->cdecl || from->kind != to->kind) return false;
    switch (from->kind) {
    case TY_LIST: case TY_SET: case TY_OPT: case TY_STREAM:
        return cond_free(from->elem, to->elem);
    case TY_MAP:
        return cond_free(from->elem, to->elem) && cond_free(from->val, to->val);
    case TY_TUPLE:
        if (from->nargs != to->nargs) return false;
        for (int i = 0; i < from->nargs; i++) if (!cond_free(from->args[i], to->args[i])) return false;
        return true;
    case TY_FUNC:
        if (from->nargs != to->nargs || !cond_free(from->ret, to->ret)) return false;
        for (int i = 0; i < from->nargs; i++) if (!cond_free(to->args[i], from->args[i])) return false;
        return true;
    default:
        return false;
    }
}

// The same value, seen as type `to`: nothing happens when the program runs.
static CExpr *retype(CExpr *e, Type *to) {
    CExpr *c = xalloc(sizeof *c);
    *c = *e;
    c->type = to;
    c->full = NULL;
    return c;
}

// An expression of a type with a condition is looked at as the type the condition is on, so
// that everything that works on an `int` works on an `Index`. `full` keeps the whole type,
// for a conversion that needs no test and for the prover.
CExpr *strip_cond(CExpr *e) {
    if (!e->type || !e->type->cdecl) return e;
    CExpr *c = xalloc(sizeof *c);
    *c = *e;
    c->full = e->full ? e->full : e->type;
    c->type = type_strip(e->type);
    return c;
}

// `v` made into a `to`: the condition is tested, unless the prover shows it holds.
static CExpr *cond_check(FnCtx *ctx, CExpr *v, Type *to) {
    Loc loc = v->loc;
    if (!to->cond_fn) return retype(v, to);         // an error was reported about the type already
    CVar *tmp = new_tmp(ctx, to->base);
    tmp->stop_name = "value";
    StmtVec sv = {0};
    vec_push(sv, cs_let(tmp, v, loc));
    CExpr *call = ce_new(CE_CALL, t_bool, loc);
    call->fn = to->cond_fn;
    call->nargs = 1;
    call->args = xalloc(sizeof(CExpr *));
    call->args[0] = ce_var(tmp, loc);
    call->refs = xalloc(sizeof(bool));
    const char *msg = xfmt("the value does not meet the condition of `%s`: `%s`", type_str(to), to->cdecl->cond_text);
    vec_push(sv, cs_check(call, STOP_TYPE, ce_str(msg, (int)strlen(msg), loc), loc));
    return ce_block(sv, ce_var(tmp, loc), to, loc);
}

Type *unify_types(Type *a, Type *b) {
    if (a == b) return a;
    if (type_has_cond(a) || type_has_cond(b)) {
        if (cond_free(a, b)) return b;
        if (cond_free(b, a)) return a;
        if (a->cdecl || b->cdecl) return unify_types(type_strip(a), type_strip(b));
    }
    if (a->kind == TY_ERROR) return b;
    if (b->kind == TY_ERROR) return a;
    if (a->kind == TY_NONE) return b->kind == TY_OPT ? b : type_opt(b);
    if (b->kind == TY_NONE) return a->kind == TY_OPT ? a : type_opt(a);
    if (a->kind == TY_OPT && a->elem == b) return a;
    if (b->kind == TY_OPT && b->elem == a) return b;
    if (a->kind == TY_OPT && b->kind == TY_OPT) {
        Type *u = unify_types(a->elem, b->elem);
        return u ? type_opt(u) : NULL;
    }
    if (type_is_int(a) && type_is_int(b)) {
        if (int_widens(a, b)) return b;
        if (int_widens(b, a)) return a;
        return NULL;
    }
    if (type_is_number(a) && type_is_number(b)) {
        if (a == t_f32 && b == t_f32) return t_f32;
        return t_float;
    }
    if (a->kind == TY_EMPTY_LIST && b->kind == TY_LIST) return b;
    if (b->kind == TY_EMPTY_LIST && a->kind == TY_LIST) return a;
    if (a->kind == TY_EMPTY_BRACES && (b->kind == TY_MAP || b->kind == TY_SET)) return b;
    if (b->kind == TY_EMPTY_BRACES && (a->kind == TY_MAP || a->kind == TY_SET)) return a;
    if (a->kind == TY_LIST && b->kind == TY_LIST) {
        Type *u = unify_types(a->elem, b->elem);
        return u ? type_list(u) : NULL;
    }
    if (a->kind == TY_CLASS && b->kind == TY_CLASS) {
        for (Type *c = a; c; c = type_info(c)->parent) if (class_is_subclass(b, c)) return c;
        return NULL;
    }
    if (a->kind == TY_TUPLE && b->kind == TY_TUPLE && a->nargs == b->nargs) {
        Type *parts[64];
        for (int i = 0; i < a->nargs && i < 64; i++) {
            parts[i] = unify_types(a->args[i], b->args[i]);
            if (!parts[i]) return NULL;
        }
        return type_tuple(parts, a->nargs);
    }
    return NULL;
}

// ---------------------------------------------------------------- arrays

// A whole number the checker knows: a literal, a `fixed` global whose starting value is one,
// or sums and products of those.
bool core_const_int(CExpr *e, int64_t *out) {
    if (!e) return false;
    switch (e->kind) {
    case CE_INT:
        if (!type_is_int(e->type) || (e->type == t_u64 && e->ival < 0)) return false;
        *out = e->ival;
        return true;
    case CE_VAR:
        if (!e->var->is_global || !e->var->is_fixed || !e->var->gdecl || !type_is_int(e->var->type)) return false;
        return const_int_expr(e->var->gdecl->module, e->var->gdecl->init, out, 1);
    case CE_CONV:
        // (a narrower type keeps a small number as it is; a bigger one is left to the run-time test)
        return type_is_int(e->type) && core_const_int(e->a, out) && (e->type == t_int || (*out >= 0 && *out <= 127));
    case CE_UNOP: {
        int64_t a;
        if (e->op != OP_NEG || !core_const_int(e->a, &a)) return false;
        return !__builtin_sub_overflow((int64_t)0, a, out);
    }
    case CE_BINOP: {
        int64_t a, b;
        if (e->wrapping || !core_const_int(e->a, &a) || !core_const_int(e->b, &b)) return false;
        if (e->op == OP_ADD) return !__builtin_add_overflow(a, b, out);
        if (e->op == OP_SUB) return !__builtin_sub_overflow(a, b, out);
        if (e->op == OP_MUL) return !__builtin_mul_overflow(a, b, out);
        // (between numbers that are not negative, every way of rounding gives the same)
        if (e->op == OP_DIV && a >= 0 && b > 0) { *out = a / b; return true; }
        if (e->op == OP_MOD && a >= 0 && b > 0) { *out = a % b; return true; }
        return false;
    }
    default: return false;
    }
}

static CExpr *unchecked_inc(CVar *i, Loc loc) {
    CExpr *e = ce_bin(OP_ADD, ce_var(i, loc), ce_int(1, t_int, loc), t_int, loc);
    e->checked = false;
    return e;
}

// for (i = 0; i < n; i++) { body }, with `i` a new temporary
static CStmt *count_loop(FnCtx *ctx, CVar **i, int64_t n, Loc loc) {
    *i = new_tmp(ctx, t_int);
    emit(ctx, cs_let(*i, ce_int(0, t_int, loc), loc));
    CStmt *loop = cs_new(CS_LOOP, loc);
    loop->e = ce_cmp(OP_LT, ce_var(*i, loc), ce_int(n, t_int, loc), loc);
    loop->step = xalloc(sizeof(CStmt *));
    loop->step[0] = cs_assign(ce_var(*i, loc), unchecked_inc(*i, loc), loc);
    loop->nstep = 1;
    loop->body = xalloc(sizeof(CStmt *));
    loop->nbody = 1;
    return loop;
}

// A list with the elements of the array `a`, in order.
CExpr *array_to_list(FnCtx *ctx, CExpr *a, Loc loc) {
    Type *at = a->type, *lt = type_list(at->elem);
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    if (!is_pure(a)) {
        CVar *src = new_tmp(ctx, at);
        emit(ctx, cs_let(src, a, loc));
        a = ce_var(src, loc);
    }
    CVar *out = new_tmp(ctx, lt), *i;
    emit(ctx, cs_let(out, ce_new(CE_LIST, lt, loc), loc));
    CStmt *loop = count_loop(ctx, &i, at->alen, loc);
    loop->body[0] = cs_expr(ce_intr(I_LIST_PUSH, t_void, loc, 2, ce_var(out, loc), ce_index(ce_copy(a), ce_var(i, loc), at->elem, false, loc)));
    emit(ctx, loop);
    ctx->out = save;
    return ce_block(sv, ce_var(out, loc), lt, loc);
}

// The array `arr` with the elements of the list `l`. The list must have exactly that many
// elements: that is tested when the program runs, unless the compiler can show it.
CExpr *list_to_array(FnCtx *ctx, CExpr *l, Type *arr, Loc loc) {
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    CVar *src = new_tmp(ctx, l->type);
    emit(ctx, cs_let(src, l, loc));
    CExpr *len = ce_intr(I_LEN, t_int, loc, 1, ce_var(src, loc));
    CExpr *msg = ce_new(CE_STRBUILD, t_string, loc);
    const char *tail = xfmt(" cannot be converted to `%s`", type_str(arr));
    msg->nargs = 3;
    msg->args = xalloc(sizeof(CExpr *) * 3);
    msg->fmts = xalloc(sizeof(char *) * 3);
    msg->args[0] = ce_str("a list of length ", 17, loc);
    msg->args[1] = ce_copy(len);
    msg->args[2] = ce_str(tail, (int)strlen(tail), loc);
    emit(ctx, cs_check(ce_cmp(OP_EQ, len, ce_int(arr->alen, t_int, loc), loc), STOP_CHECK, msg, loc));
    CVar *out = new_tmp(ctx, arr), *i;
    emit(ctx, cs_let(out, NULL, loc));
    CStmt *loop = count_loop(ctx, &i, arr->alen, loc);
    loop->body[0] = cs_assign(ce_index(ce_var(out, loc), ce_var(i, loc), arr->elem, false, loc),
                              ce_index(ce_var(src, loc), ce_var(i, loc), arr->elem, false, loc), loc);
    emit(ctx, loop);
    ctx->out = save;
    return ce_block(sv, ce_var(out, loc), arr, loc);
}

// What is written where an array is wanted: a list literal with exactly that many elements,
// or one repeated a number of times known when compiling. NULL when `e` is neither, or does not fit.
static CExpr *array_from_literal(FnCtx *ctx, CExpr *e, Type *to) {
    CExpr *pat = e;
    int64_t times = 1;
    bool fill = false;
    if (e->kind == CE_INTR && e->op == I_LIST_REPEAT && e->nargs == 2) {
        pat = e->args[0];
        fill = true;
        if (!core_const_int(e->args[1], &times) || times < 1) return NULL;
    }
    if (pat->kind != CE_LIST || pat->nargs < 1) return NULL;
    if (to->alen % pat->nargs != 0 || to->alen / pat->nargs != times) return NULL;
    CExpr *c = ce_new(CE_ARRAY, to, e->loc);
    c->index = fill && times > 1;
    c->nargs = pat->nargs;
    c->args = xalloc(sizeof(CExpr *) * (size_t)(pat->nargs + 1));
    for (int i = 0; i < pat->nargs; i++) {
        c->args[i] = try_coerce(ctx, pat->args[i], to->elem);
        if (!c->args[i] || c->args[i]->type != to->elem) return NULL;
    }
    return c;
}

// Why `e` does not fit the array type `to`: said about the literal itself where it is one.
static bool array_literal_error(FnCtx *ctx, CExpr *e, Type *to, Loc loc) {
    CExpr *pat = e;
    int64_t times = 1;
    if (e->kind == CE_INTR && e->op == I_LIST_REPEAT && e->nargs == 2 && e->args[0]->kind == CE_LIST) {
        pat = e->args[0];
        if (!core_const_int(e->args[1], &times)) {
            error_at(e->args[1]->loc, "how many times the list is repeated must be known when compiling, to make `%s`\nhelp: write a whole number, or the name of a `fixed` global", type_str(to));
            return true;
        }
        if (times < 0) times = 0;
    } else if (e->kind != CE_LIST) return false;
    int64_t made = (int64_t)pat->nargs * times;
    if (made != to->alen) {
        error_at(loc, "this makes %lld element%s, but `%s` has exactly %lld", (long long)made, made == 1 ? "" : "s", type_str(to), (long long)to->alen);
        return true;
    }
    for (int i = 0; i < pat->nargs; i++) {
        CExpr *c = try_coerce(ctx, pat->args[i], to->elem);
        if (!c || c->type != to->elem) { coerce(ctx, pat->args[i], to->elem, pat->args[i]->loc, "an element of the array"); return true; }
    }
    return false;
}

CExpr *try_coerce(FnCtx *ctx, CExpr *e, Type *to) {
    Type *from = e->type;
    if (from == to || from->kind == TY_ERROR || to->kind == TY_ERROR) return e;
    if (to->kind == TY_PARAM) return e;
    if (type_has_cond(from) && cond_free(from, to)) return retype(e, to);
    if (to->cdecl) {
        if (e->full && cond_free(e->full, to)) return retype(e, to);
        CExpr *inner = try_coerce(ctx, e, to->base);
        if (!inner || inner->type != to->base) return NULL;
        return cond_check(ctx, inner, to);
    }
    if (from->kind == TY_PY || to->kind == TY_PY) return py_coerce(ctx, e, to);     // copied across, and tested coming back
    if (to->kind == TY_WEAK) {
        CExpr *v = try_coerce(ctx, e, type_opt(to->elem));
        return v ? ce_intr(I_WEAK_NEW, to, e->loc, 1, v) : NULL;
    }
    // literals take the type that is wanted
    if (e->kind == CE_INT && type_is_int(from)) {
        if (type_is_int(to)) {
            if (!int_fits(e->ival, to, from == t_u64 && e->ival < 0)) return NULL;
            CExpr *c = ce_int(e->ival, to, e->loc);
            return c;
        }
        if (type_is_float(to)) {
            CExpr *c = ce_new(CE_FLOAT, to, e->loc);
            c->fval = (from == t_u64) ? (double)(uint64_t)e->ival : (double)e->ival;
            return c;
        }
    }
    if (e->kind == CE_FLOAT && type_is_float(to)) {
        CExpr *c = ce_new(CE_FLOAT, to, e->loc);
        c->fval = e->fval;
        return c;
    }
    if (type_is_int(from) && type_is_int(to) && int_widens(from, to)) {
        CExpr *c = ce_new(CE_CONV, to, e->loc);
        c->a = e;
        return c;
    }
    if ((type_is_int(from) && to == t_float) || (from == t_f32 && to == t_float) ||
        (type_is_int(from) && type_bits(from) <= 16 && to == t_f32)) {
        CExpr *c = ce_new(CE_CONV, to, e->loc);
        c->a = e;
        return c;
    }
    if (from->kind == TY_NONE && to->kind == TY_OPT) return ce_new(CE_NONE, to, e->loc);
    if (from->kind == TY_EMPTY_LIST && to->kind == TY_LIST) return ce_new(CE_LIST, to, e->loc);
    if (from->kind == TY_EMPTY_BRACES && to->kind == TY_MAP) return ce_new(CE_MAP, to, e->loc);
    if (from->kind == TY_EMPTY_BRACES && to->kind == TY_SET) return ce_new(CE_SET, to, e->loc);
    if (from->kind == TY_OPT && to->kind == TY_OPT && type_has_cond(to->elem)) {
        // an optional has at most one part: it is tested if it is there
        StmtVec sv = {0};
        StmtVec *save = ctx->out;
        ctx->out = &sv;
        CExpr *t = to_tmp(ctx, e);
        ctx->out = save;
        CExpr *g = ce_new(CE_OPT_GET, from->elem, e->loc);
        g->a = ce_copy(t);
        CExpr *inner = try_coerce(ctx, g, to->elem);
        if (!inner || inner->type != to->elem) return NULL;
        CExpr *w = ce_new(CE_OPT_WRAP, to, e->loc);
        w->a = inner;
        CExpr *has = ce_new(CE_OPT_HAS, t_bool, e->loc);
        has->a = t;
        CExpr *c = ce_new(CE_COND, to, e->loc);
        c->a = has;
        c->b = w;
        c->c = ce_new(CE_NONE, to, e->loc);
        return ce_block(sv, c, to, e->loc);
    }
    if (to->kind == TY_OPT) {
        CExpr *inner = try_coerce(ctx, e, to->elem);
        if (!inner || inner->type != to->elem) return NULL;
        CExpr *w = ce_new(CE_OPT_WRAP, to, e->loc);
        w->a = inner;
        return w;
    }
    if (from->kind == TY_CLASS && to->kind == TY_CLASS && class_is_subclass(from, to)) {
        CExpr *c = ce_new(CE_UPCAST, to, e->loc);
        c->a = e;
        return c;
    }
    if (to->kind == TY_INTERFACE && type_implements(from, to)) {
        CExpr *c = ce_new(CE_TO_IFACE, to, e->loc);
        c->a = e;
        return c;
    }
    if (to->kind == TY_ARRAY) return array_from_literal(ctx, e, to);
    // a literal collection whose parts convert
    if (e->kind == CE_LIST && to->kind == TY_LIST) {
        CExpr *c = ce_new(CE_LIST, to, e->loc);
        c->nargs = e->nargs;
        c->args = xalloc(sizeof(CExpr *) * (size_t)(e->nargs + 1));
        for (int i = 0; i < e->nargs; i++) {
            c->args[i] = try_coerce(ctx, e->args[i], to->elem);
            if (!c->args[i] || c->args[i]->type != to->elem) return NULL;
        }
        return c;
    }
    if (e->kind == CE_SET && to->kind == TY_SET) {
        CExpr *c = ce_new(CE_SET, to, e->loc);
        c->nargs = e->nargs;
        c->args = xalloc(sizeof(CExpr *) * (size_t)(e->nargs + 1));
        for (int i = 0; i < e->nargs; i++) {
            c->args[i] = try_coerce(ctx, e->args[i], to->elem);
            if (!c->args[i] || c->args[i]->type != to->elem) return NULL;
        }
        return c;
    }
    if (e->kind == CE_MAP && to->kind == TY_MAP) {
        CExpr *c = ce_new(CE_MAP, to, e->loc);
        c->nargs = e->nargs;
        c->args = xalloc(sizeof(CExpr *) * (size_t)(e->nargs + 1));
        for (int i = 0; i < e->nargs; i++) {
            Type *want = (i % 2 == 0) ? to->elem : to->val;
            c->args[i] = try_coerce(ctx, e->args[i], want);
            if (!c->args[i] || c->args[i]->type != want) return NULL;
        }
        return c;
    }
    if (e->kind == CE_TUPLE && to->kind == TY_TUPLE && e->nargs == to->nargs) {
        CExpr *c = ce_new(CE_TUPLE, to, e->loc);
        c->nargs = e->nargs;
        c->args = xalloc(sizeof(CExpr *) * (size_t)(e->nargs + 1));
        for (int i = 0; i < e->nargs; i++) {
            c->args[i] = try_coerce(ctx, e->args[i], to->args[i]);
            if (!c->args[i] || c->args[i]->type != to->args[i]) return NULL;
        }
        return c;
    }
    return NULL;
}

CExpr *coerce(FnCtx *ctx, CExpr *e, Type *to, Loc loc, const char *what) {
    if (!to) return e;
    CExpr *c = try_coerce(ctx, e, to);
    if (c) return c;
    Type *from = e->type;
    const char *hint = "";
    if (to->kind == TY_ARRAY && array_literal_error(ctx, e, to, loc)) return ce_error(loc);
    if (e->kind == CE_INT && type_is_int(from) && type_is_int(to)) {
        error_at(loc, "%lld does not fit in `%s`", (long long)e->ival, type_str(to));
        return ce_error(loc);
    }
    if (type_is_number(from) && type_is_number(to)) hint = xfmt("\nhelp: convert it with `%s(...)`", type_str(to));
    else if (from->kind == TY_OPT && from->elem == to) hint = "\nnote: it may be `none`\nhelp: test it against `none` first, or give a fallback with `??`";
    else if (from->kind == TY_NONE) hint = xfmt("\nnote: `none` fits only a type that ends in `?`, such as `%s?`", type_str(to));
    else if (from == t_void) hint = "\nnote: this gives no value";
    else if (from->kind == TY_FUNC && from->nargs == 0 && from->ret == to) hint = "\nhelp: this is a function; call it with `()` to get its value";
    else if (from == t_string && to == t_char) hint = "\nhelp: a character is written between single quotes, as in `'a'`";
    else if (from == t_string && type_is_number(to) && e->kind != CE_STR) hint = xfmt("\nhelp: `parse_%s(...)` reads a number from text, and gives `none` when the text is not a number", type_is_float(to) ? "float" : "int");
    else if (to == t_string) hint = "\nhelp: convert it with `string(...)`, or put it in text, as in `\"{value}\"`";
    else if (to->kind == TY_LIST && from->kind == TY_ARRAY && from->elem == to->elem) hint = "\nnote: an array is not a list: its length is part of its type\nhelp: `list(...)` gives a list with the same elements";
    else if (to->kind == TY_ARRAY && from->kind == TY_LIST && from->elem == to->elem) hint = xfmt("\nnote: a list can have any length, and this needs exactly %lld elements\nhelp: convert it with `%s(...)`, which tests the length", (long long)to->alen, type_str(to));
    else if (to->kind == TY_ARRAY && from->kind == TY_ARRAY && from->elem == to->elem) hint = "\nnote: the length is part of an array's type";
    else if (to->kind == TY_LIST && to->elem == from) hint = "\nhelp: a list with one element is written `[value]`";
    else if (type_has_cond(to) && type_erase(from) == type_erase(to))
        hint = xfmt("\nnote: nothing says the parts of this `%s` meet the condition that `%s` asks of them\nhelp: build the new value a part at a time: each part is tested as it is converted", type_str(from), type_str(to));
    if (what) error_at(loc, "%s needs `%s`, but this is `%s`%s", what, type_str(to), type_str(from), hint);
    else error_at(loc, "expected `%s`, but this is `%s`%s", type_str(to), type_str(from), hint);
    return ce_error(loc);
}

CExpr *check_expr_to(FnCtx *ctx, Expr *e, Type *to, const char *what) {
    CExpr *c = check_expr(ctx, e, to);
    return coerce(ctx, c, to, e->loc, what);
}

CExpr *check_cond(FnCtx *ctx, Expr *e, const char *what) {
    CExpr *c = check_expr(ctx, e, t_bool);
    if (c->type == t_bool || c->type->kind == TY_ERROR) return c;
    if (c->type->kind == TY_PY) return py_coerce(ctx, c, t_bool);       // Python's own idea of true and false
    if (type_is_number(c->type)) error_at(e->loc, "%s must be a `bool`, but this is `%s`\nhelp: a number is not a truth value, so compare it, as in `x != 0`", what, type_str(c->type));
    else if (c->type->kind == TY_OPT) error_at(e->loc, "%s must be a `bool`, but this is `%s`\nhelp: compare it with `none`, as in `x != none`", what, type_str(c->type));
    else error_at(e->loc, "%s must be a `bool`, but this is `%s`", what, type_str(c->type));
    return ce_bool(true, e->loc);
}

// ---------------------------------------------------------------- names

// A parallel task reaches the variables around it in place, through a pointer: the code
// that started the tasks waits for them, so the variables outlive every task.
CVar *capture_by_ref(FnCtx *ctx, CVar *v, FnCtx *owner, Loc loc) {
    for (int i = 0; i < ctx->cap_outer.len; i++)
        if (ctx->cap_outer.data[i] == v) return ctx->cap_inner.data[i];
    CVar *src = v;
    bool unassigned = false;
    if (ctx->outer != owner) src = capture_by_ref(ctx->outer, v, owner, loc);
    else if (v->da >= 0 && !(ctx->outer->flow.assigned[v->da / 64] & (1ull << (v->da % 64)))) unassigned = true;
    CVar *inner = xalloc(sizeof *inner);
    inner->name = v->name;
    inner->type = v->type;
    inner->id = next_id();
    inner->loc = v->loc;
    inner->fn = ctx->fn;
    inner->is_ref = true;
    inner->is_fixed = src->is_fixed || (src->is_param && !src->is_ref) || (src->is_this && !src->is_ref);
    inner->is_this = v->is_this;
    inner->locked = src->locked;
    inner->has_init = true;
    inner->used = true;
    inner->da = -1;
    if (unassigned) {
        // the task may give it its first value
        inner->has_init = false;
        if (ctx->nda < 256) {
            inner->da = ctx->nda++;
            ctx->flow.assigned[inner->da / 64] &= ~(1ull << (inner->da % 64));
            ctx->flow.maybe[inner->da / 64] &= ~(1ull << (inner->da % 64));
        }
    }
    inner->cname = xfmt("c_%s_%d", v->is_this ? "this" : v->name, inner->id);
    vec_push(ctx->cap_outer, v);
    vec_push(ctx->cap_inner, inner);
    vec_push(ctx->cap_init, ce_var(src, loc));
    return inner;
}

// In a parallel task, the task's handle on an outer variable; NULL where it gets a copy instead.
static CVar *task_capture(FnCtx *ctx, CVar *v, FnCtx *owner, Loc loc) {
    if (!ctx->is_task || v->narrowed || v->alias || v->is_tmp || v->is_field_proxy || (v->is_this && !v->is_ref)) return NULL;
    for (FnCtx *c = ctx->outer; c && c != owner; c = c->outer) if (!c->is_task) return NULL;   // a lambda in between has its own copy
    return capture_by_ref(ctx, v, owner, loc);
}

CExpr *read_var(FnCtx *ctx, CVar *v, FnCtx *owner, Loc loc) {
    v->used = true;
    if (owner && owner != ctx && !v->is_global) {
        for (int i = 0; i < ctx->cap_outer.len; i++)
            if (ctx->cap_outer.data[i] == v) {
                if (ctx->cap_inner.data[i]->is_ref) { v = ctx->cap_inner.data[i]; goto own; }
                return ce_var(ctx->cap_inner.data[i], loc);
            }
        CVar *in_place = task_capture(ctx, v, owner, loc);
        if (in_place) { v = in_place; goto own; }
        CExpr *outer_read = read_var(ctx->outer, v, owner, loc);
        CVar *inner = xalloc(sizeof *inner);
        inner->name = v->name;
        inner->type = outer_read->type;
        inner->id = next_id();
        inner->loc = v->loc;
        inner->fn = ctx->fn;
        inner->is_fixed = true;
        inner->has_init = true;
        inner->used = true;
        inner->da = -1;
        inner->is_tmp = true;       // its own copy; not a declared local
        inner->cname = xfmt("c_%s_%d", v->is_this ? "this" : v->name, inner->id);
        vec_push(ctx->cap_outer, v);
        vec_push(ctx->cap_inner, inner);
        vec_push(ctx->cap_init, outer_read);
        return ce_var(inner, loc);
    }
own:
    if (v->is_global && ctx->in_global_init && !v->ginit) {
        error_at(loc, "the global `%s` is used here before its own starting value is set\nnote: a global's starting value may use only the globals declared before it", v->name);
        return ce_error(loc);
    }
    if (v->da >= 0 && v->fn == ctx->fn && !ctx->flow.dead) {
        uint64_t bit = 1ull << (v->da % 64);
        if (!(ctx->flow.assigned[v->da / 64] & bit)) {
            if (v->type && v->type->kind == TY_ARRAY)
                error_at(loc, "`%s` may not have a value yet here\nnote: a variable must be given a value on every path before it is used\nhelp: an array gets its first value as a whole, as in `%s = [...];`", v->name, v->name);
            else error_at(loc, "`%s` may not have a value yet here\nnote: a variable must be given a value on every path before it is used", v->name);
            note_at(v->loc, "`%s` is declared here without a value", v->name);
            ctx->flow.assigned[v->da / 64] |= bit;
        }
    }
    if (v->alias) return ce_copy(v->alias);
    CExpr *e = ce_var(v, loc);
    if (v->narrowed && v->narrowed != v->type) {
        Type *t = v->type;
        while (t != v->narrowed && t->kind == TY_OPT) {
            CExpr *g = ce_new(CE_OPT_GET, t->elem, loc);
            g->a = e;
            e = g;
            t = t->elem;
        }
    }
    return e;
}

// In a constructor, calling a method of the object, handing `this` on or capturing it
// needs every field to have its value: until then the object is not a complete one.
void ctor_this_used(FnCtx *ctx, Loc loc) {
    FnCtx *c = ctx;
    while (c && !c->this_type) c = c->outer;
    if (!c || !c->in_ctor || !c->field_proxy) return;
    if (!c->flow.dead) {
        for (int i = 0; i < c->nfield_proxy; i++) {
            CVar *p = c->field_proxy[i];
            if (p->da >= 0 && !(c->flow.assigned[p->da / 64] & (1ull << (p->da % 64)))) {
                error_at(loc, "the object cannot be used here: its field `%s` has no value yet\nnote: a constructor must give every field a value before it calls a method of the object, hands `this` on, or makes a function that uses it", p->name);
                return;
            }
        }
    }
    c->fn->this_escapes = true;
    note_ctor_this_use(c->this_type, loc);
}

CExpr *resolve_this(FnCtx *ctx, Loc loc, FnCtx **method_ctx) {
    for (FnCtx *c = ctx; c; c = c->outer) {
        if (c->this_type) {
            if (method_ctx) *method_ctx = c;
            return read_var(ctx, c->this_var, c, loc);
        }
    }
    return NULL;
}

// Said where a name is not found in a method that an interface gives a type.
const char *given_note(FnCtx *ctx) {
    for (FnCtx *c = ctx; c; c = c->outer)
        if (c->this_type) {
            if (c->this_type->kind != TY_INTERFACE) return "";
            const char *i = type_str(c->this_type);
            return xfmt("\nnote: a method that the interface `%s` gives is written once for all the types that provide `%s`, so of the type it can use only the methods `%s` lists", i, i, i);
        }
    return "";
}

static bool inside_type(FnCtx *ctx, Type *owner) {
    for (FnCtx *c = ctx; c; c = c->outer)
        if (c->this_type && c->this_type->decl == owner->decl) return true;
    return false;
}

static CExpr *field_of_this(FnCtx *ctx, const char *name, Loc loc, bool reading) {
    for (FnCtx *c = ctx; c; c = c->outer) {
        if (!c->this_type) continue;
        int idx;
        Field *f = find_field(c->this_type, name, &idx);
        if (!f) return NULL;
        if (f->is_private && f->owner->decl != c->this_type->decl) {
            error_at(loc, "the field `%s` is private to `%s`", name, type_str(f->owner));
            return ce_error(loc);
        }
        if (reading && c == ctx && c->in_ctor && c->field_proxy && idx < c->nfield_proxy) {
            CVar *p = c->field_proxy[idx];
            if (p->da >= 0 && !(c->flow.assigned[p->da / 64] & (1ull << (p->da % 64))) && !c->flow.dead) {
                error_at(loc, "the field `%s` has no value yet at this point in the constructor", name);
                c->flow.assigned[p->da / 64] |= 1ull << (p->da % 64);
            }
        }
        if (c != ctx) ctor_this_used(ctx, loc);         // a lambda in a constructor takes the object with it
        CExpr *self = read_var(ctx, c->this_var, c, loc);
        return field_read(self, idx, f->type, loc);
    }
    return NULL;
}

static CExpr *check_ident(FnCtx *ctx, Expr *e, bool reading) {
    const char *name = e->name;
    Loc loc = e->loc;
    if (ctx->in_contract && ctx->result_var && strcmp(name, "result") == 0) {
        // `result == none || result > 0`: the test on the left makes the result a plain value on the right,
        // as for a variable. Nothing can change the result between the two, so this needs no further care.
        CVar *r = ctx->result_var;
        CExpr *x = ce_var(r, loc);
        for (Type *t = r->type; r->narrowed && t != r->narrowed && t->kind == TY_OPT; t = t->elem) {
            CExpr *g = ce_new(CE_OPT_GET, t->elem, loc);
            g->a = x;
            x = g;
        }
        return x;
    }
    FnCtx *owner = NULL;
    CVar *v = lookup_local(ctx, name, &owner);
    if (v) return read_var(ctx, v, owner, loc);
    CVar *h = lookup_hidden(ctx, name);
    if (h) {
        error_at(loc, "`%s` is named by a pattern test that is not known to be true here\nnote: a name from `x is P` can be used where the test has passed: after `&&`, in the body of the `if` or `while`, and after an `if` or `check` that leaves when the test fails; not after `||` or under `!`\nhelp: test it first, as in `if (x is P) { ... }`", name);
        note_at(h->loc, "`%s` is named here", name);
        return ce_new(CE_INT, t_error, loc);
    }
    CExpr *f = field_of_this(ctx, name, loc, reading);
    if (f) return f;
    Sym *s = mod_lookup(ctx->mod, name);
    if (s) {
        switch (s->kind) {
        case SYM_GLOBAL:
            return read_var(ctx, s->global, NULL, loc);
        case SYM_FUNC: {
            if (s->func->ntparams) {
                error_at(loc, "`%s` works for any type, so it cannot be used as a value directly\nhelp: wrap it in a lambda", name);
                return ce_error(loc);
            }
            Func *fn = func_instance(s->func, NULL, 0);
            for (int i = 0; i < fn->nparams; i++)
                if (fn->params[i]->is_ref) {
                    error_at(loc, "`%s` has a `ref` parameter and cannot be used as a value", name);
                    return ce_error(loc);
                }
            CExpr *r = ce_new(CE_FUNCREF, fn->ftype, loc);
            r->fn = fn;
            return r;
        }
        case SYM_MODULE:
            error_at(loc, "`%s` is a module, not a value\nhelp: use something from it, as in `%s.name`", name, name);
            return ce_error(loc);
        default: break;
        }
    }
    for (FnCtx *c = ctx; c; c = c->outer)
        if (c->this_type && find_method(c->this_type, name)) {
            error_at(loc, "`%s` is a method, not a value\nhelp: call it with `(...)`, or wrap it in a lambda to use it as a value", name);
            return ce_error(loc);
        }
    if (strcmp(name, "print") == 0 || strcmp(name, "len") == 0 || strcmp(name, "write") == 0)
        error_at(loc, "`%s` is built in and can only be called\nhelp: wrap it in a lambda to use it as a value", name);
    else {
        near_start(name);
        near_locals(ctx);
        near_syms(ctx->mod, 13, false);
        error_at(loc, "there is no variable or function named `%s` here%s%s", name, near_help(), given_note(ctx));
        note_nested_elsewhere(ctx, name);
    }
    return ce_error(loc);
}

// ---------------------------------------------------------------- places

// "a `Pos`", "an `Index`": a type named in a sentence.
const char *a_type(Type *t) {
    const char *s = type_str(t);
    return xfmt("%s `%s`", strchr("AEIOUaeiou", s[0]) && s[0] ? "an" : "a", s);
}

// ---------------------------------------------------------------- empty values (SPEC 4.5)

// A change made through `m[k]` puts the empty value of the map's value type at `k` first,
// when `k` is not there: 0, `false`, '\0', "", [], {}, `none`, and tuples, arrays and
// structs of those (a struct's own defaults where it has them). The value is worked out
// only for a missing key, after the place of the map has been found, so it may change
// nothing and call nothing: a written default that does is not used.

// A default value that is only made, never runs anything: literals, `fixed` globals, and the
// test that a value meets the condition of its type.
static bool plain_value(CExpr *e) {
    if (!e) return true;
    switch (e->kind) {
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_IFACE: case CE_CALL_CLOSURE: case CE_NEW: case CE_CLOSURE:
    case CE_INTR: case CE_STRBUILD: case CE_DOWNCAST:
        return false;
    case CE_VAR: return e->var->is_tmp || (e->var->is_global && e->var->is_fixed);
    case CE_BLOCK:
        if (e->index) return false;
        for (int i = 0; i < e->nstmts; i++) {
            CStmt *s = e->stmts[i];
            if (s->kind == CS_LET && plain_value(s->e)) continue;
            if (s->kind == CS_CHECK && s->stop == STOP_TYPE) continue;      // the condition of a type changes nothing (5.6)
            return false;
        }
        return plain_value(e->a);
    default:
        if (!plain_value(e->a) || !plain_value(e->b) || !plain_value(e->c)) return false;
        for (int i = 0; i < e->nargs; i++) if (!plain_value(e->args[i])) return false;
        return true;
    }
}

// What a condition comes to for a value known when compiling: a whole number (also `bool`
// and `char`), a decimal number, or the value itself (text, an empty collection, `none`, a
// tuple or struct written out). CV_UNKNOWN for anything this does not follow.
enum { CV_UNKNOWN, CV_INT, CV_FLOAT, CV_VALUE };
typedef struct { int k; int64_t i; double f; CExpr *v; } CVal;

static CVal cv_of(CExpr *v) {
    CVal r = { CV_UNKNOWN, 0, 0, NULL };
    if (!v) return r;
    switch (v->kind) {
    case CE_INT: case CE_BOOL: r.k = CV_INT; r.i = v->ival; return r;
    case CE_FLOAT: r.k = CV_FLOAT; r.f = v->fval; return r;
    case CE_STR: case CE_NONE: case CE_LIST: case CE_MAP: case CE_SET: case CE_TUPLE: case CE_STRUCT: case CE_ARRAY: case CE_OPT_WRAP:
        r.k = CV_VALUE; r.v = v; return r;
    default: return r;
    }
}

static CVal cond_eval(CExpr *e, CVar *param, CExpr *val) {
    CVal u = { CV_UNKNOWN, 0, 0, NULL }, r = u;
    if (!e) return u;
    switch (e->kind) {
    case CE_INT: case CE_BOOL: case CE_FLOAT: case CE_STR: case CE_NONE: return cv_of(e);
    case CE_VAR: return e->var == param ? cv_of(val) : u;
    case CE_FIELD: case CE_TUPLE_GET: {
        CVal b = cond_eval(e->a, param, val);
        if (b.k != CV_VALUE || (b.v->kind != CE_STRUCT && b.v->kind != CE_TUPLE) || e->index >= b.v->nargs) return u;
        return cv_of(b.v->args[e->index]);
    }
    case CE_INTR: {
        if (e->op != I_LEN || e->nargs != 1) return u;
        CVal b = cond_eval(e->args[0], param, val);
        if (b.k != CV_VALUE) return u;
        r.k = CV_INT;
        if (b.v->kind == CE_STR) r.i = b.v->slen;
        else if (b.v->kind == CE_ARRAY) r.i = b.v->type->alen;
        else if (b.v->kind == CE_LIST || b.v->kind == CE_MAP || b.v->kind == CE_SET) r.i = b.v->kind == CE_MAP ? b.v->nargs / 2 : b.v->nargs;
        else return u;
        return r;
    }
    case CE_OPT_HAS: {
        CVal b = cond_eval(e->a, param, val);
        if (b.k == CV_UNKNOWN) return u;
        r.k = CV_INT;
        r.i = !(b.k == CV_VALUE && b.v->kind == CE_NONE);
        return r;
    }
    case CE_NOT: {
        CVal a = cond_eval(e->a, param, val);
        if (a.k != CV_INT) return u;
        r.k = CV_INT; r.i = !a.i; return r;
    }
    case CE_AND: case CE_OR: {
        CVal a = cond_eval(e->a, param, val);
        if (a.k == CV_INT && (e->kind == CE_AND ? !a.i : a.i)) return a;
        CVal b = cond_eval(e->b, param, val);
        if (a.k != CV_INT || b.k != CV_INT) return u;
        r.k = CV_INT; r.i = b.i != 0; return r;
    }
    case CE_COND: {
        CVal c = cond_eval(e->a, param, val);
        if (c.k != CV_INT) return u;
        return cond_eval(c.i ? e->b : e->c, param, val);
    }
    case CE_UNOP: {
        CVal a = cond_eval(e->a, param, val);
        if (e->op == OP_NEG && a.k == CV_INT && a.i != INT64_MIN) { r.k = CV_INT; r.i = -a.i; return r; }
        if (e->op == OP_NEG && a.k == CV_FLOAT) { r.k = CV_FLOAT; r.f = -a.f; return r; }
        if (e->op == OP_BITNOT && a.k == CV_INT) { r.k = CV_INT; r.i = ~a.i; return r; }
        return u;
    }
    case CE_BINOP: {
        CVal a = cond_eval(e->a, param, val), b = cond_eval(e->b, param, val);
        if (a.k == CV_INT && b.k == CV_INT) {
            r.k = CV_INT;
            switch (e->op) {
            case OP_ADD: if (__builtin_add_overflow(a.i, b.i, &r.i)) return u; return r;
            case OP_SUB: if (__builtin_sub_overflow(a.i, b.i, &r.i)) return u; return r;
            case OP_MUL: if (__builtin_mul_overflow(a.i, b.i, &r.i)) return u; return r;
            case OP_DIV: if (b.i == 0 || (a.i == INT64_MIN && b.i == -1)) return u; r.i = a.i / b.i; return r;
            case OP_MOD: if (b.i == 0 || (a.i == INT64_MIN && b.i == -1)) return u; r.i = a.i % b.i; return r;
            case OP_BAND: r.i = a.i & b.i; return r;
            case OP_BOR: r.i = a.i | b.i; return r;
            case OP_BXOR: r.i = a.i ^ b.i; return r;
            default: return u;
            }
        }
        if ((a.k == CV_FLOAT || a.k == CV_INT) && (b.k == CV_FLOAT || b.k == CV_INT) && type_is_float(e->type)) {
            double x = a.k == CV_FLOAT ? a.f : (double)a.i, y = b.k == CV_FLOAT ? b.f : (double)b.i;
            r.k = CV_FLOAT;
            switch (e->op) {
            case OP_ADD: r.f = x + y; return r;
            case OP_SUB: r.f = x - y; return r;
            case OP_MUL: r.f = x * y; return r;
            case OP_DIV: r.f = x / y; return r;
            default: return u;
            }
        }
        return u;
    }
    case CE_CMP: {
        CVal a = cond_eval(e->a, param, val), b = cond_eval(e->b, param, val);
        int c;
        if (a.k == CV_INT && b.k == CV_INT) c = a.i < b.i ? -1 : a.i > b.i;
        else if ((a.k == CV_FLOAT || a.k == CV_INT) && (b.k == CV_FLOAT || b.k == CV_INT)) {
            double x = a.k == CV_FLOAT ? a.f : (double)a.i, y = b.k == CV_FLOAT ? b.f : (double)b.i;
            if (x != x || y != y) { r.k = CV_INT; r.i = e->op == OP_NE; return r; }
            c = x < y ? -1 : x > y;
        } else if (a.k == CV_VALUE && b.k == CV_VALUE && a.v->kind == CE_STR && b.v->kind == CE_STR) {
            int n = a.v->slen < b.v->slen ? a.v->slen : b.v->slen;
            c = memcmp(a.v->sval, b.v->sval, (size_t)n);
            if (!c) c = a.v->slen < b.v->slen ? -1 : a.v->slen > b.v->slen;
            c = c < 0 ? -1 : c > 0;
        } else return u;
        r.k = CV_INT;
        switch (e->op) {
        case OP_EQ: r.i = c == 0; return r;
        case OP_NE: r.i = c != 0; return r;
        case OP_LT: r.i = c < 0; return r;
        case OP_LE: r.i = c <= 0; return r;
        case OP_GT: r.i = c > 0; return r;
        case OP_GE: r.i = c >= 0; return r;
        default: return u;
        }
    }
    default:
        return u;
    }
}

// Does `v`, the empty value of the plain type under `t`, meet the condition of `t` and of
// every type with a condition that `t` is built on? 1 yes, 0 no, -1 cannot tell.
static int empty_meets(Type *t, CExpr *v) {
    for (Type *c = t; c && c->cdecl; c = c->base) {
        Func *f = c->cond_fn;
        if (!f) return -1;
        ensure_checked(f);
        if (!f->cond_expr || f->nparams != 1) return -1;
        CVal r = cond_eval(f->cond_expr, f->params[0], v);
        if (r.k != CV_INT) return -1;
        if (!r.i) return 0;
    }
    return 1;
}

// The empty value as it is written, for a message; NULL for one that is built of parts.
static const char *empty_text(CExpr *v) {
    switch (v->kind) {
    case CE_INT: return v->type->kind == TY_CHAR ? "`'\\0'`" : "`0`";
    case CE_BOOL: return "`false`";
    case CE_FLOAT: return "`0.0`";
    case CE_STR: return "`\"\"`";
    case CE_LIST: return "`[]`";
    case CE_MAP: case CE_SET: return "`{}`";
    case CE_NONE: return "`none`";
    default: return NULL;
    }
}

// The empty value of `t`, or NULL with *why saying why `t` has none.
static CExpr *empty_of(FnCtx *ctx, Type *t, Loc loc, const char **why, int depth) {
    if (depth > 40) { *why = xfmt("`%s` is nested too deeply to work out its empty value", type_str(t)); return NULL; }
    if (t->cdecl) {
        CExpr *v = empty_of(ctx, t->base, loc, why, depth + 1);
        if (!v) return NULL;
        CExpr *seen = v;
        while (seen->kind == CE_BLOCK) seen = seen->a;
        int ok = empty_meets(t, seen);
        const char *shown = empty_text(seen);
        const char *it = shown ? xfmt("the empty `%s`, %s,", type_str(type_strip(t)), shown) : xfmt("the empty `%s`", type_str(type_strip(t)));
        if (ok == 0) { *why = xfmt("`%s` is `%s where %s`, and %s does not meet that condition", type_str(t), type_str(t->base), t->cdecl->cond_text, it); return NULL; }
        if (ok < 0) { *why = xfmt("`%s` is `%s where %s`, and the compiler cannot work out whether %s meets that condition", type_str(t), type_str(t->base), t->cdecl->cond_text, it); return NULL; }
        CExpr *c = xalloc(sizeof *c);
        *c = *v;
        c->type = t;
        c->full = NULL;
        return c;
    }
    if (type_is_int(t) || t->kind == TY_CHAR) return ce_int(0, t, loc);
    if (type_is_float(t)) { CExpr *c = ce_new(CE_FLOAT, t, loc); c->fval = 0.0; return c; }
    switch (t->kind) {
    case TY_BOOL: { CExpr *c = ce_bool(false, loc); c->type = t; return c; }
    case TY_STRING: { CExpr *c = ce_str("", 0, loc); c->type = t; return c; }
    case TY_LIST: case TY_MAP: case TY_SET: return ce_new(t->kind == TY_LIST ? CE_LIST : t->kind == TY_MAP ? CE_MAP : CE_SET, t, loc);
    case TY_OPT: return ce_new(CE_NONE, t, loc);
    case TY_TUPLE: case TY_ARRAY: {
        bool arr = t->kind == TY_ARRAY;
        int n = arr ? 1 : t->nargs;
        CExpr *c = ce_new(arr ? CE_ARRAY : CE_TUPLE, t, loc);
        c->nargs = n;
        c->args = xalloc(sizeof(CExpr *) * (size_t)(n + 1));
        c->index = arr && t->alen > 1;          // one element, repeated to fill the array
        for (int i = 0; i < n; i++) {
            const char *w = NULL;
            c->args[i] = empty_of(ctx, arr ? t->elem : t->args[i], loc, &w, depth + 1);
            if (!c->args[i]) { *why = arr ? w : xfmt("part %d of `%s` has no empty value: %s", i, type_str(t), w); return NULL; }
        }
        return c;
    }
    case TY_STRUCT: {
        TypeInfo *ti = type_info(t);
        CExpr *c = ce_new(CE_STRUCT, t, loc);
        c->nargs = ti->nfields;
        c->args = xalloc(sizeof(CExpr *) * (size_t)(ti->nfields + 1));
        for (int i = 0; i < ti->nfields; i++) {
            Field *f = &ti->fields[i];
            if (f->decl && f->decl->def) {
                // the default written in the struct, worked out as for `T{...}`
                Module *save = ctx->mod;
                TBind *save_tb = ctx->tbinds;
                StmtVec *save_out = ctx->out, sv = {0};
                ctx->mod = f->owner->decl->module;
                ctx->tbinds = type_tbinds(f->owner, NULL);
                ctx->out = &sv;
                int errs = error_count;
                CExpr *v = check_expr_to(ctx, f->decl->def, f->type, xfmt("the default value of `%s`", f->name));
                ctx->mod = save;
                ctx->tbinds = save_tb;
                ctx->out = save_out;
                if (errs != error_count || v->type->kind == TY_ERROR) return ce_error(loc);
                if (sv.len) v = ce_block(sv, v, v->type, v->loc);
                if (!plain_value(v)) {
                    *why = xfmt("the default value of the field `%s` of `%s` runs code of the program (a call, or a new object), which is not done just to fill in a missing key", f->name, type_str(t));
                    return NULL;
                }
                c->args[i] = v;
                continue;
            }
            const char *w = NULL;
            c->args[i] = empty_of(ctx, f->type, loc, &w, depth + 1);
            if (!c->args[i]) { *why = xfmt("the field `%s` of `%s` has no default, and %s", f->name, type_str(t), w); return NULL; }
            if (c->args[i]->type->kind == TY_ERROR) return c->args[i];
        }
        return c;
    }
    case TY_PARAM: case TY_ERROR: return ce_error(loc);
    case TY_CLASS: *why = xfmt("`%s` is a class, which has no empty value: its objects are made only where the program makes them", type_str(t)); return NULL;
    case TY_INTERFACE: *why = xfmt("`%s` is an interface, which has no value of its own", type_str(t)); return NULL;
    case TY_ENUM: *why = xfmt("`%s` is an enum, and none of its cases is the empty one", type_str(t)); return NULL;
    case TY_FUNC: *why = xfmt("a function value (`%s`) has no empty value", type_str(t)); return NULL;
    case TY_STREAM: *why = xfmt("`%s` has no empty value: its values come from a generator", type_str(t)); return NULL;
    default: *why = xfmt("`%s` has no empty value", type_str(t)); return NULL;
    }
}

// `p`, a `m[k]` about to be changed: a missing key will get the empty value first. False,
// with an error, when the map's value type has none.
bool map_change(FnCtx *ctx, CExpr *p) {
    if (p->kind != CE_MAP_GET || p->empty) return true;
    Loc loc = p->loc;           // the `[` of `m[k]`
    Type *mt = p->a->type, *vt = p->type;
    const char *why = NULL;
    CExpr *v = empty_of(ctx, vt, p->loc, &why, 0);
    if (!v) {
        error_at(loc, "cannot change an entry of a `%s` through `[...]`: a key that is not in the map gets the empty `%s` first, and there is none\n"
                      "note: %s\n"
                      "help: give the entry a whole value with `=`, which needs no empty value: change a copy, as in `var v = m[k]; ...; m[k] = v;`, where reading `m[k]` stops if the key is missing",
                 type_str(mt), type_str(vt), why);
        return false;
    }
    if (v->type->kind == TY_ERROR) return false;
    p->empty = v;
    return true;
}

bool require_writable(FnCtx *ctx, CExpr *p, Loc loc, const char *what, bool direct) {
    // a value of a type with a condition is only ever replaced whole, and the new one is tested
    Type *nt = p->full ? p->full : p->type;
    if (!direct && nt && nt->cdecl && nt->kind != TY_ERROR) {
        error_at(loc, "cannot %s this: %s cannot be changed in place, only given a whole new value\nnote: `%s` is `%s where %s`, and the condition is tested on each whole new value\nhelp: work out the new value in a variable of type `%s`, then assign all of it",
                 what, a_type(nt), type_str(nt), type_str(nt->base), nt->cdecl->cond_text, type_str(type_strip(nt)));
        return false;
    }
    switch (p->kind) {
    case CE_VAR: {
        CVar *v = p->var;
        if (v->type && v->type->kind == TY_ERROR) return false;
        if (v->is_this) {
            if (!v->is_ref) { error_at(loc, "cannot %s `this`", what); return false; }
            if (v->fn != ctx->fn) {
                error_at(loc, "%s cannot change the struct it was created in; it has its own copy", ctx->fn->decl ? xfmt("`%s`", ctx->fn->name) : "a lambda");
                return false;
            }
            if (v->is_fixed) { error_at(loc, "cannot %s `this` here", what); return false; }
            ctx->fn->mutates_this = true;
            v->mutated = true;
            return true;
        }
        if (v->fn != ctx->fn && !v->is_global) { error_at(loc, "cannot %s `%s` from here", what, v->name); return false; }
        for (int i = 0; i < ctx->cap_inner.len; i++)
            if (ctx->cap_inner.data[i] == v && !v->is_ref) {
                if (ctx->is_task) error_at(loc, "cannot %s `%s` in a parallel task: it was narrowed or copied in from outside", what, v->name);
                else if (ctx->fn->decl)
                    error_at(loc, "cannot %s `%s` inside `%s`\nnote: a function declared in a block gets its own copy of the variables around it, as a lambda does, and cannot change them\nhelp: give back the new value, and assign it where `%s` is called",
                             what, v->name, ctx->fn->name, ctx->fn->name);
                else error_at(loc, "cannot %s `%s` inside a lambda\nnote: a lambda gets its own copy of the variables around it and cannot change them", what, v->name);
                return false;
            }
        if (v->locked) { error_at(loc, "cannot %s `%s` while a `for` loop is going through it", what, v->name); return false; }
        if (v->is_param && !v->is_ref) {
            error_at(loc, "cannot %s `%s`: a parameter is fixed\nhelp: copy it into a local variable, or declare the parameter `ref` to change the caller's variable", what, v->name);
            return false;
        }
        if (v->is_using) {
            error_at(loc, "cannot %s `%s` inside its `using` block\nnote: `using` closes the value it was given, so the name keeps that value to the end of the block", what, v->name);
            return false;
        }
        if (v->is_fixed && !(direct && v->da >= 0)) {
            error_at(loc, "cannot %s `%s`: it is fixed", what, v->name);
            note_at(v->loc, "`%s` is declared here, and keeps the first value it is given", v->name);
            return false;
        }
        if (v->is_tmp && !v->is_global && !v->alias) { /* compiler temporaries are private */ }
        if (!(direct && v->da >= 0)) v->mutated = true;
        else if (v->has_init) v->mutated = true;
        return true;
    }
    case CE_FIELD: {
        Type *bt = p->a->type;
        if (bt->kind != TY_STRUCT && bt->kind != TY_CLASS) return false;
        Field *f = &type_info(bt)->fields[p->index];
        if (bt->kind == TY_CLASS) {
            if (f->is_fixed) {
                bool in_own_ctor = ctx->in_ctor && direct && p->a->kind == CE_VAR && p->a->var == ctx->this_var;
                if (!in_own_ctor) { error_at(loc, "cannot %s the field `%s`: it is fixed", what, f->name); return false; }
            }
            return true;
        }
        if (f->is_fixed) { error_at(loc, "cannot %s the field `%s`: it is fixed", what, f->name); return false; }
        return require_writable(ctx, p->a, loc, what, false);
    }
    case CE_INDEX:
        if (p->a->type == t_string) { error_at(loc, "text cannot be changed in place\nhelp: build a new string instead"); return false; }
        return require_writable(ctx, p->a, loc, what, false);
    case CE_MAP_GET:
        // a change to a part of the entry: a missing key gets the empty value first (the whole
        // entry, `direct`, is given its value by `=` or the caller says what the change is)
        if (!require_writable(ctx, p->a, loc, what, false)) return false;
        return direct || map_change(ctx, p);
    case CE_TUPLE_GET: case CE_OPT_GET:
        return require_writable(ctx, p->a, loc, what, false);
    default: {
        // `m[k]` on a type that lists `Indexed` is what its `get` gave: a value, not a place in `m`
        CExpr *k = p->kind == CE_BLOCK && p->index == DEC_WRAP ? p->a : p;
        bool got = k && (k->kind == CE_CALL || k->kind == CE_CALL_VIRT) && k->use_note && k->fn && k->fn->decl && strcmp(k->fn->decl->name, "get") == 0;
        if (p->type->kind != TY_ERROR)
            error_at(loc, "cannot %s this: it is a temporary value, not a variable%s", what,
                     got ? "\nnote: `x[key]` here is the value that `get` gave, not a place inside `x`\nhelp: take the value out, change it, and store it back with `x[key] = ...`" : "");
        return false;
    }
    }
}

CExpr *field_access(FnCtx *ctx, CExpr *base, const char *name, Loc loc) {
    Type *bt = base->type;
    if (bt->kind == TY_ERROR) return ce_error(loc);
    if (bt->kind == TY_PY) return py_attr(base, name, loc);
    if (bt->kind == TY_STRUCT || bt->kind == TY_CLASS) {
        int idx;
        Field *f = find_field(bt, name, &idx);
        if (f) {
            if (f->is_private && !inside_type(ctx, f->owner)) {
                error_at(loc, "the field `%s` is private to `%s`", name, type_str(f->owner));
                return ce_error(loc);
            }
            return field_read(base, idx, f->type, loc);
        }
        if (find_method(bt, name)) {
            error_at(loc, "`%s` is a method of `%s`, not a field\nhelp: call it with `(...)`", name, type_str(bt));
            return ce_error(loc);
        }
        near_start(name);
        near_members(bt, 3);
        error_at(loc, "`%s` has no field named `%s`%s", type_str(bt), name, near_help());
        if (!type_is_or(bt)) note_at(bt->decl->loc, "`%s` is declared here", type_str(bt));
        return ce_error(loc);
    }
    if (bt->kind == TY_OPT && (bt->elem->kind == TY_STRUCT || bt->elem->kind == TY_CLASS)) {
        error_at(loc, "this `%s` may be `none`, so `.%s` cannot be used on it yet\nhelp: test it against `none` first, as in `if (x != none) { ... }`", type_str(bt), name);
        return ce_error(loc);
    }
    if (bt->kind == TY_INTERFACE) error_at(loc, "an interface has methods only; `%s` has no field `%s`", type_str(bt), name);
    else {
        near_start(name);
        error_at(loc, "%s`%s` has no field named `%s`%s", type_is_or(bt) ? "" : "a ", type_str(bt), name, member_help(bt, name));
    }
    return ce_error(loc);
}

static bool neg_literal(Expr *e, int64_t *k) {
    if (e->kind == E_UNARY && e->op == T_MINUS && e->a->kind == E_INT && e->a->ival <= (uint64_t)INT64_MAX && e->a->ival > 0) {
        *k = (int64_t)e->a->ival;
        return true;
    }
    return false;
}

static bool is_module_name(FnCtx *ctx, Expr *e) {
    if (e->kind != E_IDENT) return false;
    if (lookup_local(ctx, e->name, NULL)) return false;
    for (FnCtx *c = ctx; c; c = c->outer)
        if (c->this_type && find_field(c->this_type, e->name, NULL)) return false;
    Sym *s = mod_lookup(ctx->mod, e->name);
    return s && s->kind == SYM_MODULE;
}

CExpr *place_expr(FnCtx *ctx, Expr *e, bool final) {
    Loc loc = e->loc;
    switch (e->kind) {
    case E_IDENT: {
        if (final) {
            FnCtx *owner = NULL;
            CVar *v = lookup_local(ctx, e->name, &owner);
            if (v && owner == ctx && !(ctx->in_contract && ctx->result_var && strcmp(e->name, "result") == 0)) {
                v->used = true;
                if (v->alias) return ce_copy(v->alias);
                return ce_var(v, loc);
            }
            if (v && owner != ctx) {
                bool known = false;
                for (int i = 0; i < ctx->cap_outer.len; i++) if (ctx->cap_outer.data[i] == v) known = true;
                CVar *in_place = known ? NULL : task_capture(ctx, v, owner, loc);
                if (in_place) { v->used = true; return ce_var(in_place, loc); }      // a task giving an outer variable its value
                for (int i = 0; i < ctx->cap_outer.len; i++)
                    if (ctx->cap_outer.data[i] == v && ctx->cap_inner.data[i]->is_ref) return ce_var(ctx->cap_inner.data[i], loc);
            }
        }
        return check_ident(ctx, e, !final);
    }
    case E_FIELD: {
        bool py_name = e->op == 1 && program_uses_python && py_starts_in(ctx, e->a);      // m.T, np.ndarray: Python names may be capitalized
        if (!py_name && (e->op == 1 || e->a->kind == E_TYPENAME || is_module_name(ctx, e->a))) {
            // Enum.Case, module.name
            if (e->a->kind == E_IDENT && is_module_name(ctx, e->a) && e->op != 1) {
                Sym *ms = mod_lookup(ctx->mod, e->a->name);
                Sym *s = mod_lookup_own(ms->module, e->name);
                if (!s || s->imported || s->kind == SYM_MODULE) {
                    near_start(e->name);
                    near_syms(ms->module, 15, true);
                    error_at(loc, "the module `%s` has nothing named `%s`%s", e->a->name, e->name, near_help());
                    return ce_error(loc);
                }
                if (s->is_private) { error_at(loc, "`%s` is private to the module `%s`", e->name, e->a->name); return ce_error(loc); }
                if (s->kind == SYM_GLOBAL) return read_var(ctx, s->global, NULL, loc);
                if (s->kind == SYM_FUNC) {
                    if (s->func->ntparams) { error_at(loc, "`%s` works for any type, so it cannot be used as a value directly; wrap it in a lambda", e->name); return ce_error(loc); }
                    Func *fn = func_instance(s->func, NULL, 0);
                    CExpr *r = ce_new(CE_FUNCREF, fn->ftype, loc);
                    r->fn = fn;
                    return r;
                }
                error_at(loc, "`%s.%s` is a type, not a value", e->a->name, e->name);
                return ce_error(loc);
            }
            return check_typename(ctx, e, NULL);
        }
        CExpr *base;
        FnCtx *own = NULL;
        if (e->a->kind == E_THIS && (base = resolve_this(ctx, e->a->loc, &own)) != NULL) {
            // `this.field` reads or sets one field; it does not need the whole object (unless a lambda takes the object along)
            if (own != ctx) ctor_this_used(ctx, loc);
            if (own->this_type->kind == TY_INTERFACE) {
                error_at(loc, "`this.%s` cannot be used in a method that the interface `%s` gives%s", e->name, type_str(own->this_type), given_note(ctx));
                return ce_error(loc);
            }
        } else base = place_expr(ctx, e->a, false);
        if (base->type->kind == TY_ERROR) return base;
        CExpr *f = field_access(ctx, base, e->name, loc);
        // inside a constructor, a field of `this` must have a value before it is read
        if (!final && f->kind == CE_FIELD && ctx->in_ctor && ctx->field_proxy && base->kind == CE_VAR && base->var == ctx->this_var && f->index < ctx->nfield_proxy) {
            CVar *p = ctx->field_proxy[f->index];
            if (p->da >= 0 && !(ctx->flow.assigned[p->da / 64] & (1ull << (p->da % 64))) && !ctx->flow.dead) {
                error_at(loc, "the field `%s` has no value yet at this point in the constructor", e->name);
                ctx->flow.assigned[p->da / 64] |= 1ull << (p->da % 64);
            }
        }
        return f;
    }
    case E_TUPLE_FIELD: {
        CExpr *base = place_expr(ctx, e->a, false);
        if (base->type->kind == TY_ERROR) return base;
        if (base->type->kind != TY_TUPLE) { error_at(loc, "`.%llu` picks a part of a tuple, but this is `%s`", (unsigned long long)e->ival, type_str(base->type)); return ce_error(loc); }
        if (e->ival >= (uint64_t)base->type->nargs) { error_at(loc, "this tuple has %d parts, so there is no `.%llu`", base->type->nargs, (unsigned long long)e->ival); return ce_error(loc); }
        CExpr *g = ce_new(CE_TUPLE_GET, base->type->args[e->ival], loc);
        g->a = base;
        g->index = (int)e->ival;
        return g;
    }
    case E_INDEX: {
        CExpr *base = place_expr(ctx, e->a, false);
        Type *bt = base->type;
        if (bt->kind == TY_ERROR) { check_expr(ctx, e->b, NULL); return base; }
        if (bt->kind == TY_PY) {
            CExpr *k = check_expr(ctx, e->b, NULL);
            CExpr *pk = k->type->kind == TY_ERROR ? k : py_from(ctx, k, e->b->loc);
            if (!pk) { error_at(e->b->loc, "a `%s` cannot be handed to Python as a key", type_str(k->type)); return ce_error(loc); }
            if (pk->type->kind == TY_ERROR) return pk;
            return ce_intr(I_PY_GETITEM, t_py, loc, 2, base, pk);
        }
        if (bt->kind == TY_ARRAY) {
            // the length is part of the type: an index known when compiling is settled here
            int64_t k;
            CExpr *i = neg_literal(e->b, &k) ? ce_int(bt->alen - k, t_int, e->b->loc) : check_expr_to(ctx, e->b, t_int, "an index");
            if (i->type->kind == TY_ERROR) return i;
            if (core_const_int(i, &k)) {
                if (k < 0 || k >= bt->alen) {
                    if (neg_literal(e->b, &k)) error_at(e->b->loc, "index -%lld is out of range for `%s`\nnote: `-1` is its last element and `-%lld` its first", (long long)k, type_str(bt), (long long)bt->alen);
                    else error_at(e->b->loc, "index %lld is out of range for `%s`\nnote: its elements are numbered 0 to %lld", (long long)k, type_str(bt), (long long)bt->alen - 1);
                    return ce_error(loc);
                }
                return ce_index(base, ce_int(k, t_int, e->b->loc), bt->elem, false, loc);
            }
            return ce_index(base, i, bt->elem, true, loc);
        }
        if (bt->kind == TY_LIST || bt->kind == TY_STRING) {
            Type *et = bt->kind == TY_LIST ? bt->elem : t_byte;
            int64_t k;
            if (neg_literal(e->b, &k)) {
                CExpr *ix = ce_index(base, ce_int(k, t_int, loc), et, true, loc);
                ix->index2 = 1;       // counted from the end
                return ix;
            }
            CExpr *i = check_expr_to(ctx, e->b, t_int, "an index");
            return ce_index(base, i, et, true, loc);
        }
        if (bt->kind == TY_MAP) {
            CExpr *k = check_expr_to(ctx, e->b, bt->elem, "the key");
            CExpr *g = ce_new(CE_MAP_GET, bt->val, loc);
            g->a = base;
            g->b = k;
            g->checked = true;
            return g;
        }
        if (type_provides(bt, BI_INDEXED)) {
            // `m[k]` is `m.get(k)`
            Func *g = bi_func(bt, BI_INDEXED, false);
            if (!g) { check_expr(ctx, e->b, NULL); return ce_error(loc); }
            CExpr *k = check_expr_to(ctx, e->b, g->params[0]->type, xfmt("the index of a `%s`", type_str(bt)));
            if (k->type->kind == TY_ERROR) return k;
            return call_method_values(ctx, base, "get", &k, 1, loc);
        }
        check_expr(ctx, e->b, NULL);
        if (type_is_user(bt)) {
            if (!bi_broken(bt, BI_INDEXED)) error_at(loc, "a `%s` cannot be indexed%s", type_str(bt), bi_hint(bt, BI_INDEXED, "`[ ]`"));
            return ce_error(loc);
        }
        if (bt->kind == TY_OPT) error_at(loc, "this `%s` may be `none`, so it cannot be indexed yet\nhelp: test it against `none` first, as in `if (x != none) { ... }`", type_str(bt));
        else if (bt->kind == TY_SET) error_at(loc, "a set has no positions, so it cannot be indexed\nhelp: use `x in s` to test whether a value is in it");
        else if (bt->kind == TY_TUPLE) error_at(loc, "a tuple is not indexed with `[...]`\nhelp: use `.0`, `.1`, ... to pick a part of a tuple");
        else error_at(loc, "a `%s` cannot be indexed", type_str(bt));
        return ce_error(loc);
    }
    default:
        return check_expr(ctx, e, NULL);
    }
}

CExpr *check_place(FnCtx *ctx, Expr *e, bool for_write, const char *what) {
    CExpr *p = place_expr(ctx, e, for_write);
    if (p->type->kind == TY_ERROR) return p;
    if (for_write && p->kind == CE_INTR && p->op == I_WEAK_GET) p = p->args[0];      // assigning to a `weak` field: the cell is what is stored
    if (for_write && !require_writable(ctx, p, e->loc, what, true)) return ce_error(e->loc);
    return p;
}

// ---------------------------------------------------------------- operators

static bool fold_int(int op, int64_t a, int64_t b, int64_t *out, bool *err) {
    *err = false;
    switch (op) {
    case OP_ADD: if (__builtin_add_overflow(a, b, out)) *err = true; return true;
    case OP_SUB: if (__builtin_sub_overflow(a, b, out)) *err = true; return true;
    case OP_MUL: if (__builtin_mul_overflow(a, b, out)) *err = true; return true;
    default: return false;
    }
}

static CExpr *adapt_literal(FnCtx *ctx, CExpr *e, Type *other) {
    if (e->kind == CE_INT && type_is_int(e->type) && type_is_number(other) && e->type != other) {
        CExpr *c = try_coerce(ctx, e, other);
        if (c) return c;
    }
    if (e->kind == CE_FLOAT && type_is_float(other) && e->type != other) {
        CExpr *c = try_coerce(ctx, e, other);
        if (c) return c;
    }
    if (other->kind == TY_ARRAY && e->type->kind == TY_LIST) {
        // a list written out next to an array is an array of that type, if it has the length
        CExpr *c = try_coerce(ctx, e, other);
        if (c) return c;
    }
    return e;
}

static const char *op_text(int tok) { return tok_name((Tok)tok); }

CExpr *show_expr(FnCtx *ctx, CExpr *e, Loc loc) {
    if (e->type == t_string || e->type->kind == TY_ERROR) return e;
    if (type_provides(e->type, BI_PRINTABLE)) {
        // the text the type gives itself
        if (e->kind == CE_VAR && e->var->is_this && ctx->fn && ctx->fn->is_method && ctx->fn->decl && strcmp(ctx->fn->decl->name, "to_text") == 0 &&
            bi_func(e->type, BI_PRINTABLE, false) == ctx->fn) {
            error_at(loc, "`to_text` cannot turn its own value into text: that would call `to_text` again, without end\nhelp: build the text from the parts of the value");
            return ce_error(loc);
        }
        return call_method_values(ctx, e, "to_text", NULL, 0, loc);
    }
    CExpr *s = ce_new(CE_STRBUILD, t_string, loc);
    s->nargs = 1;
    s->args = xalloc(sizeof(CExpr *));
    s->args[0] = e;
    s->fmts = xalloc(sizeof(char *));
    return s;
}

static CExpr *equality(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc) {
    bool ne = tok == T_NE;
    // comparisons with none
    if (l->kind == CE_NONE || r->kind == CE_NONE) {
        CExpr *x = l->kind == CE_NONE ? r : l;
        if (x->kind == CE_NONE) return ce_bool(!ne, loc);
        if (x->type->kind != TY_OPT) {
            // a plain T is never none
            if (is_pure(x)) return ce_bool(ne, loc);
            StmtVec sv = {0};
            vec_push(sv, cs_expr(x));
            return ce_block(sv, ce_bool(ne, loc), t_bool, loc);
        }
        CExpr *h = ce_new(CE_OPT_HAS, t_bool, loc);
        h->a = x;
        return ne ? h : ce_not(h);
    }
    l = adapt_literal(ctx, l, r->type);
    r = adapt_literal(ctx, r, l->type);
    Type *u = unify_types(l->type, r->type);
    if (!u) {
        error_at(loc, "cannot compare `%s` with `%s`\nnote: only two values of the same type can be compared", type_str(l->type), type_str(r->type));
        return ce_bool(false, loc);
    }
    if (u->kind == TY_EMPTY_LIST || u->kind == TY_EMPTY_BRACES) return ce_bool(!ne, loc);
    l = coerce(ctx, l, u, loc, NULL);
    r = coerce(ctx, r, u, loc, NULL);
    return ce_cmp(ne ? OP_NE : OP_EQ, l, r, loc);
}

// The two operands of an operator are about to be handed on in the other order (`a > b` is
// `b.less(a)`). They are still worked out in the order they are written.
static void in_written_order(FnCtx *ctx, CExpr **l, CExpr **r, StmtVec *sv) {
    if (is_pure(*l) && is_pure(*r)) return;
    StmtVec *save = ctx->out;
    ctx->out = sv;
    *l = to_tmp(ctx, *l);
    *r = to_tmp(ctx, *r);
    ctx->out = save;
}

Type *user_operand_type(Type *lt, int tok) {
    int bi = bi_of_operator(tok);
    Func *f = bi >= 0 ? bi_func(lt, bi, false) : NULL;
    return f ? f->params[0]->type : NULL;
}

// `base[key]` on the left of an assignment, where `base` is of a user's type that provides
// `Indexed`: gives the receiver and the key, both checked. Otherwise `*rest` is the target to
// check in the usual way (its base, if it was looked at here, is not checked a second time).
bool user_index_target(FnCtx *ctx, Expr *target, CExpr **recv, CExpr **key, Expr **rest) {
    *rest = target;
    if (target->kind != E_INDEX) return false;
    CExpr *base = place_expr(ctx, target->a, false);
    Func *g = bi_func(base->type, BI_INDEXED, false);
    if (!g) {
        Expr *done = xalloc(sizeof *done), *again = xalloc(sizeof *again);
        done->kind = E_CORE;
        done->loc = target->a->loc;
        done->core = base;
        *again = *target;
        again->a = done;
        *rest = again;
        return false;
    }
    *recv = base;
    *key = check_expr_to(ctx, target->b, g->params[0]->type, xfmt("the index of a `%s`", type_str(base->type)));
    return true;
}

static CExpr *ordering(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc) {
    l = adapt_literal(ctx, l, r->type);
    r = adapt_literal(ctx, r, l->type);
    Type *u = unify_types(l->type, r->type);
    if (u && type_provides(u, BI_ORDERED)) {
        // all four come from `less`: a < b is a.less(b), a > b is b.less(a), a <= b is !b.less(a), a >= b is !a.less(b)
        l = coerce(ctx, l, u, loc, NULL);
        r = coerce(ctx, r, u, loc, NULL);
        bool swap = tok == T_GT || tok == T_LE, neg = tok == T_LE || tok == T_GE;
        StmtVec sv = {0};
        if (swap) in_written_order(ctx, &l, &r, &sv);
        CExpr *c = call_method_values(ctx, swap ? r : l, "less", swap ? &l : &r, 1, loc);
        if (c->type->kind == TY_ERROR) return ce_bool(false, loc);
        if (neg) c = ce_not(c);
        return sv.len ? ce_block(sv, c, t_bool, loc) : c;
    }
    if (!u || !type_is_ordered(u) || u->kind == TY_PARAM) {
        if (l->type->kind != TY_ERROR && r->type->kind != TY_ERROR) {
            if (u && bi_broken(u, BI_ORDERED)) {}
            else if (u) error_at(loc, "`%s` cannot be used on `%s`: it has no order%s", op_text(tok), type_str(u), bi_hint(u, BI_ORDERED, "`<`, `>`, `<=` and `>=`"));
            else error_at(loc, "cannot compare `%s` with `%s`\nnote: only two values of the same type can be compared", type_str(l->type), type_str(r->type));
        }
        return ce_bool(false, loc);
    }
    l = coerce(ctx, l, u, loc, NULL);
    r = coerce(ctx, r, u, loc, NULL);
    int op = tok == T_LT ? OP_LT : tok == T_LE ? OP_LE : tok == T_GT ? OP_GT : OP_GE;
    return ce_cmp(op, l, r, loc);
}

static CExpr *membership(FnCtx *ctx, CExpr *l, CExpr *r, Loc loc) {
    Type *rt = r->type;
    switch (rt->kind) {
    case TY_LIST: return ce_intr(I_LIST_CONTAINS, t_bool, loc, 2, r, coerce(ctx, l, rt->elem, loc, "the value before `in`"));
    case TY_ARRAY: return ce_intr(I_LIST_CONTAINS, t_bool, loc, 2, array_to_list(ctx, r, loc), coerce(ctx, l, rt->elem, loc, "the value before `in`"));
    case TY_SET: case TY_MAP: return ce_intr(I_MAP_HAS, t_bool, loc, 2, r, coerce(ctx, l, rt->elem, loc, "the value before `in`"));
    case TY_STRING:
        if (l->type == t_char) l = ce_intr(I_STR_FROM_CHAR, t_string, loc, 1, l);
        return ce_intr(I_STR_CONTAINS, t_bool, loc, 2, r, coerce(ctx, l, t_string, loc, "the value before `in`"));
    case TY_RANGE: return ce_intr(I_RANGE_HAS, t_bool, loc, 2, r, coerce(ctx, l, t_int, loc, "the value before `in`"));
    case TY_EMPTY_LIST: case TY_EMPTY_BRACES: return ce_bool(false, loc);
    case TY_ERROR: return ce_bool(false, loc);
    default:
        if (type_provides(rt, BI_CONTAINER)) {
            // `x in c` is `c.contains(x)`
            Func *f = bi_func(rt, BI_CONTAINER, false);
            if (!f) return ce_bool(false, loc);
            l = coerce(ctx, l, f->params[0]->type, loc, "the value before `in`");
            if (l->type->kind == TY_ERROR) return ce_bool(false, loc);
            StmtVec sv = {0};
            in_written_order(ctx, &l, &r, &sv);
            CExpr *c = call_method_values(ctx, r, "contains", &l, 1, loc);
            if (c->type->kind == TY_ERROR) return ce_bool(false, loc);
            return sv.len ? ce_block(sv, c, t_bool, loc) : c;
        }
        if (!bi_broken(rt, BI_CONTAINER))
            error_at(loc, "`in` needs a list, set, map, string or range on its right, but this is `%s`%s", type_str(rt), bi_hint(rt, BI_CONTAINER, "`in`"));
        return ce_bool(false, loc);
    }
}

CExpr *binary_values(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc) {
    l = strip_cond(l);          // an operator works on the type a condition is on, and gives that type
    r = strip_cond(r);
    if (l->type->kind == TY_ERROR || r->type->kind == TY_ERROR) return ce_error(loc);
    if (l->type->kind == TY_PY || r->type->kind == TY_PY) return py_binary(ctx, tok, l, r, loc);
    switch (tok) {
    case T_EQ: case T_NE: return equality(ctx, tok, l, r, loc);
    case T_LT: case T_LE: case T_GT: case T_GE: return ordering(ctx, tok, l, r, loc);
    case K_IN: return membership(ctx, l, r, loc);
    default: break;
    }
    Type *lt = l->type, *rt = r->type;
    int bi = bi_of_operator(tok);
    if (bi >= 0 && type_provides(lt, bi)) {
        // `a + b` is `a.add(b)`: the left side decides, and the right side is what its method takes
        Func *f = bi_func(lt, bi, false);
        if (!f) return ce_error(loc);
        CExpr *arg = try_coerce(ctx, r, f->params[0]->type);
        if (!arg) {
            error_at(loc, "`%s` on a `%s` needs `%s` on its right, but this is `%s`\nnote: `%s` on a `%s` is its method `%s`", op_text(tok), type_str(lt),
                     type_str(f->params[0]->type), type_str(rt), op_text(tok), type_str(lt), bi_method(bi));
            if (f->decl) note_at(f->decl->loc, "`%s` is declared here", bi_method(bi));
            return ce_error(loc);
        }
        return call_method_values(ctx, l, bi_method(bi), &arg, 1, loc);
    }
    if (bi >= 0 && lt->kind == TY_OPT && type_provides(lt->elem, bi)) {
        error_at(loc, "`%s` cannot be used on a value that may be `none`\nnote: the left side is `%s`: a `%s`, or `none`\nhelp: test it against `none` first, as in `if (x != none) { ... }`",
                 op_text(tok), type_str(lt), type_str(lt->elem));
        return ce_error(loc);
    }
    if (bi >= 0 && (type_is_user(lt) || type_is_user(rt)) && !(tok == T_PLUS && (lt == t_string || rt == t_string))) {
        if (bi_broken(lt, bi)) return ce_error(loc);
        Func *rf = bi_func(rt, bi, false);
        const char *more = bi_hint(lt, bi, xfmt("`%s`", op_text(tok)));
        if (rf && !type_is_user(lt))
            more = xfmt("\nnote: the left side decides what `%s` does, and a `%s` has no `%s` for a `%s`%s", op_text(tok), type_str(lt), op_text(tok), type_str(rt),
                        try_coerce(ctx, l, rf->params[0]->type) ? xfmt("\nhelp: put the `%s` first", type_str(rt)) : "");
        error_at(loc, "`%s` cannot be used on `%s` and `%s`%s", op_text(tok), type_str(lt), type_str(rt), more);
        return ce_error(loc);
    }
    if (tok == T_PLUS) {
        if (lt == t_string && rt == t_string) return ce_intr(I_STR_CONCAT, t_string, loc, 2, l, r);
        if (lt == t_string || rt == t_string) {
            error_at(loc, "`+` joins two strings, but the other side is `%s`\nhelp: put the value in the text, as in `\"total: {value}\"`, or convert it with `string(value)`", type_str(lt == t_string ? rt : lt));
            return ce_error(loc);
        }
        if ((lt->kind == TY_LIST || lt->kind == TY_EMPTY_LIST) && (rt->kind == TY_LIST || rt->kind == TY_EMPTY_LIST)) {
            Type *u = unify_types(lt, rt);
            if (!u) { error_at(loc, "cannot join a `%s` and a `%s`", type_str(lt), type_str(rt)); return ce_error(loc); }
            if (u->kind == TY_EMPTY_LIST) return l;
            CExpr *cr = coerce(ctx, r, u, loc, NULL);
            CExpr *cl = coerce(ctx, l, u, loc, NULL);
            return ce_intr(I_LIST_CONCAT, u, loc, 2, cl, cr);
        }
    }
    if (tok == T_STAR && lt->kind == TY_LIST && type_is_int(rt))
        return ce_intr(I_LIST_REPEAT, lt, loc, 2, l, coerce(ctx, r, t_int, loc, "the repeat count"));
    if (tok == T_STAR && lt == t_string && type_is_int(rt) && prelude_func("string_repeat"))
        return text_repeat(ctx, l, coerce(ctx, r, t_int, loc, "the repeat count"), loc);     // the same as l.repeat(r)
    if (tok == T_STAR && rt == t_string && type_is_int(lt)) {
        error_at(loc, "text is repeated by writing it first, then the count\nhelp: write it the other way round, as in `\"ab\" * 3`");
        return ce_error(loc);
    }
    if (tok == T_SHL || tok == T_SHR) {
        if (!type_is_int(lt) || !type_is_int(rt)) {
            error_at(loc, "`%s` works on whole numbers, not `%s` and `%s`", op_text(tok), type_str(lt), type_str(rt));
            return ce_error(loc);
        }
        CExpr *amt = try_coerce(ctx, r, t_int);
        if (!amt) { CExpr *c = ce_new(CE_CONV, t_int, loc); c->a = r; amt = c; }
        CExpr *e = ce_bin(tok == T_SHL ? OP_SHL : OP_SHR, l, amt, lt, loc);
        return e;
    }
    bool wrapping = tok == T_PLUSW || tok == T_MINUSW || tok == T_STARW;
    bool bitop = tok == T_AMP || tok == T_PIPE || tok == T_CARET;
    if (!type_is_number(lt) || !type_is_number(rt)) {
        Type *opt = lt->kind == TY_OPT && type_is_number(lt->elem) ? lt : rt->kind == TY_OPT && type_is_number(rt->elem) ? rt : NULL;
        if (opt)
            error_at(loc, "`%s` cannot be used on a value that may be `none`\nnote: the %s side is `%s`: a number, or `none`\nhelp: test it against `none` first, or give a fallback, as in `(x ?? 0)`",
                     op_text(tok), opt == lt ? "left" : "right", type_str(opt));
        else error_at(loc, "`%s` cannot be used on `%s` and `%s`\nnote: it works on two numbers of the same kind", op_text(tok), type_str(lt), type_str(rt));
        return ce_error(loc);
    }
    l = adapt_literal(ctx, l, rt);
    r = adapt_literal(ctx, r, l->type);
    Type *u = unify_types(l->type, r->type);
    if (!u) {
        error_at(loc, "`%s` needs both sides to be the same kind of number, but they are `%s` and `%s`\nhelp: convert one, as in `%s(...)`",
                 op_text(tok), type_str(lt), type_str(rt), type_str(lt));
        return ce_error(loc);
    }
    if ((wrapping || bitop) && !type_is_int(u)) {
        error_at(loc, "`%s` works on whole numbers only", op_text(tok));
        return ce_error(loc);
    }
    l = coerce(ctx, l, u, loc, NULL);
    r = coerce(ctx, r, u, loc, NULL);
    int op;
    switch (tok) {
    case T_PLUS: case T_PLUSW: op = OP_ADD; break;
    case T_MINUS: case T_MINUSW: op = OP_SUB; break;
    case T_STAR: case T_STARW: op = OP_MUL; break;
    case T_SLASH: op = OP_DIV; break;
    case T_PERCENT: op = OP_MOD; break;
    case T_AMP: op = OP_BAND; break;
    case T_PIPE: op = OP_BOR; break;
    case T_CARET: op = OP_BXOR; break;
    default: error_at(loc, "unexpected operator"); return ce_error(loc);
    }
    // two literals: work it out now
    if (l->kind == CE_INT && r->kind == CE_INT && u == t_int && !wrapping) {
        int64_t v;
        bool err;
        if (fold_int(op, l->ival, r->ival, &v, &err)) {
            if (err) { error_at(loc, "this calculation overflows `int`"); return ce_error(loc); }
            return ce_int(v, u, loc);
        }
        if ((op == OP_DIV || op == OP_MOD) && r->ival == 0) { error_at(loc, "division by zero"); return ce_error(loc); }
        if ((op == OP_DIV || op == OP_MOD) && !(l->ival == INT64_MIN && r->ival == -1))
            return ce_int(op == OP_DIV ? l->ival / r->ival : l->ival % r->ival, u, loc);
    }
    if (l->kind == CE_FLOAT && r->kind == CE_FLOAT && u == t_float && op <= OP_DIV) {
        CExpr *f = ce_new(CE_FLOAT, u, loc);
        f->fval = op == OP_ADD ? l->fval + r->fval : op == OP_SUB ? l->fval - r->fval : op == OP_MUL ? l->fval * r->fval : l->fval / r->fval;
        return f;
    }
    CExpr *e = ce_bin(op, l, r, u, loc);
    e->wrapping = wrapping;
    if (wrapping || bitop) e->checked = false;
    return e;
}

static CExpr *check_binary(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    if (e->op == T_ANDAND || e->op == T_OROR) {
        CExpr *l = check_cond(ctx, e->a, e->op == T_ANDAND ? "the left side of `&&`" : "the left side of `||`");
        int mark = ctx->narrows.len;
        narrow_from_cond(ctx, e->a, e->op == T_ANDAND);
        CExpr *r = check_cond(ctx, e->b, e->op == T_ANDAND ? "the right side of `&&`" : "the right side of `||`");
        pop_narrows(ctx, mark);
        CExpr *c = ce_new(e->op == T_ANDAND ? CE_AND : CE_OR, t_bool, loc);
        c->a = l;
        c->b = r;
        return c;
    }
    if (e->op == T_QQ) {
        CExpr *l = check_expr(ctx, e->a, expected && expected->kind != TY_OPT ? type_opt(expected) : expected);
        if (l->type->kind == TY_ERROR) { check_expr(ctx, e->b, NULL); return l; }
        if (l->type->kind == TY_NONE) return check_expr(ctx, e->b, expected);
        if (l->type->kind != TY_OPT) {
            error_at(loc, "`??` gives a fallback for a value that may be `none`, but the left side is a plain `%s`\nhelp: a plain value is never `none`, so the fallback can be removed", type_str(l->type));
            check_expr(ctx, e->b, NULL);
            return ce_error(loc);
        }
        Type *T = l->type->elem;
        StmtVec sv = {0};
        StmtVec *save = ctx->out;
        ctx->out = &sv;
        CExpr *t = to_tmp(ctx, l);
        ctx->out = save;
        CExpr *r = check_expr(ctx, e->b, T);
        CExpr *has = ce_new(CE_OPT_HAS, t_bool, loc);
        has->a = t;
        CExpr *c = ce_new(CE_COND, NULL, loc);
        c->a = has;
        if (r->type == l->type || r->type->kind == TY_NONE) {
            // fallback may itself be none: the result may be none too
            c->b = ce_copy(t);
            c->c = coerce(ctx, r, l->type, e->b->loc, "the fallback after `??`");
            c->type = l->type;
        } else {
            CExpr *g = ce_new(CE_OPT_GET, T, loc);
            g->a = ce_copy(t);
            c->b = g;
            c->c = coerce(ctx, r, T, e->b->loc, "the fallback after `??`");
            c->type = T;
        }
        return ce_block(sv, c, c->type, loc);
    }
    // (in `[...] * n`, the list that is repeated holds what the result is expected to hold)
    bool repeat = e->op == T_STAR && e->a->kind == E_LIST && expected && (expected->kind == TY_LIST || expected->kind == TY_ARRAY);
    CExpr *l = check_expr(ctx, e->a, repeat ? expected : NULL);
    Type *want = NULL;
    if (e->op == K_IN) want = NULL;
    else if (l->type->kind == TY_OPT || l->type->kind == TY_LIST || l->type->kind == TY_ENUM || l->type->kind == TY_STRUCT ||
             l->type->kind == TY_MAP || l->type->kind == TY_SET || l->type->kind == TY_TUPLE || l->type->kind == TY_CLASS)
        want = (e->op == T_STAR) ? NULL : l->type;
    if (user_operand_type(l->type, e->op)) want = user_operand_type(l->type, e->op);
    CExpr *r = check_expr(ctx, e->b, want);
    if (e->op == T_EQ || e->op == T_NE) {
        // let an enum case or empty literal on the left take its type from the right
        if ((l->type->kind == TY_EMPTY_LIST || l->type->kind == TY_EMPTY_BRACES) && r->type->kind != TY_ERROR) {
            CExpr *c = try_coerce(ctx, l, r->type);
            if (c) l = c;
        }
    }
    return binary_values(ctx, e->op, l, r, loc);
}

static CExpr *check_unary(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    if (e->op == T_MINUS && e->a->kind == E_INT) {
        uint64_t m = e->a->ival;
        if (m > (uint64_t)INT64_MAX + 1) { error_at(loc, "this number is too small for `int`"); return ce_error(loc); }
        return ce_int((int64_t)(0 - m), t_int, loc);
    }
    if (e->op == T_BANG) return ce_not(check_cond(ctx, e->a, "the operand of `!`"));
    CExpr *a = check_expr(ctx, e->a, expected && type_is_number(expected) ? expected : NULL);
    if (a->type->kind == TY_ERROR) return a;
    if (e->op == T_MINUS) {
        if (type_provides(a->type, BI_NEG)) return call_method_values(ctx, a, "neg", NULL, 0, loc);     // `-a` is `a.neg()`
        if (!type_is_number(a->type)) {
            if (!bi_broken(a->type, BI_NEG)) error_at(loc, "`-` needs a number, but this is `%s`%s", type_str(a->type), bi_hint(a->type, BI_NEG, "`-` in front of a value"));
            return ce_error(loc);
        }
        if (a->kind == CE_FLOAT) { CExpr *f = ce_new(CE_FLOAT, a->type, loc); f->fval = -a->fval; return f; }
        if (type_is_int(a->type) && !type_is_signed(a->type)) { error_at(loc, "`-` cannot be used on `%s`, which has no negative values", type_str(a->type)); return ce_error(loc); }
        CExpr *u = ce_new(CE_UNOP, a->type, loc);
        u->op = OP_NEG;
        u->a = a;
        u->checked = type_is_int(a->type);
        return u;
    }
    if (!type_is_int(a->type)) { error_at(loc, "`~` needs a whole number, but this is `%s`", type_str(a->type)); return ce_error(loc); }
    CExpr *u = ce_new(CE_UNOP, a->type, loc);
    u->op = OP_BITNOT;
    u->a = a;
    return u;
}

static CExpr *check_chain(FnCtx *ctx, Expr *e) {
    // a < b < c: each operand is worked out once, and later ones only if needed
    Loc loc = e->loc;
    int n = e->nitems;
    CExpr *result = NULL;
    StmtVec outer = {0};
    StmtVec *save = ctx->out;
    ctx->out = &outer;
    CExpr *prev = to_tmp(ctx, check_expr(ctx, e->items[0], NULL));
    ctx->out = save;
    // built from the inside out
    CExpr **cmps = xalloc(sizeof(CExpr *) * (size_t)n);
    StmtVec *blocks = xalloc(sizeof(StmtVec) * (size_t)n);
    for (int i = 1; i < n; i++) {
        ctx->out = &blocks[i];
        CExpr *cur = check_expr(ctx, e->items[i], NULL);
        if (i + 1 < n) cur = to_tmp(ctx, cur);
        ctx->out = save;
        cmps[i] = binary_values(ctx, e->ops[i - 1], ce_copy(prev), cur, loc);
        prev = cur;
    }
    for (int i = n - 1; i >= 1; i--) {
        CExpr *c = result ? ce_and(cmps[i], result) : cmps[i];
        if (blocks[i].len) c = ce_block(blocks[i], c, t_bool, loc);
        result = c;
    }
    if (outer.len) result = ce_block(outer, result, t_bool, loc);
    return result;
}

// ---------------------------------------------------------------- literals

static bool fmt_ok(const char *f, Type *t, Loc loc) {
    const char *p = f;
    while (*p >= '0' && *p <= '9') p++;
    bool has_prec = false, has_x = false;
    if (*p == '.') {
        p++;
        if (!(*p >= '0' && *p <= '9')) { error_at(loc, "the format `%s` needs digits after `.`", f); return false; }
        while (*p >= '0' && *p <= '9') p++;
        has_prec = true;
    }
    if (*p == 'x') { p++; has_x = true; }
    if (*p) { error_at(loc, "`%s` is not a format\nhelp: use a width like `8`, decimal places like `.2`, or `x` for hexadecimal", f); return false; }
    if (has_prec && !type_is_number(t)) { error_at(loc, "the format `%s` sets decimal places, which needs a number, but this is `%s`", f, type_str(t)); return false; }
    if (has_x && !type_is_int(t)) { error_at(loc, "the format `x` needs a whole number, but this is `%s`", type_str(t)); return false; }
    return true;
}

static CExpr *check_string(FnCtx *ctx, Expr *e) {
    if (e->nparts == 1 && !e->parts[0].is_expr) return ce_str(e->parts[0].text, e->parts[0].len, e->loc);
    CExpr *s = ce_new(CE_STRBUILD, t_string, e->loc);
    s->nargs = e->nparts;
    s->args = xalloc(sizeof(CExpr *) * (size_t)e->nparts);
    s->fmts = xalloc(sizeof(char *) * (size_t)e->nparts);
    for (int i = 0; i < e->nparts; i++) {
        StrPart *p = &e->parts[i];
        if (!p->is_expr) { s->args[i] = ce_str(p->text, p->len, e->loc); continue; }
        CExpr *v = check_expr(ctx, p->e, NULL);
        if (v->type == t_void) { error_at(p->e->loc, "this gives no value, so there is nothing to put in the text"); v = ce_error(p->e->loc); }
        if (v->type->kind == TY_EMPTY_LIST) v = coerce(ctx, v, type_list(t_int), p->e->loc, NULL);
        if (v->type->kind == TY_EMPTY_BRACES) v = coerce(ctx, v, type_set(t_int), p->e->loc, NULL);
        if (v->type->kind == TY_NONE) v = coerce(ctx, v, type_opt(t_int), p->e->loc, NULL);
        if (p->fmt && *p->fmt && v->type->kind != TY_ERROR && fmt_ok(p->fmt, v->type, p->e->loc)) s->fmts[i] = p->fmt;
        if (type_provides(v->type, BI_PRINTABLE)) v = show_expr(ctx, v, p->e->loc);
        s->args[i] = v;
    }
    return s;
}

static CExpr *check_list_lit(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    if (expected && expected->kind == TY_OPT) expected = expected->elem;
    Type *want = expected && (expected->kind == TY_LIST || expected->kind == TY_ARRAY) ? expected->elem : NULL;
    if (e->nitems == 0) {
        if (want && expected->kind == TY_LIST) return ce_new(CE_LIST, expected, loc);
        return ce_new(CE_LIST, t_empty_list, loc);
    }
    CExpr *l = ce_new(CE_LIST, NULL, loc);
    l->nargs = e->nitems;
    l->args = xalloc(sizeof(CExpr *) * (size_t)e->nitems);
    Type *u = want;
    for (int i = 0; i < e->nitems; i++) {
        l->args[i] = check_expr(ctx, e->items[i], want ? want : (u && u->kind != TY_NONE ? u : NULL));
        if (l->args[i]->type == t_void) { error_at(e->items[i]->loc, "this gives no value, so it cannot be a list element"); l->args[i] = ce_error(loc); }
        if (!want) {
            Type *n = i == 0 ? l->args[0]->type : unify_types(u, l->args[i]->type);
            if (!n) {
                error_at(e->items[i]->loc, "this element is `%s`, but the ones before it are `%s`\nnote: a list holds values of one type", type_str(l->args[i]->type), type_str(u));
                l->type = t_error;
                return l;
            }
            u = n;
        }
    }
    if (!u || u->kind == TY_NONE || u->kind == TY_EMPTY_LIST || u->kind == TY_EMPTY_BRACES) {
        if (u && u->kind == TY_ERROR) { l->type = t_error; return l; }
        error_at(loc, "cannot work out what this list holds\nhelp: write the variable's type, as in `int[] xs = [];`");
        l->type = t_error;
        return l;
    }
    if (u->kind == TY_ERROR) { l->type = t_error; return l; }
    for (int i = 0; i < e->nitems; i++) l->args[i] = coerce(ctx, l->args[i], u, e->items[i]->loc, "a list element");
    l->type = type_list(u);
    return l;
}

static CExpr *check_braces(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    if (expected && expected->kind == TY_OPT) expected = expected->elem;
    if (e->nitems == 0) {
        if (expected && expected->kind == TY_MAP) return ce_new(CE_MAP, expected, loc);
        if (expected && expected->kind == TY_SET) return ce_new(CE_SET, expected, loc);
        return ce_new(CE_MAP, t_empty_braces, loc);
    }
    bool is_map = e->brace_kind == 1;
    Type *wk = NULL, *wv = NULL;
    if (expected && expected->kind == TY_MAP && is_map) { wk = expected->elem; wv = expected->val; }
    if (expected && expected->kind == TY_SET && !is_map) wk = expected->elem;
    CExpr *m = ce_new(is_map ? CE_MAP : CE_SET, NULL, loc);
    int per = is_map ? 2 : 1;
    m->nargs = e->nitems * per;
    m->args = xalloc(sizeof(CExpr *) * (size_t)m->nargs);
    Type *uk = wk, *uv = wv;
    for (int i = 0; i < e->nitems; i++) {
        CExpr *k = check_expr(ctx, e->items[i], wk ? wk : uk);
        m->args[i * per] = k;
        if (!wk) {
            Type *n = i == 0 ? k->type : unify_types(uk, k->type);
            if (!n) { error_at(e->items[i]->loc, "this %s is `%s`, but the ones before it are `%s`", is_map ? "key" : "element", type_str(k->type), type_str(uk)); m->type = t_error; return m; }
            uk = n;
        }
        if (is_map) {
            CExpr *v = check_expr(ctx, e->vals[i], wv ? wv : uv);
            m->args[i * 2 + 1] = v;
            if (!wv) {
                Type *n = i == 0 ? v->type : unify_types(uv, v->type);
                if (!n) { error_at(e->vals[i]->loc, "this value is `%s`, but the ones before it are `%s`", type_str(v->type), type_str(uv)); m->type = t_error; return m; }
                uv = n;
            }
        }
    }
    if (uk->kind == TY_ERROR || (is_map && uv->kind == TY_ERROR)) { m->type = t_error; return m; }
    if (uk->kind == TY_NONE || uk->kind == TY_EMPTY_LIST || uk->kind == TY_EMPTY_BRACES || uk == t_void ||
        (is_map && (uv->kind == TY_NONE || uv->kind == TY_EMPTY_LIST || uv->kind == TY_EMPTY_BRACES || uv == t_void))) {
        error_at(loc, "cannot work out what this %s holds\nhelp: write the variable's type", is_map ? "map" : "set");
        m->type = t_error;
        return m;
    }
    if (!type_is_hashable(uk)) {
        error_at(loc, "`%s` cannot be a %s", type_str(uk), is_map ? "map key" : "set element");
        m->type = t_error;
        return m;
    }
    for (int i = 0; i < e->nitems; i++) {
        m->args[i * per] = coerce(ctx, m->args[i * per], uk, e->items[i]->loc, is_map ? "a key" : "a set element");
        if (is_map) m->args[i * 2 + 1] = coerce(ctx, m->args[i * 2 + 1], uv, e->vals[i]->loc, "a map value");
    }
    m->type = is_map ? type_map(uk, uv) : type_set(uk);
    return m;
}

// forall (i in a..b) c   and   exists (i in a..b) c
// Lowered to a loop that stops at the first i that settles it; the parts are kept on the
// block so the prover can reason about it without running the loop.
static CExpr *check_quant(FnCtx *ctx, Expr *e) {
    Loc loc = e->loc;
    bool all = e->op == K_FORALL;
    const char *kw = all ? "forall" : "exists";
    if (!ctx->allow_quant) { error_at(loc, "`%s` can only be used in a contract, an `assert` or a `check`", kw); return ce_error(loc); }
    CExpr *rng = check_expr(ctx, e->a, NULL);
    if (rng->type->kind == TY_ERROR) return rng;
    if (rng->type->kind != TY_RANGE) { error_at(e->a->loc, "`%s` goes through a range, as in `%s (i in 0 to n) ...`, but this is `%s`", kw, kw, type_str(rng->type)); return ce_error(loc); }
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    push_scope(ctx);
    CExpr *lo, *hi;
    if (rng->kind == CE_RANGE) { lo = rng->a; hi = rng->b; }
    else {
        CVar *r = new_tmp(ctx, rng->type);
        emit(ctx, cs_let(r, rng, loc));
        lo = ce_new(CE_TUPLE_GET, t_int, loc); lo->a = ce_var(r, loc); lo->index = 0;
        hi = ce_new(CE_TUPLE_GET, t_int, loc); hi->a = ce_var(r, loc); hi->index = 1;
    }
    CVar *ok = new_tmp(ctx, t_bool), *hv = new_tmp(ctx, t_int);
    emit(ctx, cs_let(ok, ce_bool(all, loc), loc));
    emit(ctx, cs_let(hv, hi, loc));
    CVar *i = declare_local(ctx, e->name, t_int, loc, true, true);
    i->used = true;
    emit(ctx, cs_let(i, lo, loc));
    CStmt *loop = cs_new(CS_LOOP, loc);
    loop->e = ce_cmp(OP_LT, ce_var(i, loc), ce_var(hv, loc), loc);
    StmtVec body = {0};
    ctx->out = &body;
    CExpr *c = check_cond(ctx, e->b, all ? "the condition of `forall`" : "the condition of `exists`");
    CStmt *found = cs_new(CS_IF, loc);
    found->e = all ? ce_not(c) : c;
    found->body = xalloc(sizeof(CStmt *) * 2);
    found->body[0] = cs_assign(ce_var(ok, loc), ce_bool(!all, loc), loc);
    found->body[1] = cs_new(CS_BREAK, loc);
    found->nbody = 2;
    emit(ctx, found);
    ctx->out = &sv;
    loop->body = body.data;
    loop->nbody = body.len;
    CExpr *next = ce_bin(OP_ADD, ce_var(i, loc), ce_int(1, t_int, loc), t_int, loc);
    next->checked = false;
    loop->step = xalloc(sizeof(CStmt *));
    loop->step[0] = cs_assign(ce_var(i, loc), next, loc);
    loop->nstep = 1;
    emit(ctx, loop);
    pop_scope(ctx);
    ctx->out = save;
    if (c->type->kind == TY_ERROR) return ce_error(loc);
    CExpr *blk = ce_block(sv, ce_var(ok, loc), t_bool, loc);
    blk->index = all ? QUANT_ALL : QUANT_ANY;
    blk->var = i;
    blk->nargs = 3;
    blk->args = xalloc(sizeof(CExpr *) * 3);
    blk->args[0] = lo;
    blk->args[1] = hi;
    blk->args[2] = c;
    return blk;
}

// ---------------------------------------------------------------- the main dispatch

static CExpr *check_expr_inner(FnCtx *ctx, Expr *e, Type *expected);
CExpr *check_expr(FnCtx *ctx, Expr *e, Type *expected) {
    if (expected && expected->cdecl) expected = type_strip(expected);
    return strip_cond(check_expr_inner(ctx, e, expected));
}

static CExpr *check_expr_inner(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    switch (e->kind) {
    case E_INT: {
        if (expected && expected->kind == TY_OPT) expected = expected->elem;
        if (expected == t_u64) return ce_int((int64_t)e->ival, t_u64, loc);
        if (e->ival > (uint64_t)INT64_MAX) { error_at(loc, "this number is too large for `int`"); return ce_error(loc); }
        CExpr *c = ce_int((int64_t)e->ival, t_int, loc);
        if (expected && type_is_number(expected) && expected != t_int) {
            CExpr *a = try_coerce(ctx, c, expected);
            if (a) return a;
        }
        return c;
    }
    case E_FLOAT: {
        if (expected && expected->kind == TY_OPT) expected = expected->elem;
        CExpr *c = ce_new(CE_FLOAT, expected == t_f32 ? t_f32 : t_float, loc);
        c->fval = e->fval;
        return c;
    }
    case E_BOOL: return ce_bool(e->ival != 0, loc);
    case E_CHAR: {
        if (expected && expected->kind == TY_OPT) expected = expected->elem;
        if (expected == t_byte && e->ival < 128) return ce_int((int64_t)e->ival, t_byte, loc);
        return ce_int((int64_t)e->ival, t_char, loc);
    }
    case E_STR: return check_string(ctx, e);
    case E_NONE:
        if (expected && expected->kind == TY_OPT) return ce_new(CE_NONE, expected, loc);
        return ce_new(CE_NONE, t_none, loc);
    case E_THIS: {
        FnCtx *mc = NULL;
        CExpr *t = resolve_this(ctx, loc, &mc);
        if (!t) { error_at(loc, "`this` can only be used inside a method"); return ce_error(loc); }
        ctor_this_used(ctx, loc);
        if (mc->this_type->kind == TY_INTERFACE) {
            // in a method an interface gives, `this` as a value is a value of the interface
            CExpr *c = ce_new(CE_TO_IFACE, mc->this_type, loc);
            c->a = t;
            return c;
        }
        return t;
    }
    case E_SUPER:
        error_at(loc, "`super` can only be used as `super.method(...)`, or `super(...)` at the start of a constructor");
        return ce_error(loc);
    case E_IDENT: return check_ident(ctx, e, true);
    case E_TYPENAME: return check_typename(ctx, e, expected);
    case E_UNARY: return check_unary(ctx, e, expected);
    case E_BINARY: return check_binary(ctx, e, expected);
    case E_CMPCHAIN: return check_chain(ctx, e);
    case E_COND: {
        CExpr *c = check_cond(ctx, e->a, "the condition before `?`");
        int mark = ctx->narrows.len;
        narrow_from_cond(ctx, e->a, true);
        CExpr *a = check_expr(ctx, e->b, expected);
        pop_narrows(ctx, mark);
        narrow_from_cond(ctx, e->a, false);
        CExpr *b = check_expr(ctx, e->c, expected ? expected : a->type);
        pop_narrows(ctx, mark);
        if (a->type->kind == TY_ERROR || b->type->kind == TY_ERROR) return ce_error(loc);
        a = adapt_literal(ctx, a, b->type);
        b = adapt_literal(ctx, b, a->type);
        Type *u = expected && try_coerce(ctx, a, expected) && try_coerce(ctx, b, expected) ? expected : unify_types(a->type, b->type);
        if (!u) { error_at(loc, "the two results of `? :` must have the same type, but they are `%s` and `%s`", type_str(a->type), type_str(b->type)); return ce_error(loc); }
        if (u == t_void) { error_at(loc, "`? :` chooses between two values, but these give none"); return ce_error(loc); }
        CExpr *r = ce_new(CE_COND, u, loc);
        r->a = c;
        r->b = coerce(ctx, a, u, e->b->loc, NULL);
        r->c = coerce(ctx, b, u, e->c->loc, NULL);
        return r;
    }
    case E_CALL: return check_call(ctx, e, expected);
    case E_FIELD:
        // `Enum.Case`, `module.Case`, `module.Enum.Case`: the type wanted can tell which enum
        if (e->op == 1 && !(program_uses_python && py_starts_in(ctx, e->a))) return check_typename(ctx, e, expected);
        return place_expr(ctx, e, false);
    case E_TUPLE_FIELD: case E_INDEX: return place_expr(ctx, e, false);
    case E_SLICE: {
        CExpr *base = check_expr(ctx, e->a, NULL);
        if (base->type->kind == TY_ERROR) return base;
        if (base->type->kind == TY_ARRAY) base = array_to_list(ctx, base, loc);      // a slice of an array is a list
        if (base->type->kind != TY_LIST && base->type != t_string) {
            error_at(loc, "only a list, an array or a string can be sliced, but this is `%s`", type_str(base->type));
            return ce_error(loc);
        }
        CExpr *s = ce_new(CE_SLICE, base->type, loc);
        s->a = base;
        s->b = e->b ? check_expr_to(ctx, e->b, t_int, "the start of the slice") : NULL;
        s->c = e->c ? check_expr_to(ctx, e->c, t_int, "the end of the slice") : NULL;
        s->checked = true;
        return s;
    }
    case E_LIST: return check_list_lit(ctx, e, expected);
    case E_BRACES: return check_braces(ctx, e, expected);
    case E_TUPLE: {
        if (expected && expected->kind == TY_OPT) expected = expected->elem;
        Type *want = expected && expected->kind == TY_TUPLE && expected->nargs == e->nitems ? expected : NULL;
        CExpr *t = ce_new(CE_TUPLE, NULL, loc);
        t->nargs = e->nitems;
        t->args = xalloc(sizeof(CExpr *) * (size_t)e->nitems);
        Type *parts[64];
        if (e->nitems > 64) { error_at(loc, "a tuple can have at most 64 parts"); return ce_error(loc); }
        for (int i = 0; i < e->nitems; i++) {
            t->args[i] = check_expr(ctx, e->items[i], want ? want->args[i] : NULL);
            if (want) t->args[i] = coerce(ctx, t->args[i], want->args[i], e->items[i]->loc, "this part of the tuple");
            parts[i] = t->args[i]->type;
            if (parts[i]->kind == TY_ERROR) return ce_error(loc);
            if (parts[i] == t_void || parts[i]->kind == TY_NONE || parts[i]->kind == TY_EMPTY_LIST || parts[i]->kind == TY_EMPTY_BRACES) {
                error_at(e->items[i]->loc, "cannot work out the type of this part of the tuple; write the variable's type");
                return ce_error(loc);
            }
        }
        t->type = type_tuple(parts, e->nitems);
        return t;
    }
    case E_STRUCT_LIT: return check_struct_lit(ctx, e, expected);
    case E_LAMBDA: return check_lambda(ctx, e, expected);
    case E_COMP:
        if (e->is_parallel) return check_parallel_comp(ctx, e, expected);
        return check_comp(ctx, e, expected);
    case E_CORE: return e->core;
    case E_QUANT: return check_quant(ctx, e);
    case E_RANGE: {
        if (!e->b) { error_at(loc, "a range needs an end: `a to b`"); return ce_error(loc); }
        if (e->c) { error_at(e->c->loc, "a range with a step can only be gone through by `for`: `for i in a to b step s`\nhelp: to test a number against a step, use `%%`, as in `n in 0 to 10 && n %% 2 == 0`"); return ce_error(loc); }
        CExpr *r = ce_new(CE_RANGE, t_range, loc);
        r->a = check_expr_to(ctx, e->a, t_int, "the start of the range");
        r->b = check_expr_to(ctx, e->b, t_int, "the end of the range");
        return r;
    }
    case E_TRY: return check_try(ctx, e);
    case E_SPAWN: return check_spawn(ctx, e);
    case E_CONVCALL: return check_conv(ctx, e);
    case E_CASE: return check_case_expr(ctx, e, expected);
    case E_IS: return check_is(ctx, e);
    }
    error_at(loc, "this expression is not understood");
    return ce_error(loc);
}
