// What a stop says about the values that made it fail.
//
// A condition that fails at run time (`requires`, `ensures`, `check`, `assert`, `invariant`,
// `decreases`) is followed by a note with the values of the plain reads in it:
//
//     = note: `lo` is 9, `hi` is 4
//
// Only reads that cannot stop and change nothing are shown, so working them out again on the
// way to the stop is safe: variables, parameters, globals, fields, `len` of those, `result`
// and the saved values of `old(e)`. Nothing is called and nothing is indexed. Both code
// generators take the list from here and write the reads after the failed test, where only a
// program that is about to stop goes.
#include "check.h"

// A type whose value has a short text form: numbers, bool, char, string, an enum whose cases
// carry no data, and a T? of those.
static bool showable(Type *t) {
    if (t->kind == TY_OPT) t = t->elem;
    if (type_is_number(t)) return true;
    switch (t->kind) {
    case TY_BOOL: case TY_CHAR: case TY_STRING: return true;
    case TY_ENUM: return !type_is_boxed_enum(t);
    default: return false;
    }
}

// The name of a plain read as the note shows it, or NULL when e is not one.
static const char *read_name(CExpr *e) {
    switch (e->kind) {
    case CE_VAR: {
        CVar *v = e->var;
        if (v->alias) return NULL;                // `for ref x in xs`: x stands for an element
        if (v->is_measure) return "the measure";
        if (v->stop_name) return v->stop_name;
        if (v->is_this) return "this";
        if (!v->name || !v->name[0]) return NULL;  // a temporary of the compiler's own
        return v->name;
    }
    case CE_FIELD: {
        Type *bt = e->a->type;
        if (bt->kind != TY_STRUCT && bt->kind != TY_CLASS) return NULL;
        const char *base = read_name(e->a);
        if (!base) return NULL;
        const char *f = type_info(bt)->fields[e->index].name;
        if (e->a->kind == CE_VAR && e->a->var->is_this) return f;      // written `balance`, or `this.balance`
        return xfmt("%s.%s", base, f);
    }
    case CE_TUPLE_GET: {
        if (e->a->type->kind != TY_TUPLE) return NULL;
        const char *base = read_name(e->a);
        return base ? xfmt("%s.%d", base, e->index) : NULL;
    }
    case CE_OPT_GET:                                // a T? already known to hold a value
        return e->checked ? NULL : read_name(e->a);
    case CE_INTR:
        if (e->op == I_LEN && e->nargs == 1) {
            const char *base = read_name(e->args[0]);
            return base ? xfmt("len(%s)", base) : NULL;
        }
        return NULL;
    default:
        return NULL;
    }
}

typedef struct { StopValue *out; int n; const char **names; } Found;

// The condition of a type, with its parameter `value` replaced by the place being tested.
static CExpr *rebase(CExpr *e, CVar *param, CExpr *arg) {
    if (!e) return NULL;
    if (e->kind == CE_VAR && e->var == param) return arg;
    if (e->kind == CE_BLOCK || e->kind == CE_CLOSURE) return e;
    CExpr *c = xalloc(sizeof *c);
    *c = *e;
    c->a = rebase(e->a, param, arg);
    c->b = rebase(e->b, param, arg);
    c->c = rebase(e->c, param, arg);
    if (e->nargs) {
        c->args = xalloc(sizeof(CExpr *) * (size_t)e->nargs);
        for (int i = 0; i < e->nargs; i++) c->args[i] = rebase(e->args[i], param, arg);
    }
    return c;
}

static void walk(CExpr *e, Found *f) {
    if (!e || f->n == STOP_VALUES_MAX) return;
    // a block (`forall`, `exists`) and a lambda have variables of their own, which are gone by the stop
    if (e->kind == CE_BLOCK || e->kind == CE_CLOSURE) return;
    // a value becoming a type with a condition (SPEC 5.6): the reads in the condition, of that value
    if (e->kind == CE_CALL && e->fn && e->fn->cond_of && e->fn->cond_expr && e->nargs == 1 && e->args[0]->kind == CE_VAR) {
        walk(rebase(e->fn->cond_expr, e->fn->params[0], e->args[0]), f);
        return;
    }
    const char *name = read_name(e);
    if (name) {
        if (!showable(e->type)) return;
        for (int i = 0; i < f->n; i++) if (strcmp(f->names[i], name) == 0) return;
        f->names[f->n] = name;
        f->out[f->n].e = e;
        // a name is quoted as source; the measure a `decreases` noted before is not source
        f->out[f->n].label = e->kind == CE_VAR && e->var->is_measure ? "the measure was " : xfmt("`%s` is ", name);
        f->n++;
        return;
    }
    walk(e->a, f);
    walk(e->b, f);
    walk(e->c, f);
    for (int i = 0; i < e->nargs; i++) walk(e->args[i], f);
}

int stop_values(CExpr *cond, StopValue *out) {
    const char *names[STOP_VALUES_MAX];
    Found f = { out, 0, names };
    walk(cond, &f);
    return f.n;
}

int arith_code(Type *t, int op) {
    int k;
    switch (t->kind) {
    case TY_I32: k = AR_K_I32; break;
    case TY_I16: k = AR_K_I16; break;
    case TY_I8: k = AR_K_I8; break;
    case TY_U64: k = AR_K_U64; break;
    case TY_U32: k = AR_K_U32; break;
    case TY_U16: k = AR_K_U16; break;
    case TY_U8: k = AR_K_BYTE; break;
    default: k = AR_K_INT; break;
    }
    return k | op << 3;
}
