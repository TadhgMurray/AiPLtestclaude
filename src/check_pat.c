// Checker, part 5: patterns. Checks them against the type being matched, turns
// them into tests and variable bindings, and decides whether a set of arms
// covers every value (and whether each arm can be reached).
#include "check.h"

typedef enum { TP_WILD, TP_BOOL, TP_ENUM, TP_NONE, TP_SOME, TP_TUPLE, TP_STRUCT, TP_LIST, TP_NUM, TP_STR, TP_CLASS } TPKind;

typedef struct TPat {
    TPKind kind;
    Type *type;                 // type of the value this pattern is matched against
    Loc loc;
    int tag;                    // TP_BOOL value, TP_ENUM case
    bool var_len;               // TP_LIST with `..`
    int prefix;                 // TP_LIST: how many sub-patterns come before `..`
    int64_t lo, hi;             // TP_NUM: [lo, hi)
    const char *str; int slen;  // TP_STR
    Type *cls;                  // TP_CLASS
    struct TPat **subs; int nsubs;
    const char *names[4]; int nnames;   // variables that receive the whole value
    const char *rest_name;
    bool failed;
} TPat;

static TPat *tp_new(TPKind k, Type *t, Loc loc) {
    TPat *p = xalloc(sizeof *p);
    p->kind = k;
    p->type = t;
    p->loc = loc;
    return p;
}

static TPat *tp_wild(Type *t) { return tp_new(TP_WILD, t, (Loc){0, 0, 0}); }

static bool inside_type(FnCtx *ctx, Type *owner) {
    for (FnCtx *c = ctx; c; c = c->outer)
        if (c->this_type && c->this_type->decl == owner->decl) return true;
    return false;
}

// ---------------------------------------------------------------- patterns against types

static TPat *lower_pat(FnCtx *ctx, Pat *p, Type *t, bool none_handled);

static TPat *fail_pat(Type *t, Loc loc) {
    TPat *w = tp_new(TP_WILD, t, loc);
    w->failed = true;
    return w;
}

static void num_domain(Type *t, int64_t *lo, int64_t *hi, bool *bounded) {
    *bounded = true;
    switch (t->kind) {
    case TY_I8: *lo = -128; *hi = 128; break;
    case TY_I16: *lo = -32768; *hi = 32768; break;
    case TY_I32: *lo = INT32_MIN; *hi = (int64_t)INT32_MAX + 1; break;
    case TY_U8: *lo = 0; *hi = 256; break;
    case TY_U16: *lo = 0; *hi = 65536; break;
    case TY_U32: *lo = 0; *hi = (int64_t)UINT32_MAX + 1; break;
    case TY_CHAR: *lo = 0; *hi = 0x110000; break;
    default: *lo = INT64_MIN; *hi = INT64_MAX; *bounded = false; break;
    }
}

static TPat *lower_pat(FnCtx *ctx, Pat *p, Type *t, bool none_handled) {
    Loc loc = p->loc;
    if (t->kind == TY_ERROR) return fail_pat(t, loc);
    if (p->kind == P_AS) {
        TPat *in = lower_pat(ctx, p->inner, t, none_handled);
        if (in->nnames < 4) in->names[in->nnames++] = p->name;
        return in;
    }
    if (p->kind == P_WILD) return tp_new(TP_WILD, t, loc);
    if (p->kind == P_BIND) {
        if (t->kind == TY_OPT && none_handled) {
            TPat *some = tp_new(TP_SOME, t, loc);
            some->nsubs = 1;
            some->subs = xalloc(sizeof(TPat *));
            some->subs[0] = tp_new(TP_WILD, t->elem, loc);
            some->subs[0]->names[some->subs[0]->nnames++] = p->name;
            return some;
        }
        TPat *w = tp_new(TP_WILD, t, loc);
        w->names[w->nnames++] = p->name;
        return w;
    }
    if (p->kind == P_NONE) {
        if (t->kind != TY_OPT) {
            error_at(loc, "`none` can only match a value that may be none, but this is a plain `%s`", type_str(t));
            return fail_pat(t, loc);
        }
        return tp_new(TP_NONE, t, loc);
    }
    if (t->kind == TY_OPT) {
        // any other pattern on a T? matches a present value
        TPat *some = tp_new(TP_SOME, t, loc);
        some->nsubs = 1;
        some->subs = xalloc(sizeof(TPat *));
        some->subs[0] = lower_pat(ctx, p, t->elem, false);
        some->failed = some->subs[0]->failed;
        return some;
    }
    switch (p->kind) {
    case P_INT: case P_CHAR: case P_RANGE: {
        bool want_char = p->is_char;
        if (want_char ? (t != t_char && t != t_byte) : !type_is_int(t)) {
            if (type_is_float(t)) error_at(loc, "a `float` cannot be matched against exact numbers\nhelp: use a condition, as in `| x if (x < 1.0) => ...`");
            else error_at(loc, "this pattern is a %s, but the value being matched is `%s`", want_char ? "character" : "whole number", type_str(t));
            return fail_pat(t, loc);
        }
        int64_t dlo, dhi;
        bool bounded;
        num_domain(t, &dlo, &dhi, &bounded);
        TPat *n = tp_new(TP_NUM, t, loc);
        n->lo = p->lo;
        if (p->kind == P_RANGE) {
            n->hi = p->hi;
            if (p->hi <= p->lo) { error_at(loc, "this range is empty: its end must be greater than its start"); return fail_pat(t, loc); }
        } else {
            if (p->lo == INT64_MAX) { n->hi = INT64_MAX; n->lo = INT64_MAX; n->tag = 1; }
            else n->hi = p->lo + 1;
        }
        if (bounded && (n->lo < dlo || n->hi > dhi)) {
            error_at(loc, "this pattern is outside what a `%s` can hold", type_str(t));
            return fail_pat(t, loc);
        }
        return n;
    }
    case P_STR: {
        if (t != t_string) { error_at(loc, "this pattern is text, but the value being matched is `%s`", type_str(t)); return fail_pat(t, loc); }
        TPat *s = tp_new(TP_STR, t, loc);
        s->str = p->str;
        s->slen = p->slen;
        return s;
    }
    case P_BOOL: {
        if (t != t_bool) { error_at(loc, "this pattern is a truth value, but the value being matched is `%s`", type_str(t)); return fail_pat(t, loc); }
        TPat *b = tp_new(TP_BOOL, t, loc);
        b->tag = p->bval;
        return b;
    }
    case P_CASE: {
        if (t->kind != TY_ENUM) {
            if (t->kind == TY_CLASS) error_at(loc, "to match a class, name a variable for it, as in `%s x`, or its fields, as in `%s{...}`", p->name, p->name);
            else error_at(loc, "`%s` is a datatype case, but the value being matched is `%s`", p->name, type_str(t));
            return fail_pat(t, loc);
        }
        TypeDecl *d = t->decl;
        if (p->qual && d == result_decl) {
            error_at(loc, "the value being matched is `%s`, whose cases need no name before them\nhelp: write `%s`", type_str(t), p->name);
            return fail_pat(t, loc);
        }
        if (p->qual && p->qual != d->name) {
            // `module.Case` or `module.Enum.Case`
            const char *dot = strrchr(p->qual, '.');
            Sym *ms = mod_lookup(ctx->mod, dot ? intern_n(p->qual, (size_t)(dot - p->qual)) : p->qual);
            if (!ms || ms->kind != SYM_MODULE || ms->module != d->module || (dot && strcmp(dot + 1, d->name) != 0)) {
                error_at(loc, "the value being matched is `%s`, not `%s`", type_str(t), p->qual);
                return fail_pat(t, loc);
            }
        }
        int idx = -1;
        for (int i = 0; i < d->ncases; i++) if (d->cases[i].name == p->name) idx = i;
        if (idx < 0) {
            near_start(p->name);
            for (int i = 0; i < d->ncases; i++) near_try(d->cases[i].name);
            if (d == result_decl) { error_at(loc, "`%s` has no case `%s`: its cases are `Ok` and `Err`", type_str(t), p->name); return fail_pat(t, loc); }
            error_at(loc, "the datatype `%s` has no case `%s`%s", d->name, p->name, near_help());
            note_at(d->loc, "`%s` is declared here", d->name);
            return fail_pat(t, loc);
        }
        TypeInfo *ti = type_info(t);
        Case *c = &ti->cases[idx];
        if (p->nsubs != c->nfields) {
            if (c->nfields && !p->bval) error_at(loc, "the case `%s` carries %d value%s; write `%s(%s)` to match it", p->name, c->nfields, c->nfields == 1 ? "" : "s", p->name, c->nfields == 1 ? "_" : "_, ...");
            else error_at(loc, "the case `%s` carries %d value%s, but the pattern has %d", p->name, c->nfields, c->nfields == 1 ? "" : "s", p->nsubs);
            return fail_pat(t, loc);
        }
        TPat *e = tp_new(TP_ENUM, t, loc);
        e->tag = idx;
        e->nsubs = c->nfields;
        e->subs = xalloc(sizeof(TPat *) * (size_t)(c->nfields + 1));
        for (int i = 0; i < c->nfields; i++) {
            e->subs[i] = lower_pat(ctx, p->subs[i], c->fields[i].type, false);
            if (e->subs[i]->failed) e->failed = true;
        }
        return e;
    }
    case P_STRUCT: case P_CLASS: {
        if (t->kind != TY_STRUCT && t->kind != TY_CLASS) {
            error_at(loc, "`%s` is a struct or class pattern, but the value being matched is `%s`", p->name, type_str(t));
            return fail_pat(t, loc);
        }
        Type *target = t;
        if (p->name != t->decl->name || p->qual) {
            // a class derived from the static type
            Sym *s;
            if (p->qual) {
                Sym *ms = mod_lookup(ctx->mod, p->qual);
                s = ms && ms->kind == SYM_MODULE ? mod_lookup_own(ms->module, p->name) : NULL;
            } else s = mod_lookup(ctx->mod, p->name);
            if (!s || s->kind != SYM_TYPE) {
            near_start(p->name);
            near_syms(ctx->mod, 2, false);
            error_at(loc, "there is no type named `%s`%s", p->name, near_help());
            return fail_pat(t, loc);
        }
            if (s->type == t->decl) target = t;
            else {
                if (s->type->kind != D_CLASS || t->kind != TY_CLASS || s->type->ntparams) {
                    error_at(loc, "a `%s` can never be a `%s`", type_str(t), p->name);
                    return fail_pat(t, loc);
                }
                target = type_nominal(s->type, NULL, 0);
                if (!class_is_subclass(target, t)) {
                    error_at(loc, "a `%s` can never be a `%s`, because `%s` is not derived from it", type_str(t), p->name, p->name);
                    return fail_pat(t, loc);
                }
            }
        }
        TypeInfo *ti = type_info(target);
        TPat *s = tp_new(target == t ? TP_STRUCT : TP_CLASS, t, loc);
        s->cls = target;
        s->nsubs = ti->nfields;
        s->subs = xalloc(sizeof(TPat *) * (size_t)(ti->nfields + 1));
        for (int i = 0; i < ti->nfields; i++) s->subs[i] = tp_wild(ti->fields[i].type);
        if (p->kind == P_CLASS) {
            if (strcmp(p->str, "_") != 0) s->names[s->nnames++] = p->str;
            if (target == t) { s->kind = TP_WILD; s->nsubs = 0; }
            return s;
        }
        for (int i = 0; i < p->nsubs; i++) {
            int idx;
            Field *f = find_field(target, p->fields[i], &idx);
            if (!f) {
                near_start(p->fields[i]);
                near_members(target, 1);
                error_at(p->subs[i]->loc, "`%s` has no field named `%s`%s", type_str(target), p->fields[i], near_help());
                s->failed = true;
                continue;
            }
            if (f->is_private && !inside_type(ctx, f->owner)) { error_at(p->subs[i]->loc, "the field `%s` is private to `%s`", f->name, type_str(f->owner)); s->failed = true; continue; }
            if (s->subs[idx]->loc.line) { error_at(p->subs[i]->loc, "the field `%s` appears twice in the pattern", f->name); s->failed = true; continue; }
            s->subs[idx] = lower_pat(ctx, p->subs[i], f->type, false);
            if (!s->subs[idx]->loc.line) s->subs[idx]->loc = p->subs[i]->loc;
            if (s->subs[idx]->failed) s->failed = true;
        }
        return s;
    }
    case P_TUPLE: {
        if (t->kind != TY_TUPLE) { error_at(loc, "this pattern is a tuple, but the value being matched is `%s`", type_str(t)); return fail_pat(t, loc); }
        if (p->nsubs != t->nargs) { error_at(loc, "this pattern has %d parts, but the value being matched has %d", p->nsubs, t->nargs); return fail_pat(t, loc); }
        TPat *tu = tp_new(TP_TUPLE, t, loc);
        tu->nsubs = t->nargs;
        tu->subs = xalloc(sizeof(TPat *) * (size_t)(t->nargs + 1));
        for (int i = 0; i < t->nargs; i++) {
            tu->subs[i] = lower_pat(ctx, p->subs[i], t->args[i], false);
            if (tu->subs[i]->failed) tu->failed = true;
        }
        return tu;
    }
    case P_LIST: {
        if (t->kind == TY_ARRAY) {
            // an array always has the same shape, as a tuple has: one pattern for each element
            if (p->rest >= 0) { error_at(loc, "`..` cannot be used in a pattern for an array: `%s` always has %lld elements\nhelp: write `_` for each element that does not matter", type_str(t), (long long)t->alen); return fail_pat(t, loc); }
            if (p->nsubs != t->alen) { error_at(loc, "this pattern has %d element%s, but `%s` has exactly %lld", p->nsubs, p->nsubs == 1 ? "" : "s", type_str(t), (long long)t->alen); return fail_pat(t, loc); }
            TPat *a = tp_new(TP_TUPLE, t, loc);
            a->nsubs = p->nsubs;
            a->subs = xalloc(sizeof(TPat *) * (size_t)(p->nsubs + 1));
            for (int i = 0; i < p->nsubs; i++) {
                a->subs[i] = lower_pat(ctx, p->subs[i], t->elem, false);
                if (a->subs[i]->failed) a->failed = true;
            }
            return a;
        }
        if (t->kind != TY_LIST) { error_at(loc, "this pattern is a list, but the value being matched is `%s`", type_str(t)); return fail_pat(t, loc); }
        TPat *l = tp_new(TP_LIST, t, loc);
        l->var_len = p->rest >= 0;
        l->prefix = p->rest >= 0 ? p->rest : p->nsubs;
        l->rest_name = p->rest_name;
        l->nsubs = p->nsubs;
        l->subs = xalloc(sizeof(TPat *) * (size_t)(p->nsubs + 1));
        for (int i = 0; i < p->nsubs; i++) {
            l->subs[i] = lower_pat(ctx, p->subs[i], t->elem, false);
            if (l->subs[i]->failed) l->failed = true;
        }
        return l;
    }
    default:
        error_at(loc, "this pattern cannot be used here");
        return fail_pat(t, loc);
    }
}

// ---------------------------------------------------------------- patterns to tests and bindings

typedef struct { const char *name; CExpr *value; Type *type; Loc loc; } Bind;
typedef VEC(Bind) Binds;

static CExpr *tuple_part(CExpr *subj, int k, Type *t, Loc loc) {
    if (subj->kind == CE_TUPLE) return ce_copy(subj->args[k]);
    CExpr *g = ce_new(CE_TUPLE_GET, t, loc);
    g->a = ce_copy(subj);
    g->index = k;
    return g;
}

static bool has_names(TPat *p) {
    if (p->nnames || p->rest_name) return true;
    for (int i = 0; i < p->nsubs; i++) if (has_names(p->subs[i])) return true;
    return false;
}

static bool is_irrefutable_quick(TPat *p) {
    if (p->kind == TP_WILD) return true;
    if (p->kind == TP_TUPLE || p->kind == TP_STRUCT) {
        for (int i = 0; i < p->nsubs; i++) if (!is_irrefutable_quick(p->subs[i])) return false;
        return true;
    }
    return false;
}

static void gen_pat(TPat *p, CExpr *subj, CExpr **cond, Binds *binds) {
    Loc loc = p->loc.line ? p->loc : subj->loc;
    CExpr *self = subj;
    switch (p->kind) {
    case TP_WILD: break;
    case TP_BOOL:
        *cond = ce_and(*cond, p->tag ? ce_copy(subj) : ce_not(ce_copy(subj)));
        break;
    case TP_NUM:
        if (p->tag == 1 || p->hi == p->lo + 1) *cond = ce_and(*cond, ce_cmp(OP_EQ, ce_copy(subj), ce_int(p->lo, subj->type, loc), loc));
        else {
            *cond = ce_and(*cond, ce_cmp(OP_GE, ce_copy(subj), ce_int(p->lo, subj->type, loc), loc));
            *cond = ce_and(*cond, ce_cmp(OP_LE, ce_copy(subj), ce_int(p->hi - 1, subj->type, loc), loc));
        }
        break;
    case TP_STR:
        *cond = ce_and(*cond, ce_cmp(OP_EQ, ce_copy(subj), ce_str(p->str, p->slen, loc), loc));
        break;
    case TP_NONE: {
        CExpr *h = ce_new(CE_OPT_HAS, t_bool, loc);
        h->a = ce_copy(subj);
        *cond = ce_and(*cond, ce_not(h));
        break;
    }
    case TP_SOME: {
        CExpr *h = ce_new(CE_OPT_HAS, t_bool, loc);
        h->a = ce_copy(subj);
        *cond = ce_and(*cond, h);
        CExpr *g = ce_new(CE_OPT_GET, p->type->elem, loc);
        g->a = ce_copy(subj);
        gen_pat(p->subs[0], g, cond, binds);
        break;
    }
    case TP_ENUM: {
        TypeInfo *ti = type_info(p->type);
        if (ti->ncases > 1) {
            CExpr *tag = ce_new(CE_ENUM_TAG, t_int, loc);
            tag->a = ce_copy(subj);
            *cond = ce_and(*cond, ce_cmp(OP_EQ, tag, ce_int(p->tag, t_int, loc), loc));
        }
        for (int i = 0; i < p->nsubs; i++) {
            if (p->subs[i]->kind == TP_WILD && !p->subs[i]->nnames) continue;
            CExpr *g = ce_new(CE_ENUM_GET, ti->cases[p->tag].fields[i].type, loc);
            g->a = ce_copy(subj);
            g->index = p->tag;
            g->index2 = i;
            gen_pat(p->subs[i], g, cond, binds);
        }
        break;
    }
    case TP_TUPLE:
        for (int i = 0; i < p->nsubs; i++) {
            if (p->subs[i]->kind == TP_WILD && !p->subs[i]->nnames) continue;
            if (p->type->kind == TY_ARRAY) gen_pat(p->subs[i], ce_index(ce_copy(subj), ce_int(i, t_int, loc), p->type->elem, false, loc), cond, binds);
            else gen_pat(p->subs[i], tuple_part(subj, i, p->type->args[i], loc), cond, binds);
        }
        break;
    case TP_CLASS: {
        CExpr *is = ce_new(CE_IS, t_bool, loc);
        is->a = ce_copy(subj);
        is->type2 = p->cls;
        *cond = ce_and(*cond, is);
        CExpr *d = ce_new(CE_DOWNCAST, p->cls, loc);
        d->a = ce_copy(subj);
        self = d;
    }
    // fall through
    case TP_STRUCT: {
        TypeInfo *ti = type_info(p->cls);
        for (int i = 0; i < p->nsubs; i++) {
            if (p->subs[i]->kind == TP_WILD && !p->subs[i]->nnames) continue;
            gen_pat(p->subs[i], field_read(ce_copy(self), i, ti->fields[i].type, loc), cond, binds);
        }
        break;
    }
    case TP_LIST: {
        int n = p->nsubs;
        Type *et = p->type->elem;
        CExpr *len = ce_intr(I_LEN, t_int, loc, 1, ce_copy(subj));
        if (!p->var_len) *cond = ce_and(*cond, ce_cmp(OP_EQ, len, ce_int(n, t_int, loc), loc));
        else if (n > 0) *cond = ce_and(*cond, ce_cmp(OP_GE, len, ce_int(n, t_int, loc), loc));
        int suffix = n - p->prefix;
        for (int i = 0; i < n; i++) {
            if (p->subs[i]->kind == TP_WILD && !p->subs[i]->nnames) continue;
            CExpr *ix;
            if (i < p->prefix) ix = ce_index(ce_copy(subj), ce_int(i, t_int, loc), et, false, loc);
            else {
                ix = ce_index(ce_copy(subj), ce_int(n - i, t_int, loc), et, false, loc);
                ix->index2 = 1;
            }
            gen_pat(p->subs[i], ix, cond, binds);
        }
        if (p->rest_name) {
            CExpr *s = ce_new(CE_SLICE, p->type, loc);
            s->a = ce_copy(subj);
            s->b = ce_int(p->prefix, t_int, loc);
            CExpr *hi = ce_bin(OP_SUB, ce_intr(I_LEN, t_int, loc, 1, ce_copy(subj)), ce_int(suffix, t_int, loc), t_int, loc);
            hi->checked = false;
            s->c = hi;
            s->checked = false;
            Bind b = { p->rest_name, s, p->type, loc };
            vec_push(*binds, b);
        }
        break;
    }
    }
    for (int i = 0; i < p->nnames; i++) {
        Bind b = { p->names[i], ce_copy(self), self->type, loc };
        vec_push(*binds, b);
    }
}

// ---------------------------------------------------------------- do the arms cover everything?

typedef enum { CK_BOOL, CK_ENUM, CK_NONE, CK_SOME, CK_TUPLE, CK_STRUCT, CK_LIST, CK_NUM, CK_STR, CK_CLASS } CtorKind;
typedef struct {
    CtorKind kind;
    Type *type;        // type of the matched value
    int tag;           // bool, enum case, list length
    bool at_least;     // CK_LIST: this length or more
    int64_t lo, hi;    // CK_NUM
    const char *str; int slen;
    Type *cls;
    int arity;
} Ctor;

typedef struct { TPat ***rows; int nrows; int ncols; } Matrix;

static Type *ctor_arg_type(Ctor *c, int i) {
    switch (c->kind) {
    case CK_ENUM: return type_info(c->type)->cases[c->tag].fields[i].type;
    case CK_SOME: return c->type->elem;
    case CK_TUPLE: return c->type->kind == TY_ARRAY ? c->type->elem : c->type->args[i];
    case CK_STRUCT: return type_info(c->type)->fields[i].type;
    case CK_CLASS: return type_info(c->cls)->fields[i].type;
    case CK_LIST: return c->type->elem;
    default: return t_error;
    }
}

// Does pattern p match values built with c? If so, give its sub-patterns for c's arguments.
static bool pat_for_ctor(TPat *p, Ctor *c, TPat **out) {
    if (p->kind == TP_WILD) {
        for (int i = 0; i < c->arity; i++) out[i] = tp_wild(ctor_arg_type(c, i));
        return true;
    }
    switch (c->kind) {
    case CK_BOOL: return p->kind == TP_BOOL && p->tag == c->tag;
    case CK_NONE: return p->kind == TP_NONE;
    case CK_SOME:
        if (p->kind != TP_SOME) return false;
        out[0] = p->subs[0];
        return true;
    case CK_ENUM:
        if (p->kind != TP_ENUM || p->tag != c->tag) return false;
        for (int i = 0; i < c->arity; i++) out[i] = p->subs[i];
        return true;
    case CK_TUPLE: case CK_STRUCT:
        if (p->kind != TP_TUPLE && p->kind != TP_STRUCT) return false;
        for (int i = 0; i < c->arity; i++) out[i] = p->subs[i];
        return true;
    case CK_LIST: {
        if (p->kind != TP_LIST) return false;
        int n = c->tag;
        if (!p->var_len) {
            if (c->at_least || p->nsubs != n) return false;
            for (int i = 0; i < n; i++) out[i] = p->subs[i];
            return true;
        }
        if (n < p->nsubs) return false;
        int suffix = p->nsubs - p->prefix;
        for (int i = 0; i < p->prefix; i++) out[i] = p->subs[i];
        for (int i = p->prefix; i < n - suffix; i++) out[i] = tp_wild(c->type->elem);
        for (int i = 0; i < suffix; i++) out[n - suffix + i] = p->subs[p->prefix + i];
        return true;
    }
    case CK_NUM: {
        if (p->kind != TP_NUM) return false;
        int64_t phi = p->tag == 1 ? INT64_MAX : p->hi;
        if (p->tag == 1) return c->lo == INT64_MAX;
        return p->lo <= c->lo && c->hi <= phi;
    }
    case CK_STR:
        return p->kind == TP_STR && p->slen == c->slen && memcmp(p->str, c->str, (size_t)p->slen) == 0;
    case CK_CLASS: {
        // a test for cls or one of its ancestors accepts every value c stands for
        if (p->kind != TP_CLASS && p->kind != TP_STRUCT) return false;
        if (!class_is_subclass(c->cls, p->cls)) return false;
        for (int i = 0; i < c->arity; i++) out[i] = i < p->nsubs ? p->subs[i] : tp_wild(ctor_arg_type(c, i));
        return true;
    }
    }
    return false;
}

static Matrix specialize(Matrix *m, Ctor *c) {
    Matrix r = { xalloc(sizeof(TPat **) * (size_t)(m->nrows + 1)), 0, m->ncols - 1 + c->arity };
    for (int i = 0; i < m->nrows; i++) {
        TPat **row = xalloc(sizeof(TPat *) * (size_t)(r.ncols + 1));
        if (!pat_for_ctor(m->rows[i][0], c, row)) continue;
        for (int k = 1; k < m->ncols; k++) row[c->arity + k - 1] = m->rows[i][k];
        r.rows[r.nrows++] = row;
    }
    return r;
}

static Matrix default_matrix(Matrix *m) {
    Matrix r = { xalloc(sizeof(TPat **) * (size_t)(m->nrows + 1)), 0, m->ncols - 1 };
    for (int i = 0; i < m->nrows; i++) {
        if (m->rows[i][0]->kind != TP_WILD) continue;
        r.rows[r.nrows++] = m->rows[i] + 1;
    }
    return r;
}

static int cmp_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return x < y ? -1 : x > y;
}

// The constructors worth trying for the first column. `complete` says whether they cover every value.
static Ctor *column_ctors(Matrix *m, TPat *q0, Type *t, int *n, bool *complete) {
    VEC(Ctor) cs = {0};
    *complete = false;
    switch (t->kind) {
    case TY_BOOL:
        for (int v = 0; v < 2; v++) { Ctor c = { CK_BOOL, t, v, false, 0, 0, NULL, 0, NULL, 0 }; vec_push(cs, c); }
        *complete = true;
        break;
    case TY_ENUM: {
        TypeInfo *ti = type_info(t);
        for (int i = 0; i < ti->ncases; i++) { Ctor c = { CK_ENUM, t, i, false, 0, 0, NULL, 0, NULL, ti->cases[i].nfields }; vec_push(cs, c); }
        *complete = true;
        break;
    }
    case TY_OPT: {
        Ctor a = { CK_NONE, t, 0, false, 0, 0, NULL, 0, NULL, 0 }, b = { CK_SOME, t, 0, false, 0, 0, NULL, 0, NULL, 1 };
        vec_push(cs, a);
        vec_push(cs, b);
        *complete = true;
        break;
    }
    case TY_TUPLE: { Ctor c = { CK_TUPLE, t, 0, false, 0, 0, NULL, 0, NULL, t->nargs }; vec_push(cs, c); *complete = true; break; }
    case TY_STRUCT: { Ctor c = { CK_STRUCT, t, 0, false, 0, 0, NULL, 0, NULL, type_info(t)->nfields }; vec_push(cs, c); *complete = true; break; }
    case TY_ARRAY: {
        // an array is taken apart only where a pattern does so: it may have very many elements
        bool apart = q0 && q0->kind == TP_TUPLE;
        for (int i = 0; i < m->nrows; i++) if (m->rows[i][0]->kind == TP_TUPLE) apart = true;
        if (apart) { Ctor c = { CK_TUPLE, t, 0, false, 0, 0, NULL, 0, NULL, (int)t->alen }; vec_push(cs, c); *complete = true; }
        break;
    }
    case TY_LIST: {
        int L = 0;
        for (int i = 0; i < m->nrows; i++) if (m->rows[i][0]->kind == TP_LIST && m->rows[i][0]->nsubs > L) L = m->rows[i][0]->nsubs;
        if (q0 && q0->kind == TP_LIST && q0->nsubs > L) L = q0->nsubs;
        for (int k = 0; k <= L + 1; k++) { Ctor c = { CK_LIST, t, k, k == L + 1, 0, 0, NULL, 0, NULL, k }; vec_push(cs, c); }
        *complete = true;
        break;
    }
    case TY_CLASS: {
        // only the classes that are tested for
        for (int i = 0; i < m->nrows; i++) {
            TPat *p = m->rows[i][0];
            if (p->kind != TP_CLASS) continue;
            Ctor c = { CK_CLASS, t, 0, false, 0, 0, NULL, 0, p->cls, type_info(p->cls)->nfields };
            vec_push(cs, c);
        }
        bool has_struct = false;
        for (int i = 0; i < m->nrows; i++) if (m->rows[i][0]->kind == TP_STRUCT) has_struct = true;
        if ((q0 && q0->kind == TP_STRUCT) || has_struct) {
            Ctor c = { CK_CLASS, t, 0, false, 0, 0, NULL, 0, t, type_info(t)->nfields };
            vec_push(cs, c);
            *complete = true;      // every value is at least an instance of the static class
        }
        break;
    }
    case TY_STRING:
        for (int i = 0; i < m->nrows; i++) {
            TPat *p = m->rows[i][0];
            if (p->kind != TP_STR) continue;
            Ctor c = { CK_STR, t, 0, false, 0, 0, p->str, p->slen, NULL, 0 };
            vec_push(cs, c);
        }
        break;
    default:
        if (type_is_int(t) || t == t_char) {
            int64_t dlo, dhi;
            bool bounded;
            num_domain(t, &dlo, &dhi, &bounded);
            VEC(int64_t) pts = {0};
            bool has_max = false;
            for (int i = 0; i <= m->nrows; i++) {
                TPat *p = i < m->nrows ? m->rows[i][0] : q0;
                if (!p || p->kind != TP_NUM) continue;
                if (p->tag == 1) { has_max = true; continue; }
                vec_push(pts, p->lo);
                vec_push(pts, p->hi);
            }
            if (bounded) { vec_push(pts, dlo); vec_push(pts, dhi); }
            if (pts.len) qsort(pts.data, (size_t)pts.len, sizeof(int64_t), cmp_i64);
            for (int i = 0; i + 1 < pts.len; i++) {
                if (pts.data[i] == pts.data[i + 1]) continue;
                Ctor c = { CK_NUM, t, 0, false, pts.data[i], pts.data[i + 1], NULL, 0, NULL, 0 };
                vec_push(cs, c);
            }
            if (has_max) { Ctor c = { CK_NUM, t, 0, false, INT64_MAX, INT64_MAX, NULL, 0, NULL, 0 }; vec_push(cs, c); }
            *complete = bounded;
        }
        break;
    }
    *n = cs.len;
    return cs.data;
}

static Type *column_type(Matrix *m, TPat *q0) {
    if (q0) return q0->type;
    return m->nrows ? m->rows[0][0]->type : t_error;
}

// Is there a value that `q` matches and no row of `m` matches?
static bool useful(Matrix *m, TPat **q, int depth) {
    if (m->nrows == 0) return true;
    if (m->ncols == 0) return false;
    if (depth > 200) return true;
    TPat *q0 = q[0];
    Type *t = q0->type;
    int n;
    bool complete;
    Ctor *cs = column_ctors(m, q0, t, &n, &complete);
    TPat *args[256];
    if (q0->kind == TP_WILD) {
        bool all_wild = true;
        for (int i = 0; i < m->nrows; i++) if (m->rows[i][0]->kind != TP_WILD) { all_wild = false; break; }
        if (!complete || all_wild) {
            Matrix d = default_matrix(m);
            return useful(&d, q + 1, depth + 1);
        }
        for (int i = 0; i < n; i++) {
            if (cs[i].arity > 200) return true;
            Matrix s = specialize(m, &cs[i]);
            TPat **nq = xalloc(sizeof(TPat *) * (size_t)(s.ncols + 1));
            pat_for_ctor(q0, &cs[i], nq);
            for (int k = 1; k < m->ncols; k++) nq[cs[i].arity + k - 1] = q[k];
            if (useful(&s, nq, depth + 1)) return true;
        }
        return false;
    }
    bool any = false;
    for (int i = 0; i < n; i++) {
        if (cs[i].arity > 200) return true;
        if (!pat_for_ctor(q0, &cs[i], args)) continue;
        any = true;
        Matrix s = specialize(m, &cs[i]);
        TPat **nq = xalloc(sizeof(TPat *) * (size_t)(s.ncols + 1));
        for (int k = 0; k < cs[i].arity; k++) nq[k] = args[k];
        for (int k = 1; k < m->ncols; k++) nq[cs[i].arity + k - 1] = q[k];
        if (useful(&s, nq, depth + 1)) return true;
    }
    if (!any) {
        // a constructor no row mentions (a new string, or a class nobody tests for)
        if (q0->kind == TP_STR || q0->kind == TP_CLASS || q0->kind == TP_NUM) {
            Ctor c = {0};
            c.type = t;
            if (q0->kind == TP_STR) { c.kind = CK_STR; c.str = q0->str; c.slen = q0->slen; }
            else if (q0->kind == TP_CLASS) { c.kind = CK_CLASS; c.cls = q0->cls; c.arity = type_info(q0->cls)->nfields; }
            else { c.kind = CK_NUM; c.lo = q0->lo; c.hi = q0->hi; }
            if (!pat_for_ctor(q0, &c, args)) return true;
            Matrix s = specialize(m, &c);
            TPat **nq = xalloc(sizeof(TPat *) * (size_t)(s.ncols + 1));
            for (int k = 0; k < c.arity; k++) nq[k] = args[k];
            for (int k = 1; k < m->ncols; k++) nq[c.arity + k - 1] = q[k];
            return useful(&s, nq, depth + 1);
        }
        return true;
    }
    return false;
}

// A description of a value no row matches, as pattern text; NULL when the rows cover everything.
typedef struct { char **parts; } Witness;

static char *ctor_text(Ctor *c, char **args) {
    SB b = {0};
    switch (c->kind) {
    case CK_BOOL: return c->tag ? "true" : "false";
    case CK_NONE: return "none";
    case CK_SOME: return args[0];
    case CK_ENUM: {
        Case *cs = &type_info(c->type)->cases[c->tag];
        sb_puts(&b, cs->name);
        if (c->arity) {
            sb_putc(&b, '(');
            for (int i = 0; i < c->arity; i++) { if (i) sb_puts(&b, ", "); sb_puts(&b, args[i]); }
            sb_putc(&b, ')');
        }
        break;
    }
    case CK_TUPLE:
        sb_putc(&b, c->type->kind == TY_ARRAY ? '[' : '(');
        for (int i = 0; i < c->arity; i++) { if (i) sb_puts(&b, ", "); sb_puts(&b, args[i]); }
        sb_putc(&b, c->type->kind == TY_ARRAY ? ']' : ')');
        break;
    case CK_STRUCT: case CK_CLASS: {
        Type *st = c->kind == CK_STRUCT ? c->type : c->cls;
        TypeInfo *ti = type_info(st);
        sb_puts(&b, st->decl->name);
        sb_putc(&b, '{');
        bool first = true;
        for (int i = 0; i < c->arity; i++) {
            if (strcmp(args[i], "_") == 0) continue;
            if (!first) sb_puts(&b, ", ");
            first = false;
            sb_printf(&b, "%s: %s", ti->fields[i].name, args[i]);
        }
        sb_putc(&b, '}');
        break;
    }
    case CK_LIST:
        sb_putc(&b, '[');
        for (int i = 0; i < c->arity; i++) { if (i) sb_puts(&b, ", "); sb_puts(&b, args[i]); }
        if (c->at_least) sb_puts(&b, c->arity ? ", .." : "..");
        sb_putc(&b, ']');
        break;
    case CK_NUM:
        if (c->type == t_char) {
            if (c->lo >= 32 && c->lo < 127) sb_printf(&b, "'%c'", (char)c->lo);
            else sb_printf(&b, "'\\u{%llx}'", (long long)c->lo);
        } else sb_printf(&b, "%lld", (long long)c->lo);
        break;
    case CK_STR: return "_";
    }
    return xstrndup(b.data ? b.data : "", b.len);
}

static char **witness(Matrix *m, int depth) {
    if (m->nrows == 0) {
        char **r = xalloc(sizeof(char *) * (size_t)(m->ncols + 1));
        for (int k = 0; k < m->ncols; k++) r[k] = "_";
        return r;
    }
    if (m->ncols == 0) return NULL;
    if (depth > 200) return NULL;
    Type *t = column_type(m, NULL);
    int n;
    bool complete;
    Ctor *cs = column_ctors(m, NULL, t, &n, &complete);
    bool all_wild = true;
    for (int i = 0; i < m->nrows; i++) if (m->rows[i][0]->kind != TP_WILD) { all_wild = false; break; }
    if (all_wild) { complete = false; n = 0; }
    if (complete || (n > 0 && (type_is_int(t) || t == t_char))) {
        for (int i = 0; i < n; i++) {
            if (cs[i].arity > 200) continue;
            Matrix s = specialize(m, &cs[i]);
            char **w = witness(&s, depth + 1);
            if (!w) continue;
            char **r = xalloc(sizeof(char *) * (size_t)(m->ncols + 1));
            r[0] = ctor_text(&cs[i], w);
            for (int k = 1; k < m->ncols; k++) r[k] = w[cs[i].arity + k - 1];
            return r;
        }
        if (complete) return NULL;
    }
    Matrix d = default_matrix(m);
    char **w = witness(&d, depth + 1);
    if (!w) return NULL;
    char **r = xalloc(sizeof(char *) * (size_t)(m->ncols + 1));
    r[0] = "_";
    for (int k = 1; k < m->ncols; k++) r[k] = w[k - 1];
    return r;
}

// ---------------------------------------------------------------- arms

static bool pat_is_none(TPat *p) { return p->kind == TP_NONE; }

// The names of a pattern that was refused are still declared, with no known type, so that
// the body of its arm is not filled with "there is no variable" errors that it caused.
static void declare_loosely(FnCtx *ctx, Pat *p) {
    const char *names[2] = { p->kind == P_BIND || p->kind == P_AS ? p->name : NULL, p->rest_name };
    for (int i = 0; i < 2; i++)
        if (names[i] && strcmp(names[i], "_") != 0 && !lookup_local(ctx, names[i], NULL))
            declare_local(ctx, names[i], t_error, p->loc, true, true)->used = true;
    if (p->inner) declare_loosely(ctx, p->inner);
    for (int i = 0; i < p->nsubs; i++) declare_loosely(ctx, p->subs[i]);
}

// Where the value of a `case` that gives one goes: each arm's value is assigned to `result`,
// and converted to the type of all of them once every arm is checked.
struct CaseValue {
    CVar *result;
    Type *expected;           // what the place the value goes to wants, or NULL
    Type *first;              // the type of the first arm's value
    VEC(CStmt *) assigns;     // `result = value`, one per arm that gives a value
    VEC(Loc) locs;
};

static const char *leave_help(Stmt *body) {
    if (body->kind == S_BLOCK) return "\nnote: a `{` after `=>` starts a block of statements; a map or set given as the value goes in parentheses";
    return "";
}

// The body of an arm: statements, or in a `case` that gives a value, the value or a statement that leaves.
static void arm_body(FnCtx *ctx, Arm *arm, StmtVec *out, CaseValue *cv) {
    if (cv && arm->value) {
        StmtVec *save = ctx->out;
        ctx->out = out;
        push_scope(ctx);
        Loc vl = arm->value->loc;
        CExpr *v = check_expr(ctx, arm->value, cv->expected ? cv->expected : cv->first);
        if (!cv->first && v->type->kind != TY_ERROR && v->type != t_void && v->type->kind != TY_NONE &&
            v->type->kind != TY_EMPTY_LIST && v->type->kind != TY_EMPTY_BRACES) cv->first = v->type;
        CStmt *a = cs_assign(ce_var(cv->result, vl), v, vl);
        emit(ctx, a);
        vec_push(cv->assigns, a);
        vec_push(cv->locs, vl);
        pop_scope(ctx);
        ctx->out = save;
        return;
    }
    if (!cv && !arm->must_leave) { check_body_stmts(ctx, arm->body, out); return; }
    // a statement that leaves instead of giving a value
    int save_loops = ctx->case_loops;
    ctx->case_loops = ctx->loop_depth + 1;
    check_body_stmts(ctx, arm->body, out);
    ctx->case_loops = save_loops;
    if (!ctx->flow.dead)
        error_at(arm->body->loc, "this arm neither gives a value nor leaves\nnote: an arm of a `case` that gives a value is a value and `;`, or a statement that leaves with `return` or stops the program%s\nhelp: write the value after `=>`, as in `| _ => 0;`", leave_help(arm->body));
}

void check_arms(FnCtx *ctx, CExpr *subject, Arm *arms, int narms, Loc loc, const char *what, CaseValue *cv) {
    Type *st = subject->type;
    Matrix rows = { xalloc(sizeof(TPat **) * (size_t)(narms * 4 + 4)), 0, 1 };
    int rows_cap = narms * 4 + 4;
    bool none_handled = false, failed = false;
    CVar *done = new_tmp(ctx, t_bool);
    emit(ctx, cs_let(done, ce_bool(false, loc), loc));
    Flow f0 = ctx->flow, merged = f0;
    merged.dead = true;
    bool any_arm = false;
    for (int ai = 0; ai < narms; ai++) {
        Arm *arm = &arms[ai];
        TPat **alts = xalloc(sizeof(TPat *) * (size_t)(arm->npats + 1));
        bool arm_failed = false, arm_useful = false;
        for (int k = 0; k < arm->npats; k++) {
            alts[k] = lower_pat(ctx, arm->pats[k], st, none_handled);
            if (alts[k]->failed) { arm_failed = true; continue; }
            Matrix cur = rows;
            for (int j = 0; j < k; j++) {
                // earlier alternatives of the same arm also count
                (void)j;
            }
            if (useful(&cur, &alts[k], 0)) arm_useful = true;
        }
        if (arm_failed) failed = true;
        if (!arm_failed && !arm_useful && !failed)
            error_at(arm->loc, "this arm can never be reached\nnote: the arms above it already match everything it would");
        ctx->flow = f0;
        push_scope(ctx);
        StmtVec inner = {0}, bodyv = {0};
        StmtVec *save = ctx->out;
        CExpr *cond = NULL;
        CStmt *outer_if = cs_new(CS_IF, arm->loc);
        if (arm_failed) {
            // still check the body so its own mistakes are reported, with the pattern's names declared loosely
            ctx->out = &inner;
            for (int k = 0; k < arm->npats; k++) declare_loosely(ctx, arm->pats[k]);
        } else if (arm->npats == 1) {
            Binds binds = {0};
            gen_pat(alts[0], subject, &cond, &binds);
            ctx->out = &inner;
            for (int b = 0; b < binds.len; b++) {
                CVar *v = declare_local(ctx, binds.data[b].name, binds.data[b].type, binds.data[b].loc, true, true);
                v->used = true;
                emit(ctx, cs_let(v, binds.data[b].value, binds.data[b].loc));
            }
            CExpr *nd = ce_not(ce_var(done, arm->loc));
            outer_if->e = cond ? ce_and(nd, cond) : nd;
        } else {
            // several alternatives share one body
            Binds first = {0};
            CExpr *c0 = NULL;
            gen_pat(alts[0], subject, &c0, &first);
            ctx->out = &inner;
            CVar *m = new_tmp(ctx, t_bool);
            emit(ctx, cs_let(m, ce_bool(false, arm->loc), arm->loc));
            CVar **vars = xalloc(sizeof(CVar *) * (size_t)(first.len + 1));
            for (int b = 0; b < first.len; b++) {
                vars[b] = declare_local(ctx, first.data[b].name, first.data[b].type, first.data[b].loc, true, true);
                vars[b]->used = true;
                emit(ctx, cs_let(vars[b], NULL, first.data[b].loc));
            }
            for (int k = 0; k < arm->npats; k++) {
                Binds bk = {0};
                CExpr *ck = NULL;
                gen_pat(alts[k], subject, &ck, &bk);
                bool same = bk.len == first.len;
                for (int b = 0; same && b < first.len; b++) {
                    bool found = false;
                    for (int j = 0; j < bk.len; j++)
                        if (bk.data[j].name == first.data[b].name) { found = bk.data[j].type == first.data[b].type; break; }
                    if (!found) same = false;
                }
                if (!same) {
                    error_at(arm->pats[k]->loc, "every alternative of an arm must name the same variables, with the same types");
                    continue;
                }
                StmtVec hit = {0};
                vec_push(hit, cs_assign(ce_var(m, arm->loc), ce_bool(true, arm->loc), arm->loc));
                for (int b = 0; b < first.len; b++)
                    for (int j = 0; j < bk.len; j++)
                        if (bk.data[j].name == first.data[b].name)
                            vec_push(hit, cs_assign(ce_var(vars[b], arm->loc), bk.data[j].value, arm->loc));
                CStmt *t = cs_new(CS_IF, arm->loc);
                CExpr *nm = ce_not(ce_var(m, arm->loc));
                t->e = ck ? ce_and(nm, ck) : nm;
                t->body = hit.data;
                t->nbody = hit.len;
                emit(ctx, t);
            }
            outer_if->e = ce_not(ce_var(done, arm->loc));
            // the shared body runs when one alternative matched
            StmtVec matched = {0};
            ctx->out = &matched;
            CStmt *mif = cs_new(CS_IF, arm->loc);
            mif->e = ce_var(m, arm->loc);
            // (filled below through `inner` being redirected)
            ctx->out = &inner;
            // mark: body is appended under `if (m)` after the guard
            CExpr *g = arm->guard ? check_cond(ctx, arm->guard, "the arm's condition") : NULL;
            int mark = ctx->narrows.len;
            if (arm->guard) narrow_from_cond(ctx, arm->guard, true);
            vec_push(bodyv, cs_assign(ce_var(done, arm->loc), ce_bool(true, arm->loc), arm->loc));
            arm_body(ctx, arm, &bodyv, cv);
            pop_narrows(ctx, mark);
            mif->e = g ? ce_and(ce_var(m, arm->loc), g) : ce_var(m, arm->loc);
            mif->body = bodyv.data;
            mif->nbody = bodyv.len;
            emit(ctx, mif);
            goto arm_done;
        }
        {
            CExpr *g = (arm->guard && !arm_failed) ? check_cond(ctx, arm->guard, "the arm's condition") : NULL;
            if (arm->guard && arm_failed) check_expr(ctx, arm->guard, NULL);
            int mark = ctx->narrows.len;
            if (arm->guard) narrow_from_cond(ctx, arm->guard, true);
            vec_push(bodyv, cs_assign(ce_var(done, arm->loc), ce_bool(true, arm->loc), arm->loc));
            arm_body(ctx, arm, &bodyv, cv);
            pop_narrows(ctx, mark);
            if (g) {
                CStmt *gif = cs_new(CS_IF, arm->loc);
                gif->e = g;
                gif->body = bodyv.data;
                gif->nbody = bodyv.len;
                emit(ctx, gif);
            } else {
                for (int i = 0; i < bodyv.len; i++) emit(ctx, bodyv.data[i]);
            }
            if (!outer_if->e) outer_if->e = ce_not(ce_var(done, arm->loc));
        }
arm_done:
        pop_scope(ctx);
        ctx->out = save;
        outer_if->body = inner.data;
        outer_if->nbody = inner.len;
        emit(ctx, outer_if);
        merged = any_arm ? flow_merge(merged, ctx->flow) : ctx->flow;
        any_arm = true;
        if (!arm->guard && !arm_failed) {
            for (int k = 0; k < arm->npats; k++) {
                if (rows.nrows >= rows_cap) {
                    rows_cap *= 2;
                    TPat ***nr = xalloc(sizeof(TPat **) * (size_t)rows_cap);
                    memcpy(nr, rows.rows, sizeof(TPat **) * (size_t)rows.nrows);
                    rows.rows = nr;
                }
                TPat **row = xalloc(sizeof(TPat *) * 2);
                row[0] = alts[k];
                rows.rows[rows.nrows++] = row;
                if (pat_is_none(alts[k])) none_handled = true;
            }
        }
    }
    ctx->flow = any_arm ? merged : f0;
    if (f0.dead) ctx->flow.dead = true;
    if (!failed) {
        SB missing = {0};
        int count = 0;
        Matrix cur = rows;
        for (int round = 0; round < 6; round++) {
            char **w = witness(&cur, 0);
            if (!w) break;
            if (count == 5) { sb_puts(&missing, ", ..."); break; }
            if (count) sb_puts(&missing, ", ");
            sb_puts(&missing, w[0]);
            count++;
            // add a row that covers this witness's top-level shape, and look for another
            TPat *cover = NULL;
            Type *t = st;
            int n;
            bool complete;
            Ctor *cs = column_ctors(&cur, NULL, t, &n, &complete);
            for (int i = 0; i < n && !cover; i++) {
                Matrix s = specialize(&cur, &cs[i]);
                if (!witness(&s, 0)) continue;
                TPat *p = tp_wild(t);
                switch (cs[i].kind) {
                case CK_ENUM: p->kind = TP_ENUM; p->tag = cs[i].tag; break;
                case CK_BOOL: p->kind = TP_BOOL; p->tag = cs[i].tag; break;
                case CK_NONE: p->kind = TP_NONE; break;
                case CK_SOME: p->kind = TP_SOME; break;
                case CK_LIST: p->kind = TP_LIST; p->var_len = cs[i].at_least; p->prefix = cs[i].tag; break;
                default: p = NULL; break;
                }
                if (p) {
                    p->nsubs = cs[i].arity;
                    p->subs = xalloc(sizeof(TPat *) * (size_t)(cs[i].arity + 1));
                    for (int k = 0; k < cs[i].arity; k++) p->subs[k] = tp_wild(ctor_arg_type(&cs[i], k));
                    cover = p;
                }
            }
            if (!cover) break;
            TPat ***nr = xalloc(sizeof(TPat **) * (size_t)(cur.nrows + 2));
            memcpy(nr, cur.rows, sizeof(TPat **) * (size_t)cur.nrows);
            TPat **row = xalloc(sizeof(TPat *) * 2);
            row[0] = cover;
            nr[cur.nrows] = row;
            cur.rows = nr;
            cur.nrows++;
        }
        if (count) {
            if (strcmp(sb_str(&missing), "_") == 0)
                error_at(loc, "%s do%s not cover every value\nnote: some values match none of the arms (an arm with an `if` covers only what its condition accepts)\nhelp: end with `| _ => ...` to take everything else",
                         what, strncmp(what, "the cases", 9) == 0 ? "" : "es");
            else
                error_at(loc, "%s do%s not cover every value\nnote: nothing matches: %s\nhelp: add an arm for each, or end with `| _ => ...` to take everything else",
                         what, strncmp(what, "the cases", 9) == 0 ? "" : "es", sb_str(&missing));
        }
    }
    if (ctx->flow.dead || true) {
        // reaching here without any arm having run would mean the coverage check was wrong
        CStmt *u = cs_new(CS_IF, loc);
        u->e = ce_not(ce_var(done, loc));
        u->body = xalloc(sizeof(CStmt *));
        u->body[0] = cs_new(CS_UNREACHABLE, loc);
        u->nbody = 1;
        if (ctx->flow.dead) {
            // every arm leaves; nothing after the arms runs
            emit(ctx, cs_new(CS_UNREACHABLE, loc));
        } else emit(ctx, u);
    }
}

void bind_pattern(FnCtx *ctx, Pat *p, CExpr *value, bool fixed) {
    TPat *tp = lower_pat(ctx, p, value->type, false);
    if (tp->failed) return;
    if (!is_irrefutable_quick(tp)) {
        TPat **row = xalloc(sizeof(TPat *) * 2);
        row[0] = tp;
        TPat ***rs = xalloc(sizeof(TPat **));
        rs[0] = row;
        Matrix m = { rs, 1, 1 };
        char **w = witness(&m, 0);
        if (w) {
            // the names are declared all the same, so that the code using them is not reported too
            error_at(p->loc, "this pattern does not match every value, so it cannot be used here\nnote: for example, it does not match `%s`\nhelp: use `case`, which can say what to do with the rest", w[0]);
        }
    }
    if (!has_names(tp)) return;
    CExpr *cond = NULL;
    Binds binds = {0};
    gen_pat(tp, value, &cond, &binds);
    for (int b = 0; b < binds.len; b++) {
        CVar *v = declare_local(ctx, binds.data[b].name, binds.data[b].type, binds.data[b].loc, fixed, true);
        v->used = true;
        if (!fixed) v->mutated = false;
        emit(ctx, cs_let(v, binds.data[b].value, binds.data[b].loc));
    }
}

// ---------------------------------------------------------------- `case` that gives a value

// The type every arm's value is converted to: what the place wants if every value fits it;
// otherwise the values' common type, where whole-number literals take the type of the others.
static Type *case_value_type(FnCtx *ctx, CaseValue *cv) {
    int n = cv->assigns.len;
    for (int i = 0; i < n; i++) if (cv->assigns.data[i]->e->type->kind == TY_ERROR) return NULL;
    for (int i = 0; i < n; i++)
        if (cv->assigns.data[i]->e->type == t_void) {
            error_at(cv->locs.data[i], "this arm gives no value, but the `case` must give one");
            return NULL;
        }
    if (n == 0) return t_void;
    if (cv->expected) {
        bool all = true;
        for (int i = 0; i < n && all; i++) if (!try_coerce(ctx, cv->assigns.data[i]->e, cv->expected)) all = false;
        if (all) return cv->expected;
    }
    // first without the whole-number literals, which then only need to fit
    Type *u = NULL;
    for (int i = 0; i < n; i++) {
        CExpr *v = cv->assigns.data[i]->e;
        if (v->kind == CE_INT) continue;
        Type *nu = u ? unify_types(u, v->type) : v->type;
        if (!nu) { u = NULL; break; }
        u = nu;
    }
    if (u) for (int i = 0; i < n; i++) if (!try_coerce(ctx, cv->assigns.data[i]->e, u)) { u = NULL; break; }
    if (!u) {
        int from = 0;
        for (int i = 0; i < n; i++) {
            CExpr *v = cv->assigns.data[i]->e;
            Type *nu = u ? unify_types(u, v->type) : v->type;
            if (!nu) {
                error_at(cv->locs.data[i], "this arm gives `%s`, but an earlier arm gives `%s`\nnote: every arm of a `case` that gives a value must give the same type",
                         type_str(v->type), type_str(u));
                note_at(cv->locs.data[from], "that arm is here");
                return NULL;
            }
            if (!u || nu != u) from = i;
            u = nu;
        }
    }
    if (u && (u->kind == TY_NONE || u->kind == TY_EMPTY_LIST || u->kind == TY_EMPTY_BRACES)) {
        error_at(cv->locs.data[0], "cannot work out the type this `case` gives\nhelp: give the variable a type, as in `int? x = case ...`");
        return NULL;
    }
    return u;
}

CExpr *check_case_expr(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    push_scope(ctx);
    CExpr *v = check_expr(ctx, e->a, NULL);
    CExpr *r = ce_new(CE_INT, t_error, loc);
    if (v->type->kind == TY_NONE || v->type->kind == TY_EMPTY_LIST || v->type->kind == TY_EMPTY_BRACES) {
        error_at(e->a->loc, "cannot work out the type of the value being matched");
    } else if (v->type->kind != TY_ERROR) {
        CExpr *subj = v;
        if (!(v->kind == CE_VAR && !v->var->alias)) {
            CVar *tmp = new_tmp(ctx, v->type);
            emit(ctx, cs_let(tmp, v, loc));
            subj = ce_var(tmp, loc);
        }
        CaseValue cv = {0};
        cv.expected = expected && expected->kind != TY_PARAM && expected != t_void ? expected : NULL;
        cv.result = new_tmp(ctx, t_error);
        emit(ctx, cs_let(cv.result, NULL, loc));
        int nerr = error_count;
        check_arms(ctx, subj, e->arms, e->narms, loc, "this `case`", &cv);
        Type *u = nerr == error_count ? case_value_type(ctx, &cv) : NULL;
        if (u == t_void) u = cv.expected ? cv.expected : t_int;      // every arm leaves: there is never a value
        if (u) {
            for (int i = 0; i < cv.assigns.len; i++) {
                cv.assigns.data[i]->e = coerce(ctx, cv.assigns.data[i]->e, u, cv.locs.data[i], "the arm's value");
                cv.assigns.data[i]->target->type = u;
            }
            cv.result->type = u;
            r = ce_block(sv, ce_var(cv.result, loc), u, loc);
        }
    }
    pop_scope(ctx);
    ctx->out = save;
    return r;
}

// ---------------------------------------------------------------- `x is P`

// What a pattern test names, kept on the test so that the conditions around it can make the
// names visible where the test is known to be true.
typedef struct {
    CVar **vars; int nvars;
    CVar *opt;          // the variable tested, when it is a T? that the test tells about
    int opt_when;       // 1: it is not none when the test is true; 2: when it is false
} IsInfo;

CVar *lookup_hidden(FnCtx *ctx, const char *name) {
    for (FnCtx *c = ctx; c; c = c->outer)
        for (Scope *s = c->scope; s; s = s->parent)
            for (int i = s->vars.len - 1; i >= 0; i--)
                if (s->vars.data[i]->name == name && s->vars.data[i]->hidden) return s->vars.data[i];
    return NULL;
}

void narrow_is(FnCtx *ctx, Expr *e, bool truth) {
    IsInfo *info = e->info;
    if (!info) return;
    if (truth)
        for (int i = 0; i < info->nvars; i++) {
            CVar *v = info->vars[i];
            if (!v->hidden) continue;
            Narrow n = { v, NULL, true };
            vec_push(ctx->narrows, n);
            v->hidden = false;
        }
    if (info->opt && info->opt_when == (truth ? 1 : 2)) {
        CVar *v = info->opt;
        Type *cur = v->narrowed ? v->narrowed : v->type;
        if (cur->kind == TY_OPT) push_narrow(ctx, v, cur->elem);
    }
}

static void declare_alts_loosely(FnCtx *ctx, Expr *e) {
    for (int k = 0; k < e->nalts; k++) declare_loosely(ctx, e->alts[k]);
}

CExpr *check_is(FnCtx *ctx, Expr *e) {
    Loc loc = e->loc;
    e->info = NULL;
    CExpr *v;
    if (e->a->kind == E_UNARY && e->a->op == T_BANG) {
        // `!x is P` is `(!x) is P`: almost always meant as `!(x is P)`
        CExpr *in = check_expr(ctx, e->a->a, NULL);
        if (in->type->kind == TY_ERROR) { declare_alts_loosely(ctx, e); return in; }
        if (in->type != t_bool) {
            error_at(e->a->loc, "`!` applies only to the value after it, and that is a `%s`, not a `bool`\nhelp: to test that the pattern does not match, write `!(x is ...)`", type_str(in->type));
            declare_alts_loosely(ctx, e);
            return ce_new(CE_INT, t_error, loc);
        }
        v = ce_not(in);
    } else v = check_expr(ctx, e->a, NULL);
    if (v->type->kind == TY_ERROR) { declare_alts_loosely(ctx, e); return v; }
    if (v->type->kind == TY_NONE || v->type->kind == TY_EMPTY_LIST || v->type->kind == TY_EMPTY_BRACES) {
        error_at(e->a->loc, "cannot work out the type of the value being tested");
        declare_alts_loosely(ctx, e);
        return ce_new(CE_INT, t_error, loc);
    }
    TPat **tps = xalloc(sizeof(TPat *) * (size_t)e->nalts);
    bool failed = false;
    for (int k = 0; k < e->nalts; k++) {
        tps[k] = lower_pat(ctx, e->alts[k], v->type, false);
        if (tps[k]->failed) failed = true;
    }
    if (failed) { declare_alts_loosely(ctx, e); return ce_new(CE_INT, t_error, loc); }
    IsInfo *info = xalloc(sizeof *info);
    if (e->nalts == 1 && e->a->kind == E_IDENT && v->kind == CE_VAR && v->var->type && v->var->type->kind == TY_OPT && !v->var->alias &&
        (tps[0]->kind == TP_SOME || tps[0]->kind == TP_NONE)) {
        info->opt = v->var;
        info->opt_when = tps[0]->kind == TP_SOME ? 1 : 2;
    }
    StmtVec pre = {0};
    CExpr *subj = v;
    if (!(v->kind == CE_VAR && !v->var->alias)) {
        CVar *tmp = new_tmp(ctx, v->type);
        vec_push(pre, cs_let(tmp, v, loc));
        subj = ce_var(tmp, loc);
    }
    // the names are declared where the test is, and known only where it is true
    Binds first = {0};
    CExpr *c0 = NULL;
    gen_pat(tps[0], subj, &c0, &first);
    info->vars = xalloc(sizeof(CVar *) * (size_t)(first.len + 1));
    for (int b = 0; b < first.len; b++) {
        CVar *bv = declare_local(ctx, first.data[b].name, first.data[b].type, first.data[b].loc, true, true);
        bv->cname = xfmt("v_%s_%d", bv->name, bv->id);
        bv->used = true;
        bv->hidden = true;
        emit(ctx, cs_let(bv, NULL, first.data[b].loc));
        info->vars[info->nvars++] = bv;
    }
    // with alternatives, the first one that matches gives the names: `c0 && {sets} || c1 && {sets} ...`
    CExpr *r = NULL;
    for (int k = 0; k < e->nalts; k++) {
        Binds bk = first;
        CExpr *ck = c0;
        if (k > 0) {
            bk = (Binds){0};
            ck = NULL;
            gen_pat(tps[k], subj, &ck, &bk);
            bool same = bk.len == first.len;
            for (int b = 0; same && b < first.len; b++) {
                bool found = false;
                for (int j = 0; j < bk.len; j++)
                    if (bk.data[j].name == first.data[b].name) { found = bk.data[j].type == first.data[b].type; break; }
                if (!found) same = false;
            }
            if (!same) {
                error_at(e->alts[k]->loc, "every alternative of a pattern test must name the same variables, with the same types");
                continue;
            }
        }
        StmtVec sets = {0};
        for (int b = 0; b < first.len; b++)
            for (int j = 0; j < bk.len; j++)
                if (bk.data[j].name == first.data[b].name)
                    vec_push(sets, cs_assign(ce_var(info->vars[b], bk.data[j].loc), bk.data[j].value, bk.data[j].loc));
        CExpr *t = ck;
        if (sets.len) {
            CExpr *blk = ce_block(sets, ce_bool(true, loc), t_bool, loc);
            blk->index = PAT_BIND;
            t = t ? ce_and(t, blk) : blk;
        }
        if (!t) t = ce_bool(true, loc);
        if (!r) r = t;
        else {
            CExpr *o = ce_new(CE_OR, t_bool, loc);
            o->a = r;
            o->b = t;
            r = o;
        }
    }
    if (!r) r = ce_bool(false, loc);
    if (pre.len) r = ce_block(pre, r, t_bool, loc);
    r->loc = loc;
    e->info = info;
    return r;
}
