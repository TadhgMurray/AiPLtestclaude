// Checker, part 4: calls, creating values of declared types, lambdas, comprehensions.
#include "check.h"

static CExpr *ce_error(Loc loc) { return ce_new(CE_INT, t_error, loc); }

static bool inside_type(FnCtx *ctx, Type *owner) {
    for (FnCtx *c = ctx; c; c = c->outer)
        if (c->this_type && c->this_type->decl == owner->decl) return true;
    return false;
}

// ---------------------------------------------------------------- working out type placeholders

static bool needs_context(Expr *e) {
    return e->kind == E_LAMBDA || e->kind == E_NONE || (e->kind == E_LIST && e->nitems == 0) ||
           (e->kind == E_BRACES && e->nitems == 0) || e->kind == E_TYPENAME;
}

static bool unify(Type *t, Type *a, Type **tps, Type **bound, int n) {
    if (!t || !a) return true;
    if (t->kind == TY_PARAM) {
        for (int i = 0; i < n; i++) {
            if (tps[i] != t) continue;
            if (a->kind == TY_NONE || a->kind == TY_EMPTY_LIST || a->kind == TY_EMPTY_BRACES || a->kind == TY_ERROR || a == t_void) return true;
            if (!bound[i]) { bound[i] = a; return true; }
            if (bound[i] == a) return true;
            Type *u = unify_types(bound[i], a);
            if (u) { bound[i] = u; return true; }
            return false;
        }
        return true;
    }
    if (!type_has_param(t)) return true;
    if (t->kind == TY_OPT && a->kind != TY_OPT) return unify(t->elem, a, tps, bound, n);
    // (a list written out where an array is expected becomes one: its elements say what the placeholder is)
    if (t->kind == TY_ARRAY && (a->kind == TY_ARRAY || a->kind == TY_LIST)) return unify(t->elem, a->elem, tps, bound, n);
    if (t->kind != a->kind) return true;
    switch (t->kind) {
    case TY_LIST: case TY_SET: case TY_OPT: case TY_STREAM: case TY_MUTEX: case TY_ATOMIC: case TY_TASK: case TY_CHANNEL:
        return unify(t->elem, a->elem, tps, bound, n);
    case TY_MAP:
        return unify(t->elem, a->elem, tps, bound, n) && unify(t->val, a->val, tps, bound, n);
    case TY_TUPLE: case TY_FUNC:
        if (t->nargs != a->nargs) return true;
        for (int i = 0; i < t->nargs; i++) if (!unify(t->args[i], a->args[i], tps, bound, n)) return false;
        return t->kind == TY_TUPLE || unify(t->ret, a->ret, tps, bound, n);
    case TY_STRUCT: case TY_CLASS: case TY_ENUM:
        if (t->decl != a->decl) return true;
        for (int i = 0; i < t->nargs; i++) if (!unify(t->args[i], a->args[i], tps, bound, n)) return false;
        return true;
    default:
        return true;
    }
}

// items[i] is the argument for parameter i (NULL when absent); pre[i] may already hold a checked argument.
// Set while the case of an enum is named without `(...)`, so that the help shows that form.
static bool infer_bare_case;

static bool infer_generic(FnCtx *ctx, Type **tps, TParam *tdecls, int ntps, Module *dmod,
                          Type **ptypes, bool *prefs, Expr **items, CExpr **pre, int nparams,
                          TypeExpr **explicit_targs, int nexplicit,
                          Type *ret_templ, Type *expected, Type **bound, Loc loc, const char *name) {
    for (int i = 0; i < ntps; i++) bound[i] = NULL;
    if (nexplicit) {
        if (nexplicit != ntps) {
            error_at(loc, "`%s` takes %d type argument%s, but %d %s given", name, ntps, ntps == 1 ? "" : "s", nexplicit, nexplicit == 1 ? "was" : "were");
            return false;
        }
        for (int i = 0; i < ntps; i++) {
            bound[i] = resolve_type(ctx->mod, ctx->tbinds, explicit_targs[i]);
            if (bound[i]->kind == TY_ERROR) return false;
        }
    } else {
        bool ok = true;
        for (int i = 0; i < nparams; i++)
            if (pre[i] && !unify(ptypes[i], pre[i]->full ? pre[i]->full : pre[i]->type, tps, bound, ntps)) ok = false;
        for (int i = 0; i < nparams; i++) {
            if (pre[i] || !items[i] || needs_context(items[i])) continue;
            Type *pt = type_subst(ptypes[i], tps, bound, ntps);
            if (!type_has_param(pt)) continue;
            pre[i] = (prefs && prefs[i]) ? check_place(ctx, items[i], true, "pass with `ref`") : check_expr(ctx, items[i], NULL);
            if (pre[i]->type->kind == TY_ERROR) return false;
            if (!unify(ptypes[i], pre[i]->full ? pre[i]->full : pre[i]->type, tps, bound, ntps)) {
                error_at(items[i]->loc, "this argument is `%s`, which does not fit with the other arguments of `%s`", type_str(pre[i]->type), name);
                return false;
            }
        }
        for (int i = 0; i < nparams; i++)
            if (pre[i] && pre[i]->type->kind == TY_ERROR) return false;      // said already, or not known (an uncalled function)
        for (int i = 0; i < nparams; i++) {
            if (pre[i] || !items[i] || !needs_context(items[i])) continue;
            Type *pt = type_subst(ptypes[i], tps, bound, ntps);
            if (items[i]->kind == E_LAMBDA) {
                if (!type_has_param(pt)) continue;
                pre[i] = check_lambda(ctx, items[i], pt);
            } else {
                if (!type_has_param(pt)) continue;
                pre[i] = check_expr(ctx, items[i], NULL);
            }
            if (pre[i]->type->kind == TY_ERROR) return false;
            if (!unify(ptypes[i], pre[i]->full ? pre[i]->full : pre[i]->type, tps, bound, ntps)) ok = false;
        }
        if (expected && ret_templ) {
            Type *ex = expected;
            if (ex->kind == TY_OPT && ret_templ->kind != TY_OPT) ex = ex->elem;
            Type *saved[32];
            for (int i = 0; i < ntps && i < 32; i++) saved[i] = bound[i];
            unify(ret_templ, ex, tps, bound, ntps);
            for (int i = 0; i < ntps && i < 32; i++) if (saved[i]) bound[i] = saved[i];
        }
        if (!ok) {
            error_at(loc, "the arguments of `%s` do not agree on what type to use", name);
            return false;
        }
    }
    for (int i = 0; i < ntps; i++) {
        if (!bound[i]) {
            if (tdecls[i].said) {}
            else if (tdecls[i].param)
                error_at(loc, "cannot work out the type of `%s` in this call of `%s`\nnote: a parameter written without its type has the type of what each call gives it\nhelp: give it a value whose type is known, as in `int[] none_yet = [];`, or write the type of `%s` where `%s` is declared",
                         tdecls[i].param, name, tdecls[i].param, name);
            else if (!ctx->mod->is_lib)
                error_at(loc, "cannot work out the type for `%s` in `%s` from this use\nhelp: give it values whose types are known, as in `int[] none_yet = [];`", tdecls[i].name, name);
            else
                error_at(loc, "cannot work out the type for `%s` in `%s` from this use\nhelp: write it out, as in `%s[...]%s`", tdecls[i].name, name, name, infer_bare_case ? "" : "(...)");
            return false;
        }
    }
    return true;
}

// ---------------------------------------------------------------- arguments

static void check_ref_exclusive(FnCtx *ctx, Expr *call, CExpr **args, bool *refs, int nargs, int shift, Expr *recv_ast, CExpr *recv, bool recv_is_place) {
    (void)ctx;
    for (int i = 0; i < nargs; i++) {
        if (!refs[i] || !args[i] || args[i]->type->kind == TY_ERROR) continue;
        CVar *root = place_root(args[i]);
        if (!root) continue;
        if (root->is_global) {
            error_at(args[i]->loc, "the global `%s` cannot be passed with `ref`\nhelp: copy it into a local variable first", root->name);
            continue;
        }
        if (root->is_tmp || !*root->name) continue;
        for (int k = 0; k < call->nitems; k++) {
            if (k + shift == i) continue;
            if (expr_mentions(call->items[k], root->name)) {
                error_at(call->items[k]->loc, "`%s` is passed with `ref` in this call, so it cannot also be used elsewhere in the same call", root->name);
                break;
            }
        }
        if (recv_ast && !(shift && i == 0) && expr_mentions(recv_ast, root->name))
            error_at(args[i]->loc, "`%s` is passed with `ref` to a method called on it", root->name);
    }
    if (recv && recv_is_place) {
        CVar *root = place_root(recv);
        if (root && !root->is_tmp && *root->name) {
            for (int k = 0; k < call->nitems; k++)
                if (call->refs && call->refs[k] && expr_mentions(call->items[k], root->name))
                    error_at(call->items[k]->loc, "`%s` is passed with `ref` to a method called on it", root->name);
        }
    }
}

// Is `p` a place whose change goes through `m[k]` (and so may add `k` to `m`)?
static bool adds_key(CExpr *p) {
    for (;;) {
        switch (p->kind) {
        case CE_MAP_GET: if (p->empty) return true; p = p->a; break;
        case CE_FIELD: if (p->a->type->kind == TY_CLASS) return false; p = p->a; break;
        case CE_INDEX: case CE_TUPLE_GET: case CE_OPT_GET: p = p->a; break;
        default: return false;
        }
    }
}
static bool mentions_var(CExpr *e, CVar *v) {
    if (!e) return false;
    if (e->kind == CE_VAR && e->var == v) return true;
    if (mentions_var(e->a, v) || mentions_var(e->b, v) || mentions_var(e->c, v)) return true;
    for (int i = 0; i < e->nargs; i++) if (mentions_var(e->args[i], v)) return true;
    if (e->kind == CE_BLOCK) return true;       // (statements: taken as naming it)
    return false;
}
static bool runs_code(CExpr *e) {
    if (!e) return false;
    switch (e->kind) {
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_CLOSURE: case CE_NEW: case CE_BLOCK: case CE_INTR: return true;
    default: break;
    }
    if (runs_code(e->a) || runs_code(e->b) || runs_code(e->c)) return true;
    for (int i = 0; i < e->nargs; i++) if (runs_code(e->args[i])) return true;
    return false;
}

// `m[k].push(f())`, and every other change through `m[k]` that takes more arguments: when
// working out an argument could change `m` (it runs code, and `m` is global, inside an
// object, or named in it), the entry is not looked at across that. The keys are worked out
// and a missing key is added first, in the order written, then the arguments, and only
// then is the entry found again and changed (SPEC 8.1).
static CExpr *keep_place_order(FnCtx *ctx, CExpr *c) {
    if (c->type->kind == TY_ERROR || c->nargs < 2 || !adds_key(c->args[0])) return c;
    CVar *root = place_root(c->args[0]);
    bool far = !root || root->is_global || place_through_object(c->args[0]);
    bool danger = false;
    for (int i = 1; i < c->nargs; i++)
        if (runs_code(c->args[i]) && (far || mentions_var(c->args[i], root))) danger = true;
    if (!danger) return c;
    StmtVec sv = {0}, *save = ctx->out;
    ctx->out = &sv;
    c->args[0] = stabilize_place(ctx, c->args[0]);
    CExpr *touch = ce_copy(c->args[0]);
    vec_push(sv, cs_expr(touch));             // a missing key is added here
    for (int i = 1; i < c->nargs; i++)
        if (!(c->refs && c->refs[i]) && !is_pure(c->args[i])) c->args[i] = to_tmp(ctx, c->args[i]);
    ctx->out = save;
    return ce_block(sv, c, c->type, c->loc);
}

// Fits an argument to its parameter. When it does not fit, the message is followed by
// where the parameter is declared.
static CExpr *arg_fit(FnCtx *ctx, FuncDecl *d, int i, CExpr *v, Type *pt, Loc loc, const char *pname) {
    int nerr = error_count;
    CExpr *r = coerce(ctx, v, pt, loc, xfmt("the argument for `%s`", pname));
    if (error_count != nerr && d && !d->is_lib) note_at(d->params[i].loc, "the parameter `%s` is declared here", pname);
    return r;
}

static CExpr *finish_arg(FnCtx *ctx, FuncDecl *d, int i, Type *pt, bool isref, Expr *ast, bool given_ref, CExpr *pre, Loc loc) {
    const char *pname = d ? d->params[i].name : "the parameter";
    if (ast && isref && !given_ref)
        error_at(ast->loc, "`%s` is a `ref` parameter\nhelp: write `ref` before this argument, to show at the call that it may be changed", pname);
    if (ast && !isref && given_ref)
        error_at(ast->loc, "`%s` is not a `ref` parameter\nhelp: remove `ref`", pname);
    if (pre) {
        if (isref) {
            if (pre->type != pt && pre->type->kind != TY_ERROR)
                error_at(pre->loc, "a `ref` argument must be exactly `%s`, but this is `%s`", type_str(pt), type_str(pre->type));
            else if (pre->type->kind != TY_ERROR) map_change(ctx, pre);     // `ref m[k]`: a missing key gets the empty value first
            return pre;
        }
        return arg_fit(ctx, d, i, pre, pt, pre->loc, pname);
    }
    if (ast) {
        if (isref) {
            CExpr *p = check_place(ctx, ast, true, "pass with `ref`");
            if (p->kind == CE_VAR && p->var->narrowed) p->var->narrowed = NULL;     // the call may set it to `none`
            if (p->type != pt && p->type->kind != TY_ERROR)
                error_at(ast->loc, "a `ref` argument must be exactly `%s`, but this is `%s`", type_str(pt), type_str(p->type));
            else if (p->type->kind != TY_ERROR) map_change(ctx, p);       // `ref m[k]`: a missing key gets the empty value first
            return p;
        }
        return arg_fit(ctx, d, i, check_expr(ctx, ast, pt), pt, ast->loc, pname);
    }
    if (d && d->params[i].def) {
        Module *save = ctx->mod;
        ctx->mod = d->module;
        CExpr *v = check_expr_to(ctx, d->params[i].def, pt, "the default value");
        ctx->mod = save;
        return v;
    }
    (void)loc;
    return NULL;
}

// The arguments of a call that was refused are still checked, for mistakes of their own.
// While they are, a lambda is not asked for the parameter types the call would have given it.
static int refused_calls;
static void check_refused_args(FnCtx *ctx, Expr **items, int n) {
    refused_calls++;
    for (int i = 0; i < n; i++) check_expr(ctx, items[i], NULL);
    refused_calls--;
}

// Call the function or method declared by `d`.
//   owner: the type, for a method (then `first` is the receiver)
//   first without owner: an already-checked first argument (a library function used as a method)
static CExpr *call_function(FnCtx *ctx, FuncDecl *d, Type *owner, CExpr *first, Expr *recv_ast, bool static_call,
                            Expr *call, Type *expected, TypeExpr **targs, int ntargs) {
    Loc loc = call->loc;
    int np = d->nparams;
    int shift = (first && !owner) ? 1 : 0;
    int given = call->nitems + shift;
    if (ctx->in_global_init && !d->is_lib) {
        error_at(loc, "a global's starting value may use only literals, operators and earlier globals, not a call to `%s`", d->name);
        return ce_error(loc);
    }
    if (d->is_private) {
        bool ok = owner ? inside_type(ctx, owner) : d->module == ctx->mod;
        if (!ok) { error_at(loc, "`%s` is private", d->name); return ce_error(loc); }
    }
    int required = 0;
    for (int i = 0; i < np; i++) if (!d->params[i].def) required = i + 1;
    if (given > np || given < required) {
        int want = np - shift, have = call->nitems;
        if (required == np) error_at(loc, "`%s` takes %d argument%s, but %d %s given", d->name, want, want == 1 ? "" : "s", have, have == 1 ? "was" : "were");
        else error_at(loc, "`%s` takes %d to %d arguments, but %d %s given", d->name, required - shift, want, have, have == 1 ? "was" : "were");
        note_at(d->loc, "`%s` is declared here", d->name);
        check_refused_args(ctx, call->items, call->nitems);
        return ce_error(loc);
    }
    Expr **items = xalloc(sizeof(Expr *) * (size_t)(np + 1));
    CExpr **pre = xalloc(sizeof(CExpr *) * (size_t)(np + 1));
    bool *prefs = xalloc(sizeof(bool) * (size_t)(np + 1));
    for (int i = 0; i < np; i++) prefs[i] = d->params[i].is_ref;
    if (shift) pre[0] = first;
    for (int i = 0; i < call->nitems; i++) items[i + shift] = call->items[i];
    Func *f;
    if (ntargs && !ctx->mod->is_lib && d->ntparams) {
        error_at(loc, "a call does not write types: they are worked out from the arguments\nhelp: write `%s(...)`", d->name);
        check_refused_args(ctx, call->items, call->nitems);
        return ce_error(loc);
    }
    if (d->ntparams == 0) {
        if (ntargs) { error_at(loc, "`%s` does not take type arguments", d->name); return ce_error(loc); }
        f = owner ? method_instance(owner, d, NULL, 0) : func_instance(d, NULL, 0);
    } else {
        Type **tps, **ptypes, *ret;
        Type *bound[32];
        if (d->ntparams > 32) { error_at(loc, "too many type placeholders"); return ce_error(loc); }
        func_template(d, owner, &tps, &ptypes, &ret);
        if (!infer_generic(ctx, tps, d->tparams, d->ntparams, d->module, ptypes, prefs, items, pre, np, targs, ntargs, ret, expected, bound, loc, d->name)) {
            refused_calls++;
            for (int i = 0; i < np; i++) if (!pre[i] && items[i]) check_expr(ctx, items[i], NULL);
            refused_calls--;
            return ce_error(loc);
        }
        f = owner ? method_instance(owner, d, bound, d->ntparams) : func_instance(d, bound, d->ntparams);
        if (!f->inst_at.line && f->state == 0) { f->inst_at = loc; f->inst_by = ctx->fn; }
    }
    if (!f->ret && !func_ret_known(f, ctx->fn, loc)) {
        for (int i = 0; i < np; i++) if (!pre[i] && items[i]) check_expr(ctx, items[i], NULL);
        return ce_error(loc);
    }
    int extra = owner ? 1 : 0;
    CExpr *c = ce_new(CE_CALL, f->ret, loc);
    c->fn = f;
    c->nargs = np + extra;
    c->args = xalloc(sizeof(CExpr *) * (size_t)(np + extra + 1));
    c->refs = xalloc(sizeof(bool) * (size_t)(np + extra + 1));
    bool bad = false;
    for (int i = 0; i < np; i++) {
        bool given_ref = items[i] && call->refs && i - shift >= 0 && call->refs[i - shift];
        if (shift && i == 0) given_ref = f->params[0]->is_ref;
        CExpr *a = finish_arg(ctx, d, i, f->params[i]->type, f->params[i]->is_ref, (shift && i == 0) ? NULL : items[i], given_ref, pre[i], loc);
        if (!a) { bad = true; continue; }
        if (a->type->kind == TY_ERROR) bad = true;
        c->args[i + extra] = a;
        c->refs[i + extra] = f->params[i]->is_ref;
    }
    if (bad) return ce_error(loc);
    bool recv_place = false;
    if (owner) {
        CExpr *recv = first;
        if (owner->kind == TY_CLASS) {
            if (!(d->is_ctor && recv->kind == CE_INT)) recv = coerce(ctx, recv, owner, loc, "the object the method is called on");
            if (f->slot >= 0 && !static_call) c->kind = CE_CALL_VIRT;
        } else if (owner->kind == TY_STRUCT) {
            if (f != ctx->fn) ensure_checked(f);
            bool mutates = f->mutates_this || (f->state == 1 && f != ctx->fn);
            if (mutates) {
                if (!require_writable(ctx, recv, loc, xfmt("call `%s`, which changes it, on", d->name), false)) return ce_error(loc);
                c->by_copy = true;      // the receiver is written back if it had to be copied
            }
            recv_place = true;
        }
        c->args[0] = recv;
    }
    check_ref_exclusive(ctx, call, c->args + extra, c->refs + extra, np, shift, recv_ast, owner ? c->args[0] : NULL, recv_place);
    if (f == ctx->fn && ctx->dec0 && !ctx->in_contract) return wrap_decreases(ctx, c, loc);     // a call of the function by itself
    if (recv_place && c->by_copy) return keep_place_order(ctx, c);
    return c;
}

// An operator on a value of a user's type is a call of the method the type wrote for it:
// `recv.name(args)`, with arguments that are checked already.
CExpr *call_method_values(FnCtx *ctx, CExpr *recv, const char *name, CExpr **args, int nargs, Loc loc) {
    Method *m = find_method(recv->type, intern(name));
    if (!m) return ce_error(loc);
    Expr *call = xalloc(sizeof *call);
    call->kind = E_CALL;
    call->loc = loc;
    call->nitems = nargs;
    call->items = xalloc(sizeof(Expr *) * (size_t)(nargs + 1));
    for (int i = 0; i < nargs; i++) {
        Expr *a = xalloc(sizeof *a);
        a->kind = E_CORE;
        a->loc = args[i]->loc;
        a->core = args[i];
        call->items[i] = a;
    }
    CExpr *c = call_function(ctx, m->decl, m->owner, recv, NULL, false, call, NULL, NULL, 0);
    CExpr *k = c->kind == CE_BLOCK && c->index == DEC_WRAP ? c->a : c;
    if (k && (k->kind == CE_CALL || k->kind == CE_CALL_VIRT)) k->use_note = true;
    return c;
}

// A function that tests a `requires` when it starts, and is called by name: it takes the place
// of the call from cs_tr.req on its way in (CS_REQ_TAKE), so that a stop there can name the call.
// (A generator tests its `requires` later than its call; a lambda and foreign code are not called this way.)
bool req_tested(Func *f) {
    if (f->is_generator || f->is_lambda || (f->decl && f->decl->foreign)) return false;
    for (int i = 0; i < f->nreq; i++) if (!f->req[i]->proved || opt_checked) return true;
    return false;
}

// A call that may fail the `requires` its callee tests notes its place just before the call,
// with or without `--trace`. A call where the prover showed the `requires` costs nothing.
bool req_noted(CExpr *e) {
    Func *f = e->fn;
    if (!f || e->req_shown == 1) return false;
    if (e->kind != CE_CALL && !(e->kind == CE_CALL_VIRT && !f->has_overrides)) return false;
    return req_tested(f);
}

static CExpr *call_closure(FnCtx *ctx, CExpr *callee, Expr *call) {
    Loc loc = call->loc;
    Type *ft = callee->type;
    if (ft->kind == TY_ERROR) { check_refused_args(ctx, call->items, call->nitems); return callee; }
    if (ft->kind == TY_PY) return py_call(ctx, callee, call);
    if (ft->kind != TY_FUNC) {
        error_at(loc, "this is a `%s`, not a function, so it cannot be called", type_str(ft));
        check_refused_args(ctx, call->items, call->nitems);
        return ce_error(loc);
    }
    if (call->nitems != ft->nargs) {
        error_at(loc, "this function value takes %d argument%s, but %d %s given", ft->nargs, ft->nargs == 1 ? "" : "s", call->nitems, call->nitems == 1 ? "was" : "were");
        return ce_error(loc);
    }
    CExpr *c = ce_new(CE_CALL_CLOSURE, ft->ret, loc);
    c->a = callee;
    c->nargs = call->nitems;
    c->args = xalloc(sizeof(CExpr *) * (size_t)(call->nitems + 1));
    for (int i = 0; i < call->nitems; i++) {
        if (call->refs && call->refs[i]) error_at(call->items[i]->loc, "a function value cannot take `ref` arguments");
        c->args[i] = check_expr_to(ctx, call->items[i], ft->args[i], "the argument");
    }
    return c;
}

// ---------------------------------------------------------------- built-in functions

static const struct { const char *name; const char *cfn; int nargs; } cmath_tab[] = {
    { "__sqrt", "sqrt", 1 }, { "__sin", "sin", 1 }, { "__cos", "cos", 1 }, { "__tan", "tan", 1 },
    { "__asin", "asin", 1 }, { "__acos", "acos", 1 }, { "__atan", "atan", 1 }, { "__exp", "exp", 1 },
    { "__log", "log", 1 }, { "__log2", "log2", 1 }, { "__log10", "log10", 1 }, { "__floor", "floor", 1 },
    { "__ceil", "ceil", 1 }, { "__round", "round", 1 }, { "__trunc", "trunc", 1 }, { "__fabs", "fabs", 1 },
    { "__pow", "pow", 2 }, { "__atan2", "atan2", 2 }, { "__fmod", "fmod", 2 },
};

static bool arity(Expr *call, int n, const char *name) {
    if (call->nitems == n) return true;
    error_at(call->loc, "`%s` takes %d argument%s, but %d %s given", name, n, n == 1 ? "" : "s", call->nitems, call->nitems == 1 ? "was" : "were");
    return false;
}

// Returns NULL when `name` is not a built-in function.
static CExpr *check_builtin(FnCtx *ctx, const char *name, Expr *call) {
    Loc loc = call->loc;
    if (strcmp(name, "print") == 0 || strcmp(name, "write") == 0 || strcmp(name, "eprint") == 0) {
        int op = name[0] == 'p' ? I_PRINT : name[0] == 'e' ? I_EPRINT : I_WRITE;
        if (call->nitems == 0) return ce_intr(op, t_void, loc, 1, ce_str("", 0, loc));
        if (call->nitems > 1) {
            error_at(loc, "`%s` takes one value, but %d were given\nhelp: put them in one text, as in `%s(\"{a} {b}\")`", name, call->nitems, name);
            check_refused_args(ctx, call->items, call->nitems);
            return ce_error(loc);
        }
        CExpr *a = check_expr(ctx, call->items[0], NULL);
        if (a->type->kind == TY_ERROR) return a;
        if (a->type == t_void) { error_at(call->items[0]->loc, "this gives no value, so there is nothing to print"); return ce_error(loc); }
        if (a->type->kind == TY_EMPTY_LIST) a = coerce(ctx, a, type_list(t_int), loc, NULL);
        if (a->type->kind == TY_EMPTY_BRACES) a = coerce(ctx, a, type_set(t_int), loc, NULL);
        if (a->type->kind == TY_NONE) a = coerce(ctx, a, type_opt(t_int), loc, NULL);
        return ce_intr(op, t_void, loc, 1, show_expr(ctx, a, loc));
    }
    if (strcmp(name, "len") == 0) {
        if (!arity(call, 1, name)) return ce_error(loc);
        CExpr *a = check_expr(ctx, call->items[0], NULL);
        Type *t = a->type;
        if (t->kind == TY_ERROR) return a;
        if (t->kind == TY_EMPTY_LIST || t->kind == TY_EMPTY_BRACES) return ce_int(0, t_int, loc);
        if (t->kind == TY_PY) return ce_intr(I_PY_LEN, t_int, loc, 1, a);
        if (type_provides(t, BI_SIZED))
            return bi_use(t, BI_SIZED, call->items[0]->loc) ? call_method_values(ctx, a, "len", NULL, 0, loc) : ce_error(loc);
        if (type_is_user(t)) {
            error_at(call->items[0]->loc, "`len` needs a list, string, map, set or range, but this is `%s`%s", type_str(t), bi_hint(t, BI_SIZED, "`len(...)`"));
            return ce_error(loc);
        }
        if (t->kind == TY_ARRAY) {
            // part of the type: a number, not a question asked when the program runs
            if (!is_pure(a)) emit(ctx, cs_expr(a));
            return ce_int(t->alen, t_int, loc);
        }
        if (t->kind != TY_LIST && t->kind != TY_STRING && t->kind != TY_MAP && t->kind != TY_SET && t->kind != TY_RANGE) {
            error_at(call->items[0]->loc, "`len` needs a list, array, string, map, set or range, but this is `%s`", type_str(t));
            return ce_error(loc);
        }
        return ce_intr(I_LEN, t_int, loc, 1, a);
    }
    if (strcmp(name, "list") == 0) {
        if (!arity(call, 1, name)) return ce_error(loc);
        CExpr *a = check_expr(ctx, call->items[0], NULL);
        if (a->type->kind == TY_ERROR) return a;
        if (a->type->kind == TY_LIST) return a;
        if (a->type->kind != TY_ARRAY) {
            error_at(call->items[0]->loc, "`list` makes a list from an array, but this is `%s`", type_str(a->type));
            return ce_error(loc);
        }
        return array_to_list(ctx, a, loc);
    }
    if (strcmp(name, "abs") == 0) {
        if (!arity(call, 1, name)) return ce_error(loc);
        CExpr *a = check_expr(ctx, call->items[0], NULL);
        if (a->type->kind == TY_ERROR) return a;
        if (!type_is_number(a->type)) { error_at(call->items[0]->loc, "`abs` needs a number, but this is `%s`", type_str(a->type)); return ce_error(loc); }
        return ce_intr(I_ABS, a->type, loc, 1, a);
    }
    if (strcmp(name, "parse_int") == 0 || strcmp(name, "parse_float") == 0) {
        if (!arity(call, 1, name)) return ce_error(loc);
        bool is_int = name[6] == 'i';
        CExpr *text = check_expr_to(ctx, call->items[0], t_string, "the text to read a number from");
        return ce_intr(is_int ? I_PARSE_INT : I_PARSE_FLOAT, type_opt(is_int ? t_int : t_float), loc, 1, text);
    }
    if (strcmp(name, "read_line") == 0) {
        if (!arity(call, 0, name)) return ce_error(loc);
        return ce_intr(I_READ_LINE, type_opt(t_string), loc, 0);
    }
    if (strcmp(name, "read_all") == 0) {
        if (!arity(call, 0, name)) return ce_error(loc);
        return ce_intr(I_READ_ALL, t_string, loc, 0);
    }
    if (strcmp(name, "__py_import") == 0 && ctx->in_global_init && call->nitems == 1 && call->items[0]->kind == E_STR) {
        CExpr *e = ce_new(CE_INTR, t_py, loc);
        e->op = I_PY_IMPORT;
        e->sval = call->items[0]->parts[0].text;
        e->slen = call->items[0]->parts[0].len;
        return e;
    }
    if (strcmp(name, "__foreign") == 0 && ctx->fn && ctx->fn->decl && ctx->fn->decl->foreign) {
        // the body of a foreign function's wrapper: the call itself
        Func *f = ctx->fn;
        CExpr *e = ce_new(CE_INTR, type_erase(f->ret), loc);   // what foreign code gives back is tested as it becomes the result
        e->op = I_FOREIGN;
        e->fn = f;
        e->nargs = f->nparams;
        e->args = xalloc(sizeof(CExpr *) * (size_t)(f->nparams + 1));
        for (int i = 0; i < f->nparams; i++) { e->args[i] = ce_var(f->params[i], loc); f->params[i]->used = true; }
        return e;
    }
    if (!ctx->mod->is_lib || name[0] != '_' || name[1] != '_') return NULL;
    for (size_t i = 0; i < sizeof cmath_tab / sizeof cmath_tab[0]; i++) {
        if (strcmp(name, cmath_tab[i].name) != 0) continue;
        if (!arity(call, cmath_tab[i].nargs, name)) return ce_error(loc);
        CExpr *e = ce_new(CE_INTR, t_float, loc);
        e->op = I_CMATH;
        e->sval = cmath_tab[i].cfn;
        e->nargs = call->nitems;
        e->args = xalloc(sizeof(CExpr *) * (size_t)(call->nitems + 1));
        for (int k = 0; k < call->nitems; k++) e->args[k] = check_expr_to(ctx, call->items[k], t_float, "the argument");
        return e;
    }
    // the types the table needs, made in the order the entries first use them
    Type *list_byte = type_list(t_byte);
    Type *list_string = type_list(t_string);
    Type *opt_string = type_opt(t_string);
    Type *opt_list_string = type_opt(list_string);
    Type *opt_list_byte = type_opt(list_byte);
    Type *opt_list_int = type_opt(type_list(t_int));
    struct { const char *name; int op; int nargs; Type *a0, *a1, *ret, *a2; } tab[] = {
        { "__str_from_bytes", I_STR_FROM_BYTES, 1, list_byte, NULL, t_string },
        { "__str_bytes", I_STR_BYTES, 1, t_string, NULL, list_byte },
        { "__str_from_char", I_STR_FROM_CHAR, 1, t_char, NULL, t_string },
        { "__str_decode", I_STR_DECODE, 2, t_string, t_int, t_char },
        { "__exit", I_EXIT, 1, t_int, NULL, t_void },
        { "__args", I_ARGS, 0, NULL, NULL, list_string },
        { "__clock", I_CLOCK, 0, NULL, NULL, t_float },
        { "__random", I_RANDOM, 0, NULL, NULL, t_float },
        { "__env", I_ENV, 1, t_string, NULL, opt_string },
        { "__read_file", I_READ_FILE, 1, t_string, NULL, opt_string },
        { "__sleep", I_SLEEP, 1, t_float, NULL, t_void },
        { "__now", I_NOW, 0, NULL, NULL, t_float },
        { "__seed", I_SEED, 1, t_int, NULL, t_void },
        { "__list_dir", I_LIST_DIR, 1, t_string, NULL, opt_list_string },
        { "__append_file", I_APPEND_FILE, 2, t_string, t_string, t_bool },
        { "__file_exists", I_FILE_EXISTS, 1, t_string, NULL, t_bool },
        { "__remove_file", I_REMOVE_FILE, 1, t_string, NULL, t_bool },
        { "__write_file", I_WRITE_FILE, 2, t_string, t_string, t_bool },
        { "__fd_open", I_FD_OPEN, 2, t_string, t_string, t_int },
        { "__fd_read", I_FD_READ, 2, t_int, t_int, opt_list_byte },
        { "__fd_write", I_FD_WRITE, 2, t_int, list_byte, t_bool },
        { "__fd_write_text", I_FD_WRITE_TEXT, 2, t_int, t_string, t_bool },
        { "__fd_seek", I_FD_SEEK, 2, t_int, t_int, t_int },
        { "__fd_tell", I_FD_TELL, 1, t_int, NULL, t_int },
        { "__fd_sync", I_FD_SYNC, 1, t_int, NULL, t_bool },
        { "__fd_close", I_FD_CLOSE, 1, t_int, NULL, t_bool },
        { "__os_error", I_OS_ERROR, 0, NULL, NULL, t_string },
        { "__make_dir", I_MAKE_DIR, 1, t_string, NULL, t_bool },
        { "__proc_run", I_PROC_RUN, 3, t_string, list_string, opt_list_string, t_string },
        { "__proc_start", I_PROC_START, 2, t_string, list_string, opt_list_int },
        { "__proc_wait", I_PROC_WAIT, 1, t_int, NULL, t_int },
    };
    for (size_t i = 0; i < sizeof tab / sizeof tab[0]; i++) {
        if (strcmp(name, tab[i].name) != 0) continue;
        if (!arity(call, tab[i].nargs, name)) return ce_error(loc);
        CExpr *e = ce_new(CE_INTR, tab[i].ret, loc);
        e->op = tab[i].op;
        e->nargs = call->nitems;
        e->args = xalloc(sizeof(CExpr *) * (size_t)(call->nitems + 1));
        if (tab[i].nargs > 0) e->args[0] = check_expr_to(ctx, call->items[0], tab[i].a0, "the argument");
        if (tab[i].nargs > 1) e->args[1] = check_expr_to(ctx, call->items[1], tab[i].a1, "the argument");
        if (tab[i].nargs > 2) e->args[2] = check_expr_to(ctx, call->items[2], tab[i].a2, "the argument");
        return e;
    }
    return NULL;
}

// A call of the library function `name` (a method of text) with these arguments.
static CExpr *prelude_call(const char *name, Type *ret, CExpr *a, CExpr *b, Loc loc) {
    CExpr *c = ce_new(CE_CALL, ret, loc);
    c->fn = func_instance(prelude_func(name), NULL, 0);
    c->nargs = 2;
    c->args = xalloc(sizeof(CExpr *) * 3);
    c->refs = xalloc(sizeof(bool) * 3);
    c->args[0] = a;
    c->args[1] = b;
    return c;
}

// `s.repeat(n)` and `s * n`: n is tested not to be negative, then the library repeats s.
CExpr *text_repeat(FnCtx *ctx, CExpr *s, CExpr *n, Loc loc) {
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    CVar *st = new_tmp(ctx, t_string), *nt = new_tmp(ctx, t_int);
    emit(ctx, cs_let(st, s, loc));
    emit(ctx, cs_let(nt, n, loc));
    CExpr *msg = ce_intr(I_STR_CONCAT, t_string, loc, 2, ce_str("cannot repeat text ", 19, loc),
                         ce_intr(I_STR_CONCAT, t_string, loc, 2, show_expr(ctx, ce_var(nt, loc), loc), ce_str(" times", 6, loc)));
    emit(ctx, cs_check(ce_cmp(OP_GE, ce_var(nt, loc), ce_int(0, t_int, loc), loc), STOP_REPEAT, msg, loc));
    ctx->out = save;
    return ce_block(sv, prelude_call("string_repeat", t_string, ce_var(st, loc), ce_var(nt, loc), loc), t_string, loc);
}

// `s.char_at(i)`: i must be a position in s (as for `s[i]`) where a character starts.
static CExpr *text_char_at(FnCtx *ctx, CExpr *s, CExpr *i, Loc loc) {
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    CVar *st = new_tmp(ctx, t_string), *it = new_tmp(ctx, t_int);
    emit(ctx, cs_let(st, s, loc));
    emit(ctx, cs_let(it, i, loc));
    CVar *bt = new_tmp(ctx, t_byte);
    emit(ctx, cs_let(bt, ce_index(ce_var(st, loc), ce_var(it, loc), t_byte, true, loc), loc));
    // a byte from 128 to 191 continues a character
    CExpr *starts = ce_not(ce_and(ce_cmp(OP_GE, ce_var(bt, loc), ce_int(128, t_byte, loc), loc), ce_cmp(OP_LT, ce_var(bt, loc), ce_int(192, t_byte, loc), loc)));
    CExpr *msg = ce_intr(I_STR_CONCAT, t_string, loc, 2, ce_str("byte ", 5, loc),
                         ce_intr(I_STR_CONCAT, t_string, loc, 2, show_expr(ctx, ce_var(it, loc), loc), ce_str(" is inside a character, not at its start", 40, loc)));
    emit(ctx, cs_check(starts, STOP_CHAR_START, msg, loc));
    ctx->out = save;
    return ce_block(sv, prelude_call("string_char_at", t_char, ce_var(st, loc), ce_var(it, loc), loc), t_char, loc);
}

// Methods of the built-in types.
static CExpr *builtin_method(FnCtx *ctx, CExpr *recv, Expr *recv_ast, const char *name, Expr *call, Type *expected) {
    Loc loc = call->loc;
    Type *t = recv->type;
    const char *kind = NULL;
#define IS(s) (strcmp(name, s) == 0)
#define WRITABLE() do { if (!require_writable(ctx, recv, recv_ast->loc, xfmt("call `%s` on", name), false)) return ce_error(loc); } while (0)
    switch (t->kind) {
    case TY_PY:
        return py_call(ctx, py_attr(recv, name, loc), call);
    case TY_FOREIGN: {
        Sym *ms = mod_lookup_own(t->decl->module, intern(xfmt("%s.%s", t->decl->name, name)));
        if (!ms || ms->kind != SYM_FUNC) {
            error_at(loc, "the import declares no method `%s` for `%s`", name, type_str(t));
            check_refused_args(ctx, call->items, call->nitems);
            return ce_error(loc);
        }
        return call_function(ctx, ms->func, NULL, recv, recv_ast, false, call, expected, NULL, 0);
    }
    case TY_ATOMIC:
        kind = "Atomic";
        if (IS("get")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            return ce_intr(I_ATOMIC_GET, t_int, loc, 1, recv);
        }
        if (IS("add")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            return ce_intr(I_ATOMIC_ADD, t_int, loc, 2, recv, check_expr_to(ctx, call->items[0], t_int, "the amount to add"));
        }
        if (IS("set")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            return ce_intr(I_ATOMIC_SET, t_void, loc, 2, recv, check_expr_to(ctx, call->items[0], t_int, "the new value"));
        }
        break;
    case TY_MUTEX:
        error_at(loc, "a `Mutex` is used through `lock (m) as name { ... }`");
        check_refused_args(ctx, call->items, call->nitems);
        return ce_error(loc);
    case TY_TASK:
        kind = "Task";
        if (IS("join")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            return ce_intr(I_TASK_JOIN, t->elem, loc, 1, recv);
        }
        break;
    case TY_CHANNEL:
        kind = "Channel";
        if (IS("send")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            return ce_intr(I_CHAN_SEND, t_void, loc, 2, recv, check_expr_to(ctx, call->items[0], t->elem, "the value to send"));
        }
        if (IS("receive") || IS("try_receive")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            return ce_intr(IS("receive") ? I_CHAN_RECEIVE : I_CHAN_TRY, type_opt(t->elem), loc, 1, recv);
        }
        if (IS("close")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            return ce_intr(I_CHAN_CLOSE, t_void, loc, 1, recv);
        }
        break;
    case TY_STREAM:
        kind = "seq";
        if (IS("next")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            return ce_intr(I_STREAM_NEXT, type_opt(t->elem), loc, 1, recv);
        }
        break;
    case TY_LIST:
        kind = "list";
        if (IS("push")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            WRITABLE();
            return keep_place_order(ctx, ce_intr(I_LIST_PUSH, t_void, loc, 2, recv, check_expr_to(ctx, call->items[0], t->elem, "the value to add")));
        }
        if (IS("pop")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            WRITABLE();
            return ce_intr(I_LIST_POP, t->elem, loc, 1, recv);
        }
        if (IS("insert")) {
            if (!arity(call, 2, name)) return ce_error(loc);
            WRITABLE();
            CExpr *i = check_expr_to(ctx, call->items[0], t_int, "the position");
            return keep_place_order(ctx, ce_intr(I_LIST_INSERT, t_void, loc, 3, recv, i, check_expr_to(ctx, call->items[1], t->elem, "the value to insert")));
        }
        if (IS("remove_at")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            WRITABLE();
            return keep_place_order(ctx, ce_intr(I_LIST_REMOVE_AT, t->elem, loc, 2, recv, check_expr_to(ctx, call->items[0], t_int, "the position")));
        }
        if (IS("clear")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            WRITABLE();
            return ce_intr(I_LIST_CLEAR, t_void, loc, 1, recv);
        }
        if (IS("contains")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            return ce_intr(I_LIST_CONTAINS, t_bool, loc, 2, recv, check_expr_to(ctx, call->items[0], t->elem, "the value to look for"));
        }
        break;
    case TY_STRING:
        kind = "string";
        if (IS("char_at") || IS("repeat")) {
            // tested here, where it is called, so that a stop names this line
            if (!arity(call, 1, name)) return ce_error(loc);
            CExpr *n = check_expr_to(ctx, call->items[0], t_int, IS("repeat") ? "the repeat count" : "the position");
            if (n->type->kind == TY_ERROR) return n;
            return IS("repeat") ? text_repeat(ctx, recv, n, loc) : text_char_at(ctx, recv, n, loc);
        }
        if (IS("contains")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            return ce_intr(I_STR_CONTAINS, t_bool, loc, 2, recv, check_expr_to(ctx, call->items[0], t_string, "the text to look for"));
        }
        break;
    case TY_MAP:
        kind = "map";
        if (IS("get")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            CExpr *key = check_expr_to(ctx, call->items[0], t->elem, "the key");
            return ce_intr(I_MAP_GETOPT, type_opt(t->val), loc, 2, recv, key);
        }
        if (IS("remove")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            WRITABLE();
            return keep_place_order(ctx, ce_intr(I_MAP_REMOVE, t_void, loc, 2, recv, check_expr_to(ctx, call->items[0], t->elem, "the key")));
        }
        if (IS("clear")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            WRITABLE();
            return ce_intr(I_MAP_CLEAR, t_void, loc, 1, recv);
        }
        if (IS("contains")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            return ce_intr(I_MAP_HAS, t_bool, loc, 2, recv, check_expr_to(ctx, call->items[0], t->elem, "the key"));
        }
        break;
    case TY_SET:
        kind = "set";
        if (IS("add")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            WRITABLE();
            return keep_place_order(ctx, ce_intr(I_SET_ADD, t_void, loc, 2, recv, check_expr_to(ctx, call->items[0], t->elem, "the value to add")));
        }
        if (IS("remove")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            WRITABLE();
            return keep_place_order(ctx, ce_intr(I_MAP_REMOVE, t_void, loc, 2, recv, check_expr_to(ctx, call->items[0], t->elem, "the value to remove")));
        }
        if (IS("clear")) {
            if (!arity(call, 0, name)) return ce_error(loc);
            WRITABLE();
            return ce_intr(I_MAP_CLEAR, t_void, loc, 1, recv);
        }
        if (IS("contains")) {
            if (!arity(call, 1, name)) return ce_error(loc);
            return ce_intr(I_MAP_HAS, t_bool, loc, 2, recv, check_expr_to(ctx, call->items[0], t->elem, "the value to look for"));
        }
        break;
    case TY_EMPTY_LIST: kind = "list"; break;
    case TY_OPT:
        // an optional has the methods the library gives it (`optional_map`, `optional_ok_or`); for
        // any other name the value has to be tested against `none` first, as below
        if (prelude_func(xfmt("optional_%s", name))) kind = "optional";
        break;
    default: break;
    }
#undef IS
#undef WRITABLE
    if (kind) {
        FuncDecl *pf = prelude_func(xfmt("%s_%s", kind, name));
        if (pf && pf->nparams >= 1) {
            if (pf->params[0].is_ref && !require_writable(ctx, recv, recv_ast->loc, xfmt("call `%s` on", name), false)) return ce_error(loc);
            Module *save = ctx->mod;
            (void)save;
            return call_function(ctx, pf, NULL, recv, recv_ast, false, call, expected, NULL, 0);
        }
        near_start(name);
        near_builtin_methods(kind);
        if (strcmp(name, "join") == 0 && t->kind != TY_TASK) error_at(loc, "`%s` has no method named `join`\nnote: `join` waits for a `Task`, the value that `spawn` gives", type_str(t));
        else error_at(loc, "`%s` has no method named `%s`%s", type_str(t), name, member_help(t, name));
    } else if (t->kind == TY_OPT) {
        error_at(loc, "this `%s` may be `none`, so `%s` cannot be called on it yet\nhelp: test it against `none` first, as in `if (x != none) { ... }`", type_str(t), name);
    } else if (t->kind == TY_ARRAY) {
        error_at(loc, "`%s` has no method named `%s`\nnote: an array has no methods: its length never changes\nhelp: `list(...)` gives a list with the same elements", type_str(t), name);
    } else if (strcmp(name, "join") == 0) {
        error_at(loc, "`%s` has no method named `join`\nnote: `join` waits for a `Task`, the value that `spawn` gives", type_str(t));
    } else {
        error_at(loc, "`%s` has no method named `%s`", type_str(t), name);
    }
    check_refused_args(ctx, call->items, call->nitems);
    return ce_error(loc);
}

// ---------------------------------------------------------------- creating declared types

static CExpr *construct_case(FnCtx *ctx, const char *name, const char *qual, TypeExpr **qtargs, int nqtargs,
                             Expr **args, int nargs, bool has_parens, Type *expected, Loc loc) {
    TypeDecl *ed;
    int idx;
    if (!find_case(ctx->mod, name, qual, expected, &ed, &idx, loc, false)) {
        for (int i = 0; i < nargs; i++) check_expr(ctx, args[i], NULL);
        return ce_error(loc);
    }
    CaseDecl *cd = &ed->cases[idx];
    if (!has_parens && cd->nfields) {
        error_at(loc, "the case `%s` carries data\nhelp: write `%s(...)` with its values", name, name);
        return ce_error(loc);
    }
    if (has_parens && cd->nfields == 0) {
        error_at(loc, "the case `%s` carries no data\nhelp: write it without parentheses", name);
        return ce_error(loc);
    }
    if (nargs != cd->nfields) {
        error_at(loc, "the case `%s` carries %d value%s, but %d %s given", name, cd->nfields, cd->nfields == 1 ? "" : "s", nargs, nargs == 1 ? "was" : "were");
        for (int i = 0; i < nargs; i++) check_expr(ctx, args[i], NULL);
        return ce_error(loc);
    }
    CExpr **pre = xalloc(sizeof(CExpr *) * (size_t)(nargs + 1));
    Type *T;
    if (ed->ntparams == 0) {
        if (nqtargs) {
            error_at(loc, "`%s` does not take type arguments", ed->name);
            for (int i = 0; i < nargs; i++) check_expr(ctx, args[i], NULL);
            return ce_error(loc);
        }
        T = type_nominal(ed, NULL, 0);
    } else {
        Type *exp = expected && expected->kind == TY_OPT ? expected->elem : expected;
        if (nqtargs) {
            Type *b[32];
            if (nqtargs != ed->ntparams) {
                error_at(loc, "`%s` takes %d type argument%s, but %d %s given", ed->name, ed->ntparams, ed->ntparams == 1 ? "" : "s", nqtargs, nqtargs == 1 ? "was" : "were");
                for (int i = 0; i < nargs; i++) check_expr(ctx, args[i], NULL);
                return ce_error(loc);
            }
            for (int i = 0; i < nqtargs && i < 32; i++) { b[i] = resolve_type(ctx->mod, ctx->tbinds, qtargs[i]); if (b[i]->kind == TY_ERROR) return ce_error(loc); }
            T = type_nominal(ed, b, nqtargs);
        } else if (exp && exp->kind == TY_ENUM && exp->decl == ed && !type_has_param(exp)) T = exp;
        else {
            Type **tps;
            Type *templ = nominal_template(ed, &tps);
            TypeInfo *ti = type_info(templ);
            Type **ptypes = xalloc(sizeof(Type *) * (size_t)(nargs + 1));
            for (int i = 0; i < nargs; i++) ptypes[i] = ti->cases[idx].fields[i].type;
            Type *bound[32];
            infer_bare_case = !has_parens;
            bool inferred = infer_generic(ctx, tps, ed->tparams, ed->ntparams, ed->module, ptypes, NULL, args, pre, nargs, NULL, 0, templ, exp, bound, loc, name);
            infer_bare_case = false;
            if (!inferred) {
                for (int i = 0; i < nargs; i++) if (!pre[i]) check_expr(ctx, args[i], NULL);
                return ce_error(loc);
            }
            T = type_nominal(ed, bound, ed->ntparams);
        }
    }
    TypeInfo *ti = type_info(T);
    CExpr *c = ce_new(CE_ENUM, T, loc);
    c->index = idx;
    c->nargs = nargs;
    c->args = xalloc(sizeof(CExpr *) * (size_t)(nargs + 1));
    for (int i = 0; i < nargs; i++) {
        Type *ft = ti->cases[idx].fields[i].type;
        const char *what = xfmt("`%s` of `%s`", cd->fields[i].name, name);
        c->args[i] = pre[i] ? coerce(ctx, pre[i], ft, args[i]->loc, what) : check_expr_to(ctx, args[i], ft, what);
        if (c->args[i]->type->kind == TY_ERROR) return ce_error(loc);
    }
    return c;
}

CExpr *check_typename(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    const char *name = e->name, *qual = NULL;
    TypeExpr **qt = NULL;
    int nqt = 0;
    if (e->kind == E_FIELD) {
        if (e->a->kind == E_TYPENAME) { qual = e->a->name; qt = e->a->targs; nqt = e->a->ntargs; }
        else if (e->a->kind == E_IDENT) qual = e->a->name;
        else if (e->a->kind == E_FIELD && e->a->op == 1 && e->a->a->kind == E_IDENT) {
            // module.Enum.Case
            qual = intern(xfmt("%s.%s", e->a->a->name, e->a->name));
            qt = e->a->targs;
            nqt = e->a->ntargs;
        }
        else { error_at(loc, "`%s` is not something that can follow `.` here", name); return ce_error(loc); }
    } else {
        qt = e->targs;
        nqt = e->ntargs;
        Sym *s = mod_lookup(ctx->mod, name);
        if (s && s->kind == SYM_TYPE && s->type->kind != D_ENUM) {
            TypeDecl *ed;
            int idx;
            if (!find_case(ctx->mod, name, NULL, expected, &ed, &idx, loc, true)) {
                if (s->type->kind == D_STRUCT) error_at(loc, "`%s` is a type, not a value\nhelp: create one with `%s{...}`", name, name);
                else error_at(loc, "`%s` is a type, not a value\nhelp: create one with `%s{...}` or `%s(...)`", name, name, name);
                return ce_error(loc);
            }
        } else if (s && s->kind == SYM_TYPE) {
            TypeDecl *ed;
            int idx;
            if (!find_case(ctx->mod, name, NULL, expected, &ed, &idx, loc, true)) {
                error_at(loc, "`%s` is a datatype, not a value\nhelp: name one of its cases, as in `%s.%s`", name, name, s->type->cases[0].name);
                return ce_error(loc);
            }
        }
    }
    return construct_case(ctx, name, qual, qt, nqt, NULL, 0, false, expected, loc);
}

static bool class_needs_ctor(Type *t, Type **which) {
    for (Type *c = t; c; c = type_info(c)->parent)
        if (c->decl->nctors > 0) { *which = c; return true; }
    return false;
}

// `base with { x = 3, y = 4 }`: a copy of the struct `base` with these fields changed. The
// base is worked out first, then the new values in the order written.
static CExpr *check_struct_update(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    Type *want = expected && expected->kind == TY_OPT ? expected->elem : expected;
    CExpr *base = check_expr(ctx, e->a, want && want->kind == TY_STRUCT ? want : NULL);
    Type *T = base->type;
    if (T->kind == TY_ERROR) { for (int i = 0; i < e->nitems; i++) check_expr(ctx, e->vals[i], NULL); return ce_error(loc); }
    if (T->kind != TY_STRUCT) {
        if (T->kind == TY_CLASS)
            error_at(loc, "`with` makes a changed copy of a struct, but `%s` is a class, whose objects are shared, not copied\nhelp: change the fields of the object itself: `%s.%s = ...;`", type_str(T),
                     e->a->kind == E_IDENT ? e->a->name : "obj", e->nitems ? e->names[0] : "field");
        else if (T->kind == TY_OPT && T->elem->kind == TY_STRUCT)
            error_at(e->a->loc, "`with` needs a `%s`, but this may be `none`\nhelp: test it first: `if (x != none) { ... }`", type_str(T->elem));
        else error_at(e->a->loc, "`with` makes a changed copy of a struct, but this is `%s`", type_str(T));
        for (int i = 0; i < e->nitems; i++) check_expr(ctx, e->vals[i], NULL);
        return ce_error(loc);
    }
    TypeInfo *ti = type_info(T);
    StmtVec sv = {0};
    CVar *src = new_tmp(ctx, T);
    vec_push(sv, cs_let(src, base, loc));
    CExpr **vals = xalloc(sizeof(CExpr *) * (size_t)(ti->nfields + 1));
    bool bad = false;
    for (int i = 0; i < e->nitems; i++) {
        int idx;
        Field *f = find_field(T, e->names[i], &idx);
        if (!f) {
            near_start(e->names[i]);
            near_members(T, 1);
            error_at(e->vals[i]->loc, "`%s` has no field named `%s`%s", type_str(T), e->names[i], near_help());
            note_at(T->decl->loc, "`%s` is declared here", T->decl->name);
            check_expr(ctx, e->vals[i], NULL);
            bad = true;
            continue;
        }
        if (vals[idx]) { error_at(e->vals[i]->loc, "the field `%s` is changed twice", f->name); check_expr(ctx, e->vals[i], NULL); bad = true; continue; }
        if (f->is_private && !inside_type(ctx, f->owner)) { error_at(e->vals[i]->loc, "the field `%s` is private to `%s`", f->name, type_str(f->owner)); bad = true; }
        CExpr *v = check_expr_to(ctx, e->vals[i], f->type, xfmt("the field `%s`", f->name));
        if (v->type->kind == TY_ERROR) { bad = true; continue; }
        if (!is_pure(v)) {
            CVar *tmp = new_tmp(ctx, v->type);
            vec_push(sv, cs_let(tmp, v, v->loc));
            v = ce_var(tmp, v->loc);
        }
        vals[idx] = v;
    }
    if (bad) return ce_error(loc);
    CExpr *c = ce_new(CE_STRUCT, T, loc);
    c->nargs = ti->nfields;
    c->args = xalloc(sizeof(CExpr *) * (size_t)(ti->nfields + 1));
    for (int i = 0; i < ti->nfields; i++)
        c->args[i] = vals[i] ? vals[i] : field_read(ce_var(src, loc), i, ti->fields[i].type, loc);
    return ce_block(sv, c, T, loc);
}

static CExpr *struct_lit_of(FnCtx *ctx, Expr *e, TypeDecl *d, Type *T, CExpr **pre);

static Type *lit_via;
static CExpr *struct_lit(FnCtx *ctx, Expr *e, Type *expected);
CExpr *check_struct_lit(FnCtx *ctx, Expr *e, Type *expected) {
    if (e->a) return check_struct_update(ctx, e, expected);
    Type *save = lit_via;
    lit_via = NULL;
    CExpr *c = struct_lit(ctx, e, expected);
    Type *via = lit_via;
    lit_via = save;
    // `Date{...}` where `type Date = YMD where ...;`: the new value is tested as it becomes a `Date`
    if (via && via->cdecl && c->type->kind != TY_ERROR) c = coerce(ctx, c, via, e->loc, NULL);
    return c;
}

static CExpr *struct_lit(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    TypeExpr *te = e->texpr;
    Sym *s;
    if (te->qual) {
        Sym *ms = mod_lookup(ctx->mod, te->qual);
        if (!ms || ms->kind != SYM_MODULE) { error_at(loc, "`%s` is not an imported module", te->qual); return ce_error(loc); }
        s = mod_lookup_own(ms->module, te->name);
        if (s && (s->imported || s->is_private)) s = NULL;
    } else {
        s = NULL;
        for (TBind *b = ctx->tbinds; b; b = b->next) if (b->name == te->name) { error_at(loc, "cannot create a value of the type placeholder `%s`", te->name); return ce_error(loc); }
        s = mod_lookup(ctx->mod, te->name);
    }
    if (!s || s->kind != SYM_TYPE) {
        near_start(te->name);
        near_syms(ctx->mod, 2, false);
        error_at(loc, "there is no type named `%s`%s", te->name, near_help());
        return ce_error(loc);
    }
    TypeDecl *d = s->type;
    Type *via = NULL;       // `P{...}` where `type P = Point ...;`: the type P names
    if (d->kind == D_ALIAS) {
        via = resolve_type(ctx->mod, ctx->tbinds, te);
        if (via->kind == TY_ERROR) return ce_error(loc);
        Type *b = type_strip(via);
        if (b->kind != TY_STRUCT && b->kind != TY_CLASS) {
            error_at(loc, "`%s{...}` creates a struct or class, but `%s` is `%s`", d->name, d->name, type_str(b));
            return ce_error(loc);
        }
        d = b->decl;
        lit_via = via;
    }
    if (d->kind != D_STRUCT && d->kind != D_CLASS) {
        error_at(loc, "`%s{...}` creates a struct or class, but `%s` is a datatype", d->name, d->name);
        return ce_error(loc);
    }
    int n = e->nitems;
    CExpr **pre = xalloc(sizeof(CExpr *) * (size_t)(n + 1));
    Type *T;
    if (via) {
        T = type_strip(via);
    } else if (d->ntparams && te->nargs == 0) {
        Type *exp = expected && expected->kind == TY_OPT ? expected->elem : expected;
        if (exp && exp->decl == d && !type_has_param(exp)) T = exp;
        else {
            Type **tps;
            Type *templ = nominal_template(d, &tps);
            Type **ptypes = xalloc(sizeof(Type *) * (size_t)(n + 1));
            for (int i = 0; i < n; i++) {
                Field *f = find_field(templ, e->names[i], NULL);
                ptypes[i] = f ? f->type : t_error;
            }
            Type *bound[32];
            if (!infer_generic(ctx, tps, d->tparams, d->ntparams, d->module, ptypes, NULL, e->vals, pre, n, NULL, 0, templ, exp, bound, loc, d->name)) {
                for (int i = 0; i < n; i++) if (!pre[i]) check_expr(ctx, e->vals[i], NULL);
                return ce_error(loc);
            }
            T = type_nominal(d, bound, d->ntparams);
        }
    } else {
        T = resolve_type(ctx->mod, ctx->tbinds, te);
        if (T->kind == TY_ERROR) return ce_error(loc);
    }
    return struct_lit_of(ctx, e, d, T, pre);
}

// The value of `T{...}` once T is known; pre holds the values already checked while working out T.
// A class that has a method without a body, its own or inherited and not written, cannot be made.
static bool abstract_made(Type *T, Loc loc) {
    if (T->kind != TY_CLASS) return false;
    Method *m = type_info(T)->abstract;
    if (!m) return false;
    if (m->owner == T)
        error_at(loc, "`%s` cannot be made: it declares the method `%s` without a body\nhelp: make a class that extends `%s` and writes `%s`, and make that one",
                 type_str(T), m->name, type_str(T), m->name);
    else
        error_at(loc, "`%s` cannot be made: it does not write the method `%s` that `%s` declares without a body\nhelp: give `%s` the method, as in `override %s { ... }`",
                 type_str(T), m->name, type_str(m->owner), type_str(T),
                 m->decl->ret ? source_between(m->decl->ret->loc, m->decl->sig_end) : m->name);
    note_at(m->decl->loc, "`%s` is declared here without a body", m->name);
    return true;
}

static CExpr *struct_lit_of(FnCtx *ctx, Expr *e, TypeDecl *d, Type *T, CExpr **pre) {
    Loc loc = e->loc;
    int n = e->nitems;
    TypeInfo *ti = type_info(T);
    Type *ctor_class;
    if (abstract_made(T, loc)) {
        for (int i = 0; i < n; i++) if (!pre || !pre[i]) check_expr(ctx, e->vals[i], NULL);
        return ce_error(loc);
    }
    if (T->kind == TY_CLASS && class_needs_ctor(T, &ctor_class)) {
        if (ctor_class == T) error_at(loc, "`%s` has a constructor, so it cannot be created by naming its fields\nhelp: create it with `%s(...)`", d->name, d->name);
        else error_at(loc, "`%s` cannot be created by naming its fields, because its parent `%s` has a constructor; give `%s` a constructor", d->name, type_str(ctor_class), d->name);
        for (int i = 0; i < n; i++) if (!pre[i]) check_expr(ctx, e->vals[i], NULL);
        return ce_error(loc);
    }
    CExpr *c = ce_new(T->kind == TY_STRUCT ? CE_STRUCT : CE_NEW, T, loc);
    c->nargs = ti->nfields;
    c->args = xalloc(sizeof(CExpr *) * (size_t)(ti->nfields + 1));
    int *where = xalloc(sizeof(int) * (size_t)(n + 1));
    bool in_order = true, bad = false, misnamed = false;
    int last = -1;
    for (int i = 0; i < n; i++) {
        int idx;
        Field *f = find_field(T, e->names[i], &idx);
        if (!f) {
            near_start(e->names[i]);
            near_members(T, 1);
            error_at(e->vals[i]->loc, "`%s` has no field named `%s`%s", type_str(T), e->names[i], near_help());
            note_at(d->loc, "`%s` is declared here", d->name);
            if (!pre[i]) check_expr(ctx, e->vals[i], NULL);
            bad = true;
            misnamed = true;
            where[i] = -1;
            continue;
        }
        if (c->args[idx]) { error_at(e->vals[i]->loc, "the field `%s` is given twice", e->names[i]); bad = true; }
        if (f->is_private && !inside_type(ctx, f->owner)) { error_at(e->vals[i]->loc, "the field `%s` is private to `%s`", f->name, type_str(f->owner)); bad = true; }
        const char *what = xfmt("the field `%s`", f->name);
        c->args[idx] = pre[i] ? coerce(ctx, pre[i], f->type, e->vals[i]->loc, what) : check_expr_to(ctx, e->vals[i], f->type, what);
        if (c->args[idx]->type->kind == TY_ERROR) bad = true;
        where[i] = idx;
        if (idx < last) in_order = false;
        last = idx;
    }
    SB missing = {0};
    for (int i = 0; i < ti->nfields; i++) {
        if (c->args[i]) continue;
        Field *f = &ti->fields[i];
        if (f->decl && f->decl->def) {
            static TypeVec filling;         // types whose default values are being worked out
            bool again = false;
            for (int k = 0; k < filling.len; k++) if (filling.data[k] == T) again = true;
            if (again) {
                // (a struct that contains itself has been reported already, and its field has no type)
                if (f->type->kind != TY_ERROR)
                    error_at(f->decl->loc, "the default value of the field `%s` makes another `%s`, which needs that default again, without end\nhelp: make the field a `%s?` that starts as `none`, or give it a value where the `%s` is made",
                             f->name, type_str(T), type_str(f->type->kind == TY_OPT ? f->type->elem : f->type), type_str(T));
                c->args[i] = ce_error(loc);
                bad = true;
                continue;
            }
            Module *save = ctx->mod;
            TBind *save_tb = ctx->tbinds;
            ctx->mod = f->owner->decl->module;
            ctx->tbinds = type_tbinds(f->owner, NULL);
            vec_push(filling, T);
            c->args[i] = check_expr_to(ctx, f->decl->def, f->type, xfmt("the default value of `%s`", f->name));
            filling.len--;
            ctx->mod = save;
            ctx->tbinds = save_tb;
        } else {
            if (missing.len) sb_puts(&missing, ", ");
            sb_puts(&missing, f->name);
        }
    }
    if (missing.len) {
        // after a field name that does not exist, the field it was meant to be is of course missing
        if (!misnamed) error_at(loc, "`%s{...}` does not give every field a value\nnote: missing: %s\nhelp: give each a value here, or a default where the field is declared", d->name, sb_str(&missing));
        return ce_error(loc);
    }
    if (bad) return ce_error(loc);
    if (!in_order) {
        // keep the written order of evaluation
        StmtVec sv = {0};
        for (int i = 0; i < n; i++) {
            if (where[i] < 0) continue;
            CExpr *v = c->args[where[i]];
            if (is_pure(v)) continue;
            CVar *tmp = new_tmp(ctx, v->type);
            vec_push(sv, cs_let(tmp, v, v->loc));
            c->args[where[i]] = ce_var(tmp, v->loc);
        }
        if (sv.len) return ce_block(sv, c, T, loc);
    }
    return c;
}

// The fields of T to write in `T{...}`, as `a: ..., b: ...`: all that can be named here, or
// (need) those without a default value.
static const char *fields_to_name(FnCtx *ctx, Type *T, bool need) {
    TypeInfo *ti = type_info(T);
    SB b = {0};
    for (int i = 0; i < ti->nfields; i++) {
        Field *f = &ti->fields[i];
        if (f->is_private && !inside_type(ctx, f->owner)) continue;
        if (need && f->decl && f->decl->def) continue;
        sb_printf(&b, "%s%s: ...", b.len ? ", " : "", f->name);
    }
    return b.len ? sb_str(&b) : "";
}

static CExpr *construct_class(FnCtx *ctx, TypeDecl *d, TypeExpr **targs, int ntargs, Expr *call, Type *expected);

// `Index(x)`: x made into the type `type Index = ...` names. With a condition, x is tested
// (unless the prover shows it meets it); without one, it is only another name.
static CExpr *alias_call(FnCtx *ctx, TypeDecl *d, Module *m, const char *qual, TypeExpr **targs, int ntargs, Expr *e, Expr *callee) {
    Loc loc = e->loc;
    TypeExpr te = { 0 };
    te.kind = TE_NAME;
    te.loc = callee->loc;
    te.name = d->name;
    te.qual = qual;
    te.args = targs;
    te.nargs = ntargs;
    Type *T = resolve_type(m, ctx->tbinds, &te);
    if (T->kind == TY_ERROR) { check_refused_args(ctx, e->items, e->nitems); return ce_error(loc); }
    Type *S = type_strip(T);
    if (S->kind == TY_CLASS && !T->cdecl) return construct_class(ctx, S->decl, NULL, 0, e, T);
    if (e->nitems != 1) {
        error_at(loc, "`%s(...)` takes one value, the one to make a `%s`", d->name, type_str(T));
        check_refused_args(ctx, e->items, e->nitems);
        return ce_error(loc);
    }
    if (e->refs && e->refs[0]) error_at(e->items[0]->loc, "`ref` cannot be used when creating a value");
    CExpr *v = check_expr(ctx, e->items[0], T);
    return coerce(ctx, v, T, e->items[0]->loc, xfmt("`%s(...)`", d->name));
}

static CExpr *construct_class(FnCtx *ctx, TypeDecl *d, TypeExpr **targs, int ntargs, Expr *call, Type *expected) {
    Loc loc = call->loc;
    Type *T;
    if (d->ntparams == 0) T = type_nominal(d, NULL, 0);
    else if (ntargs) {
        Type *b[32];
        if (ntargs != d->ntparams) { error_at(loc, "`%s` takes %d type argument%s", d->name, d->ntparams, d->ntparams == 1 ? "" : "s"); return ce_error(loc); }
        for (int i = 0; i < ntargs && i < 32; i++) {
            b[i] = resolve_type(ctx->mod, ctx->tbinds, targs[i]);
            if (b[i]->kind == TY_ERROR) return ce_error(loc);
        }
        T = type_nominal(d, b, ntargs);
    } else {
        Type *exp = expected && expected->kind == TY_OPT ? expected->elem : expected;
        if (exp && exp->decl == d && !type_has_param(exp)) T = exp;
        else if (d->nctors == 0) { error_at(loc, "`%s` has no constructor\nhelp: create it by naming its fields: `%s{...}`", d->name, d->name); return ce_error(loc); }
        else {
            FuncDecl *cd = d->ctors[0];
            Type **tps;
            Type *templ = nominal_template(d, &tps);
            TBind *tb = type_tbinds(templ, NULL);
            int np = cd->nparams;
            if (call->nitems > np) { error_at(loc, "the constructor of `%s` takes %d argument%s", d->name, np, np == 1 ? "" : "s"); return ce_error(loc); }
            Type **ptypes = xalloc(sizeof(Type *) * (size_t)(np + 1));
            Expr **items = xalloc(sizeof(Expr *) * (size_t)(np + 1));
            CExpr **pre = xalloc(sizeof(CExpr *) * (size_t)(np + 1));
            for (int i = 0; i < np; i++) ptypes[i] = resolve_type(cd->module, tb, cd->params[i].type);
            for (int i = 0; i < call->nitems; i++) items[i] = call->items[i];
            Type *bound[32];
            if (!infer_generic(ctx, tps, d->tparams, d->ntparams, d->module, ptypes, NULL, items, pre, np, NULL, 0, templ, exp, bound, loc, d->name))
                return ce_error(loc);
            // the arguments were checked while inferring; build the call from them
            T = type_nominal(d, bound, d->ntparams);
            TypeInfo *ti = type_info(T);
            Func *ctor = ti->ctors[0];
            CExpr *c = ce_new(CE_CALL, T, loc);
            c->fn = ctor;
            c->nargs = np;
            c->args = xalloc(sizeof(CExpr *) * (size_t)(np + 1));
            c->refs = xalloc(sizeof(bool) * (size_t)(np + 1));
            for (int i = 0; i < np; i++) {
                c->args[i] = finish_arg(ctx, cd, i, ctor->params[i]->type, false, items[i], false, pre[i], loc);
                if (!c->args[i]) { error_at(loc, "the constructor of `%s` needs %d argument%s", d->name, np, np == 1 ? "" : "s"); return ce_error(loc); }
            }
            return c;
        }
    }
    TypeInfo *ti = type_info(T);
    Type *ctor_class;
    if (abstract_made(T, loc)) { check_refused_args(ctx, call->items, call->nitems); return ce_error(loc); }
    if (ti->nctors == 0 && !class_needs_ctor(T, &ctor_class)) {
        // `C()` is `C{}` when every field has a default value; otherwise it says what to write
        const char *need = fields_to_name(ctx, T, true);
        if (call->nitems == 0 && !need[0]) {
            Expr lit = { .kind = E_STRUCT_LIT, .loc = loc };
            return struct_lit_of(ctx, &lit, d, T, NULL);
        }
        if (call->nitems == 0)
            error_at(loc, "`%s` has no constructor, and not all of its fields have a default value\nhelp: give those fields their values by name: `%s{%s}`", d->name, d->name, need);
        else
            error_at(loc, "`%s` has no constructor, so it takes no arguments\nhelp: give its fields their values by name: `%s{%s}`", d->name, d->name, fields_to_name(ctx, T, false));
        check_refused_args(ctx, call->items, call->nitems);
        return ce_error(loc);
    }
    if (ti->nctors == 0) {
        error_at(loc, "`%s` has no constructor\nhelp: create it by naming its fields: `%s{...}`", d->name, d->name);
        check_refused_args(ctx, call->items, call->nitems);
        return ce_error(loc);
    }
    Func *ctor = ti->ctors[0];
    CExpr *c = call_function(ctx, ctor->decl, T, ce_int(0, t_int, loc), NULL, true, call, expected, NULL, 0);
    if (c->type->kind == TY_ERROR) return c;
    // a constructor call has no receiver: drop the placeholder
    c->args++;
    c->refs++;
    c->nargs--;
    c->kind = CE_CALL;
    c->type = T;
    return c;
}

// ---------------------------------------------------------------- calls

// `name[X](...)` is written the same whether `[X]` gives a function its type argument or
// picks an element that is then called, as in `handlers[Red](x)`. What `name` is decides.
// Here it is not a function (it is `what`: a variable, a field): the call to check instead,
// with `[X]` as an index of `base`; or NULL, after saying so, if `X` can only be a type.
static Expr *call_of_element(Expr *call, Expr *base, const char *what) {
    Expr *callee = call->a;
    if (!callee->alt) {
        error_at(callee->loc, "`%s` is %s, not a function, so it takes no type arguments", callee->name, what);
        return NULL;
    }
    Expr *ix = xalloc(sizeof *ix), *c = xalloc(sizeof *c);
    *ix = *callee->alt;
    ix->a = base;
    *c = *call;
    c->a = ix;
    return c;
}

// The callee without its type arguments.
static Expr *plain_callee(Expr *callee) {
    Expr *b = xalloc(sizeof *b);
    *b = *callee;
    b->targs = NULL;
    b->ntargs = 0;
    b->alt = NULL;
    return b;
}

// Whether a call of the plain name `name` calls a function or a method (and not a value held
// in a variable or a field). A name that is nothing counts as a function: the call says so.
static bool names_function(FnCtx *ctx, const char *name) {
    if (lookup_local(ctx, name, NULL)) return false;
    for (FnCtx *c = ctx; c; c = c->outer) {
        if (!c->this_type) continue;
        if (find_method(c->this_type, name)) return true;
        if (find_field(c->this_type, name, NULL)) return false;
        break;
    }
    Sym *s = mod_lookup(ctx->mod, name);
    return !(s && s->kind == SYM_GLOBAL);
}

static CExpr *method_call(FnCtx *ctx, CExpr *recv, Expr *recv_ast, const char *name, Expr *call, Type *expected, TypeExpr **targs, int ntargs) {
    Loc loc = call->loc;
    Type *bt = recv->type;
    if (bt->kind == TY_ERROR) { check_refused_args(ctx, call->items, call->nitems); return recv; }
    if (bt->kind != TY_STRUCT && bt->kind != TY_CLASS && bt->kind != TY_ENUM)
        return builtin_method(ctx, recv, recv_ast, name, call, expected);
    Method *m = find_method(bt, name);
    if (!m) {
        int idx;
        Field *f = find_field(bt, name, &idx);
        if (f && ntargs && call->a->kind == E_FIELD) {
            // `obj.field[X](...)`: the receiver is checked already
            Expr *fld = plain_callee(call->a), *done = xalloc(sizeof *done);
            done->kind = E_CORE;
            done->loc = recv->loc;
            done->core = recv;
            fld->a = done;
            Expr *c2 = call_of_element(call, fld, "a field");
            if (c2) return check_call(ctx, c2, expected);
            check_refused_args(ctx, call->items, call->nitems);
            return ce_error(loc);
        }
        if (f && f->type->kind == TY_FUNC) return call_closure(ctx, field_access(ctx, recv, name, loc), call);
        near_start(name);
        near_members(bt, 2);
        error_at(loc, "`%s` has no method named `%s`%s", type_str(bt), name, near_help());
        if (!type_is_or(bt)) note_at(bt->decl->loc, "`%s` is declared here", type_str(bt));
        check_refused_args(ctx, call->items, call->nitems);
        return ce_error(loc);
    }
    return call_function(ctx, m->decl, m->owner, recv, recv_ast, false, call, expected, targs, ntargs);
}

CExpr *check_call(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    Expr *callee = e->a;
    if (callee->kind == E_FIELD && callee->a->kind == E_TYPENAME && strcmp(callee->a->name, "Py") == 0 &&
        strcmp(callee->name, "attempt") == 0 && !mod_lookup(ctx->mod, callee->a->name))
        return py_attempt(ctx, e);
    switch (callee->kind) {
    case E_IDENT: {
        const char *name = callee->name;
        FnCtx *owner = NULL;
        if (callee->ntargs && !names_function(ctx, name)) {
            Expr *c2 = call_of_element(e, plain_callee(callee), "a variable");
            if (c2) return check_call(ctx, c2, expected);
            check_refused_args(ctx, e->items, e->nitems);
            return ce_error(loc);
        }
        CVar *v = lookup_local(ctx, name, &owner);
        if (v) {
            CExpr *c = call_closure(ctx, read_var(ctx, v, owner, callee->loc), e);
            // a function declared in a block calling itself, when it has `decreases`
            if (v == ctx->self_fn && ctx->dec0 && !ctx->in_contract && c->kind == CE_CALL_CLOSURE) return wrap_decreases(ctx, c, loc);
            return c;
        }
        for (FnCtx *c = ctx; c; c = c->outer) {
            if (!c->this_type) continue;
            Method *m = find_method(c->this_type, name);
            // inside a type that has its own `len()`, `len(items)` with an argument is still the built-in one
            if (m && strcmp(name, "len") == 0 && e->nitems == 1 && m->decl->nparams == 0) break;
            if (m) {
                ctor_this_used(ctx, loc);
                CExpr *self = read_var(ctx, c->this_var, c, loc);
                return call_function(ctx, m->decl, m->owner, self, NULL, false, e, expected, callee->targs, callee->ntargs);
            }
            int idx;
            Field *f = find_field(c->this_type, name, &idx);
            if (f) return call_closure(ctx, check_expr(ctx, callee, NULL), e);
            break;
        }
        Sym *s = mod_lookup_own(ctx->mod, name);
        if (!s) {
            CExpr *b = check_builtin(ctx, name, e);
            if (b) return b;
            s = mod_lookup(ctx->mod, name);
        }
        if (s && s->kind == SYM_FUNC) return call_function(ctx, s->func, NULL, NULL, NULL, false, e, expected, callee->targs, callee->ntargs);
        if (s && s->kind == SYM_GLOBAL) return call_closure(ctx, read_var(ctx, s->global, NULL, callee->loc), e);
        if (s && s->kind == SYM_MODULE) error_at(loc, "`%s` is a module, not a function\nhelp: call something from it, as in `%s.name(...)`", name, name);
        else if (strcmp(name, "old") == 0 && ctx->in_contract) {
            // the value on entry was saved when the function started
            for (int i = 0; i < ctx->nold; i++) if (ctx->old_exprs[i] == e) return ce_var(ctx->old_vars[i], loc);
            error_at(loc, "`old(...)` can only be used in a function's `ensures`");
        }
        else {
            near_start(name);
            near_locals(ctx);
            near_syms(ctx->mod, 9, false);
            error_at(loc, "there is no function named `%s`%s", name, near_help());
            note_nested_elsewhere(ctx, name);
        }
        check_refused_args(ctx, e->items, e->nitems);
        return ce_error(loc);
    }
    case E_TYPENAME: {
        Sym *s = mod_lookup(ctx->mod, callee->name);
        TypeDecl *ed;
        int idx;
        if (!s && (strcmp(callee->name, "Mutex") == 0 || strcmp(callee->name, "Atomic") == 0)) {
            bool is_mutex = callee->name[0] == 'M';
            if (e->nitems != 1) { error_at(loc, "`%s(...)` takes the value to hold", callee->name); return ce_error(loc); }
            Type *exp = expected && expected->kind == TY_OPT ? expected->elem : expected;
            Type *want = NULL;
            if (callee->ntargs == 1) want = resolve_type(ctx->mod, ctx->tbinds, callee->targs[0]);
            else if (exp && exp->kind == (is_mutex ? TY_MUTEX : TY_ATOMIC)) want = exp->elem;
            else if (!is_mutex) want = t_int;
            CExpr *v = check_expr(ctx, e->items[0], want);
            if (want) v = coerce(ctx, v, want, e->items[0]->loc, "the value to hold");
            Type *vt = v->type;
            if (vt->kind == TY_ERROR) return ce_error(loc);
            if (vt->kind == TY_NONE || vt->kind == TY_EMPTY_LIST || vt->kind == TY_EMPTY_BRACES || vt == t_void) {
                error_at(loc, "cannot work out what this `%s` holds\nhelp: write the variable's type, as in `Mutex[int[]] m = Mutex([]);`", callee->name);
                return ce_error(loc);
            }
            if (!is_mutex && vt != t_int) { error_at(loc, "an `Atomic` holds an `int`"); return ce_error(loc); }
            program_uses_threads = true;
            return ce_intr(is_mutex ? I_MUTEX_NEW : I_ATOMIC_NEW, is_mutex ? type_mutex(vt) : type_atomic(vt), loc, 1, v);
        }
        if (!s && strcmp(callee->name, "Channel") == 0) {
            // Channel(n): room for n values; what it carries comes from `Channel[T](n)` or from where it is used
            if (e->nitems != 1) { error_at(loc, "`Channel(...)` takes how many values the channel has room for, as in `Channel(8)`"); check_refused_args(ctx, e->items, e->nitems); return ce_error(loc); }
            Type *exp = expected && expected->kind == TY_OPT ? expected->elem : expected;
            if (exp && exp->kind == TY_ERROR) { check_refused_args(ctx, e->items, e->nitems); return ce_error(loc); }      // its type was refused already
            Type *want = NULL;
            if (callee->ntargs == 1) want = resolve_type(ctx->mod, ctx->tbinds, callee->targs[0]);
            else if (exp && exp->kind == TY_CHANNEL) want = exp->elem;
            CExpr *room = check_expr_to(ctx, e->items[0], t_int, "the room of the channel");
            if (want && want->kind == TY_ERROR) return ce_error(loc);
            if (!want || type_has_param(want)) {
                error_at(loc, "cannot work out what this `Channel` carries\nhelp: write the variable's type, as in `Channel[string] ch = Channel(8);`");
                return ce_error(loc);
            }
            if (want == t_void) { error_at(loc, "`void` cannot be a type argument"); return ce_error(loc); }
            if (!type_sendable(want, loc, "a `Channel` cannot carry")) return ce_error(loc);
            if (room->kind == CE_INT && room->ival < 1) {
                error_at(e->items[0]->loc, "a channel needs room for at least one value");
                return ce_error(loc);
            }
            program_uses_threads = true;
            return ce_intr(I_CHAN_NEW, type_channel(want), loc, 1, room);
        }
        if (!s && strcmp(callee->name, "Task") == 0) {
            error_at(loc, "a `Task` is not made directly: `spawn f(...)` gives one");
            check_refused_args(ctx, e->items, e->nitems);
            return ce_error(loc);
        }
        bool is_case = find_case(ctx->mod, callee->name, NULL, expected, &ed, &idx, loc, true);
        if (s && s->kind == SYM_TYPE && !is_case) {
            if (s->type->kind == D_FOREIGN) {
                check_refused_args(ctx, e->items, e->nitems);
                if (s->type->foreign != FOREIGN_CPP) { error_at(loc, "a `%s` comes from C; it can only be made by a function of the import", callee->name); return ce_error(loc); }
                if (e->nitems) { error_at(loc, "`%s()` makes an empty `%s` and takes no arguments\nhelp: to build one from values, declare a function for it in the import", callee->name, callee->name); return ce_error(loc); }
                return ce_intr(I_CPP_NEW, type_foreign(s->type), loc, 0);
            }
            if (s->type->kind == D_CLASS) return construct_class(ctx, s->type, callee->targs, callee->ntargs, e, expected);
            if (s->type->kind == D_ALIAS) return alias_call(ctx, s->type, ctx->mod, NULL, callee->targs, callee->ntargs, e, callee);
            if (s->type->kind == D_STRUCT) {
                // the fields to write, when the struct is not generic
                const char *fs = "...";
                if (!s->type->ntparams) fs = fields_to_name(ctx, type_nominal(s->type, NULL, 0), e->nitems == 0);
                if (fs[0]) error_at(loc, "a struct is not created with `(...)`\nhelp: name its fields: `%s{%s}`", callee->name, fs);
                else error_at(loc, "a struct is not created with `(...)`\nhelp: write `%s{}`: its fields take their default values", callee->name);
            }
            else error_at(loc, "`%s` cannot be called", callee->name);
            check_refused_args(ctx, e->items, e->nitems);
            return ce_error(loc);
        }
        for (int i = 0; i < e->nitems; i++)
            if (e->refs && e->refs[i]) error_at(e->items[i]->loc, "`ref` cannot be used when creating a value");
        return construct_case(ctx, callee->name, NULL, callee->targs, callee->ntargs, e->items, e->nitems, true, expected, loc);
    }
    case E_SUPER: {
        Func *f = ctx->fn;
        bool first = f->is_ctor && f->decl->body && f->decl->body->nstmts > 0 && f->decl->body->stmts[0]->kind == S_EXPR &&
                     f->decl->body->stmts[0]->expr == e;
        if (!first) { error_at(loc, "`super(...)` can only be the first statement of a constructor"); return ce_error(loc); }
        Type *parent = type_info(f->owner)->parent;
        if (!parent) return ce_error(loc);
        TypeInfo *pi = type_info(parent);
        if (pi->nctors == 0) { error_at(loc, "`%s` has no constructor to call; its fields are set by name instead", type_str(parent)); return ce_error(loc); }
        CExpr *up = ce_new(CE_UPCAST, parent, loc);
        up->a = ce_var(ctx->this_var, loc);
        CExpr *c = call_function(ctx, pi->ctors[0]->decl, parent, up, NULL, true, e, NULL, NULL, 0);
        if (c->type->kind != TY_ERROR) {
            c->type = t_void;
            c->kind = CE_CALL;
            emit(ctx, cs_expr(c));
        }
        ctor_after_super(ctx, loc);
        StmtVec none = {0};
        return ce_block(none, NULL, t_void, loc);
    }
    case E_FIELD: {
        Expr *base = callee->a;
        const char *name = callee->name;
        if (base->kind == E_SUPER) {
            FnCtx *mc = NULL;
            CExpr *self = resolve_this(ctx, loc, &mc);
            ctor_this_used(ctx, loc);
            Type *parent = mc && mc->this_type->kind == TY_CLASS ? type_info(mc->this_type)->parent : NULL;
            if (!self || !parent) { error_at(loc, "`super` can only be used in a method of a class that has a parent class"); return ce_error(loc); }
            Method *m = find_method(parent, name);
            if (!m) {
            near_start(name);
            near_members(parent, 2);
            error_at(loc, "`%s` has no method named `%s`%s", type_str(parent), name, near_help());
            return ce_error(loc);
        }
            if (m->decl->is_abstract) {
                error_at(loc, "`super.%s()` calls the method of `%s`, which has no body", name, type_str(parent));
                note_at(m->decl->loc, "`%s` is declared here without a body", name);
                check_refused_args(ctx, e->items, e->nitems);
                return ce_error(loc);
            }
            return call_function(ctx, m->decl, m->owner, self, NULL, true, e, expected, callee->targs, callee->ntargs);
        }
        if (base->kind == E_TYPENAME && callee->op == 1) {
            return construct_case(ctx, name, base->name, base->targs, base->ntargs, e->items, e->nitems, true, expected, loc);
        }
        if (base->kind == E_FIELD && base->op == 1 && callee->op == 1 && base->a->kind == E_IDENT && !lookup_local(ctx, base->a->name, NULL)) {
            // module.Enum.Case(...)
            Sym *ms = mod_lookup(ctx->mod, base->a->name);
            if (ms && ms->kind == SYM_MODULE)
                return construct_case(ctx, name, intern(xfmt("%s.%s", base->a->name, base->name)), base->targs, base->ntargs, e->items, e->nitems, true, expected, loc);
        }
        if (base->kind == E_IDENT && !lookup_local(ctx, base->name, NULL)) {
            bool is_field = false;
            for (FnCtx *c = ctx; c; c = c->outer) if (c->this_type && find_field(c->this_type, base->name, NULL)) is_field = true;
            Sym *ms = is_field ? NULL : mod_lookup(ctx->mod, base->name);
            if (ms && ms->kind == SYM_MODULE) {
                Sym *s = mod_lookup_own(ms->module, name);
                if (s && (s->imported || s->kind == SYM_MODULE)) s = NULL;
                if (s && s->is_private) { error_at(loc, "`%s` is private to the module `%s`", name, base->name); return ce_error(loc); }
                if (s && s->kind == SYM_FUNC) return call_function(ctx, s->func, NULL, NULL, NULL, false, e, expected, callee->targs, callee->ntargs);
                if (s && s->kind == SYM_GLOBAL && callee->ntargs) {
                    Expr *c2 = call_of_element(e, plain_callee(callee), "a variable");
                    if (c2) return check_call(ctx, c2, expected);
                    check_refused_args(ctx, e->items, e->nitems);
                    return ce_error(loc);
                }
                if (s && s->kind == SYM_GLOBAL) return call_closure(ctx, read_var(ctx, s->global, NULL, loc), e);
                if (s && s->kind == SYM_TYPE && s->type->kind == D_CLASS) return construct_class(ctx, s->type, NULL, 0, e, expected);
                if (s && s->kind == SYM_TYPE && s->type->kind == D_ALIAS) return alias_call(ctx, s->type, ctx->mod, base->name, callee->targs, callee->ntargs, e, callee);
                if (callee->op == 1) return construct_case(ctx, name, base->name, NULL, 0, e->items, e->nitems, true, expected, loc);
                near_start(name);
                near_syms(ms->module, 1, true);
                error_at(loc, "the module `%s` has no function named `%s`%s", base->name, name, near_help());
                check_refused_args(ctx, e->items, e->nitems);
                return ce_error(loc);
            }
        }
        CExpr *recv = strip_cond(place_expr(ctx, base, false));     // a method of `Sorted` is a method of `int[]`: what it gives back has no condition
        return method_call(ctx, recv, base, name, e, expected, callee->targs, callee->ntargs);
    }
    default:
        return call_closure(ctx, check_expr(ctx, callee, NULL), e);
    }
}

// ---------------------------------------------------------------- lambdas

CExpr *check_lambda(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    if (expected && expected->kind == TY_OPT) expected = expected->elem;
    Type *ft = expected && expected->kind == TY_FUNC ? expected : NULL;
    if (ft && ft->nargs != e->nparams) {
        error_at(loc, "this lambda takes %d parameter%s, but a function taking %d is needed here", e->nparams, e->nparams == 1 ? "" : "s", ft->nargs);
        return ce_error(loc);
    }
    Func *f = new_lambda_func(ctx, e);
    FnCtx lc;
    ctx_init(&lc, f, ctx->mod, ctx);
    StmtVec body = {0};
    lc.out = &body;
    push_scope(&lc);
    f->nparams = e->nparams;
    f->params = xalloc(sizeof(CVar *) * (size_t)(e->nparams + 1));
    Type *ptypes[64];
    bool bad = false;
    if (e->nparams > 64) { error_at(loc, "too many parameters"); return ce_error(loc); }
    for (int i = 0; i < e->nparams; i++) {
        Param *p = &e->params[i];
        Type *pt;
        if (p->type) pt = resolve_type(ctx->mod, ctx->tbinds, p->type);
        else if (ft && !type_has_param(ft->args[i])) pt = ft->args[i];
        else {
            if (!refused_calls) error_at(p->loc, "cannot work out the type of the parameter `%s`\nhelp: write it, as in `(int %s) => ...`", p->name, p->name);
            pt = t_error;
            bad = true;
        }
        if (ft && p->type && pt != ft->args[i] && !type_has_param(ft->args[i]) && pt->kind != TY_ERROR) {
            error_at(p->loc, "the parameter `%s` is `%s`, but a function taking `%s` is needed here", p->name, type_str(pt), type_str(ft->args[i]));
            bad = true;
        }
        ptypes[i] = pt;
        check_name_free(&lc, p->name, p->loc);
        CVar *v = xalloc(sizeof *v);
        v->name = p->name;
        v->type = pt;
        v->id = next_id();
        v->loc = p->loc;
        v->fn = f;
        v->is_param = true;
        v->is_fixed = true;
        v->has_init = true;
        v->used = true;
        v->da = -1;
        v->cname = strcmp(p->name, "_") == 0 ? xfmt("u_%d", v->id) : xfmt("v_%s", p->name);
        f->params[i] = v;
        vec_push(lc.scope->vars, v);
    }
    Type *want_ret = ft && !type_has_param(ft->ret) ? ft->ret : NULL;
    if (want_ret) lc.ret_type = want_ret; else lc.ret_unknown = true;
    if (bad) { pop_scope(&lc); return ce_error(loc); }
    if (e->body_expr) {
        if (want_ret == t_void) {
            CExpr *v = check_expr(&lc, e->body_expr, NULL);
            if (v->type->kind != TY_ERROR) vec_push(body, cs_expr(v));
        } else {
            CExpr *v = check_expr(&lc, e->body_expr, want_ret);
            if (want_ret) v = coerce(&lc, v, want_ret, e->body_expr->loc, "the lambda's result");
            else {
                if (v->type->kind == TY_NONE || v->type->kind == TY_EMPTY_LIST || v->type->kind == TY_EMPTY_BRACES) {
                    error_at(e->body_expr->loc, "cannot work out what this lambda gives back\nhelp: write out the types where it is used");
                    v = ce_error(loc);
                }
                lc.ret_type = v->type;
                lc.ret_unknown = false;
            }
            if (v->type == t_void) vec_push(body, cs_expr(v));
            else {
                CStmt *r = cs_new(CS_RETURN, loc);
                r->e = v;
                vec_push(body, r);
            }
        }
    } else {
        for (int i = 0; i < e->body_block->nstmts; i++) check_stmt(&lc, e->body_block->stmts[i]);
        if (lc.ret_unknown) { lc.ret_type = t_void; lc.ret_unknown = false; }
        if (lc.ret_type != t_void && lc.ret_type->kind != TY_ERROR && !lc.flow.dead)
            error_at(e->body_block->end_loc, "this lambda returns `%s`, but this point can be reached without returning a value", type_str(lc.ret_type));
    }
    pop_scope(&lc);
    f->ret = lc.ret_type ? lc.ret_type : t_void;
    f->ftype = type_func(ptypes, e->nparams, f->ret);
    f->body = body.data;
    f->nbody = body.len;
    f->captures = lc.cap_inner.data;
    f->ncaptures = lc.cap_inner.len;
    vec_push(all_funcs, f);
    CExpr *c = ce_new(CE_CLOSURE, f->ftype, loc);
    c->fn = f;
    c->nargs = lc.cap_init.len;
    c->args = lc.cap_init.data;
    return c;
}

// ---------------------------------------------------------------- comprehensions

void comp_body(FnCtx *ctx, void *arg) {
    CompState *st = arg;
    Expr *e = st->e;
    CompClause *cl = &e->comps[st->k];
    Loc loc = e->loc;
    StmtVec *target = ctx->out;
    StmtVec guarded = {0};
    CExpr *cond = NULL;
    int mark = ctx->narrows.len;
    if (cl->cond) {
        cond = check_cond(ctx, cl->cond, "the condition after `if`");
        narrow_from_cond(ctx, cl->cond, true);
        ctx->out = &guarded;
    }
    if (st->k + 1 < e->ncomps) {
        CompState inner = *st;
        inner.k = st->k + 1;
        CompClause *nc = &e->comps[inner.k];
        StmtVec loopv = {0};
        StmtVec *save = ctx->out;
        ctx->out = &loopv;
        lower_forin(ctx, &nc->vars, nc->iter, false, loc, comp_body, &inner);
        ctx->out = save;
        CStmt *b = cs_new(CS_BLOCK, loc);
        b->body = loopv.data;
        b->nbody = loopv.len;
        emit(ctx, b);
        if (inner.failed) st->failed = true;
        st->out->type = inner.out->type;
    } else {
        CExpr *key = check_expr(ctx, e->a, st->want_elem);
        if (st->want_elem) key = coerce(ctx, key, st->want_elem, e->a->loc, e->brace_kind == 1 ? "the key" : "the element");
        CExpr *val = NULL;
        if (e->brace_kind == 1) {
            val = check_expr(ctx, e->b, st->want_val);
            if (st->want_val) val = coerce(ctx, val, st->want_val, e->b->loc, "the value");
        }
        Type *kt = key->type, *vt = val ? val->type : NULL;
        bool unknown = kt->kind == TY_NONE || kt->kind == TY_EMPTY_LIST || kt->kind == TY_EMPTY_BRACES || kt == t_void ||
                       (vt && (vt->kind == TY_NONE || vt->kind == TY_EMPTY_LIST || vt->kind == TY_EMPTY_BRACES || vt == t_void));
        if (kt->kind == TY_ERROR || (vt && vt->kind == TY_ERROR)) st->failed = true;
        else if (unknown) { error_at(e->a->loc, "cannot work out what this comprehension holds\nhelp: write the variable's type"); st->failed = true; }
        else if (e->brace_kind != 0 && !type_is_hashable(kt)) { error_at(e->a->loc, "`%s` cannot be a %s", type_str(kt), e->brace_kind == 1 ? "map key" : "set element"); st->failed = true; }
        if (!st->failed) {
            Type *rt = e->brace_kind == 0 ? type_list(kt) : e->brace_kind == 1 ? type_map(kt, vt) : type_set(kt);
            st->out->type = rt;
            st->init->type = rt;
            CExpr *ov = ce_var(st->out, loc);
            if (e->brace_kind == 0) emit(ctx, cs_expr(ce_intr(I_LIST_PUSH, t_void, loc, 2, ov, key)));
            else if (e->brace_kind == 2) emit(ctx, cs_expr(ce_intr(I_SET_ADD, t_void, loc, 2, ov, key)));
            else emit(ctx, cs_expr(ce_intr(I_MAP_SET, t_void, loc, 3, ov, key, val)));
        }
    }
    if (cl->cond) {
        pop_narrows(ctx, mark);
        ctx->out = target;
        CStmt *c = cs_new(CS_IF, loc);
        c->e = cond;
        c->body = guarded.data;
        c->nbody = guarded.len;
        emit(ctx, c);
    }
}

// `[value for x in ...]` where an array is wanted: each value goes straight into its place.
// How many there are must be known when compiling, so the loop is over a range between two
// known numbers or over an array, with no `if`.
static void array_comp_body(FnCtx *ctx, void *arg) {
    CompState *st = arg;
    Expr *e = st->e;
    Loc loc = e->loc;
    Type *at = st->out->type;
    CExpr *v = check_expr_to(ctx, e->a, at->elem, "the element");
    if (v->type->kind == TY_ERROR) { st->failed = true; return; }
    emit(ctx, cs_assign(ce_index(ce_var(st->out, loc), ce_var(st->pos, loc), at->elem, false, loc), v, loc));
    CExpr *next = ce_bin(OP_ADD, ce_var(st->pos, loc), ce_int(1, t_int, loc), t_int, loc);
    next->checked = false;
    emit(ctx, cs_assign(ce_var(st->pos, loc), next, loc));
}

static CExpr *check_array_comp(FnCtx *ctx, Expr *e, Type *at) {
    Loc loc = e->loc;
    const char *help = xfmt("help: make a list and convert it, as in `%s([...])`, which tests the length", type_str(at));
    if (e->ncomps != 1 || e->comps[0].cond) {
        error_at(loc, "a comprehension makes an array only with one `for` and no `if`, so that how many values it gives is known\n%s", help);
        return ce_error(loc);
    }
    CompState st = {0};
    st.e = e;
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    Flow f0 = ctx->flow;
    ctx->out = &sv;
    push_scope(ctx);
    st.out = new_tmp(ctx, at);
    st.pos = new_tmp(ctx, t_int);
    emit(ctx, cs_let(st.out, NULL, loc));
    emit(ctx, cs_let(st.pos, ce_int(0, t_int, loc), loc));
    StmtVec loopv = {0};
    ctx->out = &loopv;
    forin_count = -2;
    lower_forin(ctx, &e->comps[0].vars, e->comps[0].iter, false, loc, array_comp_body, &st);
    int64_t count = forin_count;
    ctx->out = &sv;
    CStmt *b = cs_new(CS_BLOCK, loc);
    b->body = loopv.data;
    b->nbody = loopv.len;
    emit(ctx, b);
    pop_scope(ctx);
    ctx->out = save;
    ctx->flow.dead = f0.dead;
    if (st.failed || count == -2) return ce_error(loc);
    if (count == -1) {
        error_at(e->comps[0].iter->loc, "how many values this gives is not known when compiling, and `%s` needs exactly %lld\nnote: a range between two known numbers, or an array, gives a known count\n%s", type_str(at), (long long)at->alen, help);
        return ce_error(loc);
    }
    if (count != at->alen) {
        error_at(loc, "this makes %lld element%s, but `%s` has exactly %lld", (long long)count, count == 1 ? "" : "s", type_str(at), (long long)at->alen);
        return ce_error(loc);
    }
    return ce_block(sv, ce_var(st.out, loc), at, loc);
}

CExpr *check_comp(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    if (expected && expected->kind == TY_OPT) expected = expected->elem;
    if (expected && expected->kind == TY_ARRAY && e->brace_kind == 0) return check_array_comp(ctx, e, expected);
    CompState st = {0};
    st.e = e;
    st.k = 0;
    if (expected) {
        if (e->brace_kind == 0 && expected->kind == TY_LIST) st.want_elem = expected->elem;
        if (e->brace_kind == 1 && expected->kind == TY_MAP) { st.want_elem = expected->elem; st.want_val = expected->val; }
        if (e->brace_kind == 2 && expected->kind == TY_SET) st.want_elem = expected->elem;
    }
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    Flow f0 = ctx->flow;
    ctx->out = &sv;
    push_scope(ctx);
    st.out = new_tmp(ctx, t_error);
    st.init = ce_new(e->brace_kind == 0 ? CE_LIST : e->brace_kind == 1 ? CE_MAP : CE_SET, t_error, loc);
    emit(ctx, cs_let(st.out, st.init, loc));
    StmtVec loopv = {0};
    ctx->out = &loopv;
    lower_forin(ctx, &e->comps[0].vars, e->comps[0].iter, false, loc, comp_body, &st);
    ctx->out = &sv;
    CStmt *b = cs_new(CS_BLOCK, loc);
    b->body = loopv.data;
    b->nbody = loopv.len;
    emit(ctx, b);
    pop_scope(ctx);
    ctx->out = save;
    ctx->flow.dead = f0.dead;
    if (st.failed || st.out->type->kind == TY_ERROR) {
        if (!st.failed && st.out->type->kind == TY_ERROR && error_count == 0) error_at(loc, "cannot work out what this comprehension holds");
        return ce_error(loc);
    }
    return ce_block(sv, ce_var(st.out, loc), st.out->type, loc);
}

// ---------------------------------------------------------------- try, conversions

CExpr *check_try(FnCtx *ctx, Expr *e) {
    Loc loc = e->loc;
    CExpr *v = check_expr(ctx, e->a, NULL);
    if (v->type->kind == TY_ERROR) return v;
    Sym *rs = prelude ? mod_lookup_own(prelude, intern("Result")) : NULL;
    if (!rs || v->type->kind != TY_ENUM || v->type->decl != rs->type) {
        error_at(loc, "`try` works on a value or an error, `T or E`, but this is `%s`", type_str(v->type));
        return ce_error(loc);
    }
    Type *rt = ctx->ret_type;
    if (ctx->ret_unknown || !rt || rt->kind != TY_ENUM || rt->decl != rs->type) {
        const char *want = xfmt("T or %s", type_str_side(v->type->args[1]));
        if (!ctx->ret_unknown && rt && rt != t_void && rt->kind != TY_ERROR) {
            Type *ab[2] = { rt, v->type->args[1] };
            want = type_str(type_nominal(rs->type, ab, 2));
        }
        error_at(loc, "`try` can only be used in a function that returns a value or an error, `T or E`\nnote: `try` passes a failure back to the caller\nhelp: make this function return `%s`, or take the value apart with `case`", want);
        return ce_error(loc);
    }
    if (rt->args[1] != v->type->args[1]) {
        error_at(loc, "`try` would pass on a failure of type `%s`, but this function's failures are `%s`", type_str(v->type->args[1]), type_str(rt->args[1]));
        return ce_error(loc);
    }
    StmtVec sv = {0};
    CVar *t = new_tmp(ctx, v->type);
    vec_push(sv, cs_let(t, v, loc));
    CExpr *tag = ce_new(CE_ENUM_TAG, t_int, loc);
    tag->a = ce_var(t, loc);
    CStmt *c = cs_new(CS_IF, loc);
    c->e = ce_cmp(OP_EQ, tag, ce_int(1, t_int, loc), loc);
    CExpr *errv = ce_new(CE_ENUM_GET, v->type->args[1], loc);
    errv->a = ce_var(t, loc);
    errv->index = 1;
    errv->index2 = 0;
    CExpr *mk = ce_new(CE_ENUM, rt, loc);
    mk->index = 1;
    mk->nargs = 1;
    mk->args = xalloc(sizeof(CExpr *));
    mk->args[0] = errv;
    CStmt *r = cs_new(CS_RETURN, loc);
    r->e = mk;
    // this way out of the function owes what every `return` owes: what the `using` blocks
    // around this point close is closed, and then the function's `ensures` and its class's
    // invariants are tested (callers rely on both, whichever way the function returned)
    StmtVec fail = {0};
    StmtVec *save = ctx->out;
    ctx->out = &fail;
    if ((ctx->fn->decl && ctx->fn->decl->nensures) || ctx->nclass_inv) {
        CVar *rv = new_tmp(ctx, rt);
        emit(ctx, cs_let(rv, mk, loc));
        emit_using_closes(ctx, 0);
        emit_exit_checks(ctx, rv);
        r->e = ce_var(rv, loc);
    } else emit_using_closes(ctx, 0);
    ctx->out = save;
    vec_push(fail, r);
    c->body = fail.data;
    c->nbody = fail.len;
    vec_push(sv, c);
    CExpr *okv = ce_new(CE_ENUM_GET, v->type->args[0], loc);
    okv->a = ce_var(t, loc);
    okv->index = 0;
    okv->index2 = 0;
    return ce_block(sv, okv, okv->type, loc);
}

CExpr *check_conv(FnCtx *ctx, Expr *e) {
    Loc loc = e->loc;
    Type *to = resolve_type(ctx->mod, ctx->tbinds, e->texpr);
    if (to->kind == TY_ERROR) return ce_error(loc);
    CExpr *v = check_expr(ctx, e->a, type_is_number(to) || to->kind == TY_ARRAY ? to : NULL);
    Type *from = v->type;
    if (from->kind == TY_ERROR) return v;
    if (to->kind == TY_ARRAY) {
        // a list becomes an array only here, where its length is tested
        if (from == to) return v;
        if (v->kind == CE_LIST || (v->kind == CE_INTR && v->op == I_LIST_REPEAT && v->args[0]->kind == CE_LIST)) return coerce(ctx, v, to, loc, NULL);
        if (from->kind == TY_LIST && from->elem == to->elem) return list_to_array(ctx, v, to, loc);
        if (from->kind == TY_ARRAY && from->elem == to->elem)
            error_at(loc, "a `%s` cannot be converted to `%s`: they have different lengths\nhelp: take the part to keep as a list first, as in `%s(a[0 to %lld])`", type_str(from), type_str(to), type_str(to), (long long)to->alen);
        else if (from->kind == TY_LIST || from->kind == TY_ARRAY)
            error_at(loc, "a `%s` cannot be converted to `%s`: the elements have different types", type_str(from), type_str(to));
        else error_at(loc, "a `%s` cannot be converted to `%s`\nnote: `%s(...)` takes a list of `%s` and tests that it has %lld element%s", type_str(from), type_str(to), type_str(to), type_str(to->elem), (long long)to->alen, to->alen == 1 ? "" : "s");
        return ce_error(loc);
    }
    if (to == t_string) {
        if (from == t_void) { error_at(loc, "this gives no value to convert"); return ce_error(loc); }
        if (from->kind == TY_EMPTY_LIST) v = coerce(ctx, v, type_list(t_int), loc, NULL);
        if (from->kind == TY_EMPTY_BRACES) v = coerce(ctx, v, type_set(t_int), loc, NULL);
        if (from->kind == TY_NONE) v = coerce(ctx, v, type_opt(t_int), loc, NULL);
        return show_expr(ctx, v, loc);
    }
    if (from == to) return v;
    if (from->kind == TY_PY && (type_is_number(to) || to == t_bool || to == t_char)) return py_coerce(ctx, v, to);
    bool ok = false;
    if (type_is_number(to)) ok = type_is_number(from) || from == t_char;
    else if (to == t_char) ok = type_is_int(from);
    if (!ok) {
        if (from == t_string && type_is_number(to))
            error_at(loc, "`%s(...)` does not read text\nhelp: use `parse_%s(...)`, which gives `none` when the text is not a number", type_str(to), type_is_float(to) ? "float" : "int");
        else error_at(loc, "a `%s` cannot be converted to `%s`", type_str(from), type_str(to));
        return ce_error(loc);
    }
    CExpr *lit = try_coerce(ctx, v, to);
    if (lit && (v->kind == CE_INT || v->kind == CE_FLOAT) && lit->type == to) return lit;
    if (v->kind == CE_INT && type_is_int(from) && type_is_int(to)) {
        error_at(loc, "%lld does not fit in `%s`", (long long)v->ival, type_str(to));
        return ce_error(loc);
    }
    CExpr *c = ce_new(CE_CONV, to, loc);
    c->a = v;
    c->checked = true;
    return c;
}
