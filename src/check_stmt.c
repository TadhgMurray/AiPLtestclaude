// Checker, part 2: function bodies and statements.
#include "check.h"

// ---------------------------------------------------------------- scopes

void ctx_init(FnCtx *ctx, Func *f, Module *m, FnCtx *outer) {
    memset(ctx, 0, sizeof *ctx);
    ctx->fn = f;
    ctx->mod = m;
    ctx->outer = outer;
    ctx->tbinds = outer ? outer->tbinds : func_tbinds(f);
}

void push_scope(FnCtx *ctx) {
    Scope *s = xalloc(sizeof *s);
    s->parent = ctx->scope;
    s->narrow_mark = ctx->narrows.len;
    ctx->scope = s;
}

void pop_scope(FnCtx *ctx) {
    Scope *s = ctx->scope;
    if (!ctx->mod->is_lib) {
        for (int i = 0; i < s->vars.len; i++) {
            CVar *v = s->vars.data[i];
            if (!v->is_fixed && !v->mutated && v->has_init && !v->is_tmp && !v->is_param && !v->alias &&
                strcmp(v->name, "_") != 0) {
                if (v->pat_group) {
                    // `var (a, b) = ...`: only when none of them changes can the pattern be `fixed`
                    bool first = true, changes = false;
                    for (int k = 0; k < s->vars.len; k++) {
                        CVar *w = s->vars.data[k];
                        if (w->pat_group != v->pat_group) continue;
                        if (w->mutated) changes = true;
                        if (k < i) first = false;
                    }
                    if (first && !changes) warn_at(v->loc, "no variable of this pattern ever changes; write `fixed` instead of `var`");
                    continue;
                }
                warn_at(v->loc, "`%s` never changes; declare it `fixed`", v->name);
            }
        }
    }
    pop_narrows(ctx, s->narrow_mark);
    ctx->scope = s->parent;
}

CVar *lookup_local(FnCtx *ctx, const char *name, FnCtx **owner) {
    for (FnCtx *c = ctx; c; c = c->outer) {
        for (Scope *s = c->scope; s; s = s->parent) {
            for (int i = s->vars.len - 1; i >= 0; i--) {
                if (s->vars.data[i]->name == name && !s->vars.data[i]->hidden) {
                    if (owner) *owner = c;
                    return s->vars.data[i];
                }
            }
        }
    }
    return NULL;
}

void check_name_free(FnCtx *ctx, const char *name, Loc loc) {
    if (strcmp(name, "_") == 0) return;
    CVar *v = lookup_local(ctx, name, NULL);
    if (v) {
        error_at(loc, "`%s` is already declared\nnote: a name that is visible cannot be declared again, not even in an inner block\nhelp: give this one another name", name);
        note_at(v->loc, "`%s` is declared here", name);
        return;
    }
    for (FnCtx *c = ctx; c; c = c->outer) {
        if (c->this_type) {
            if (find_field(c->this_type, name, NULL)) {
                error_at(loc, "`%s` is already the name of a field of `%s`", name, type_str(c->this_type));
                return;
            }
            if (find_method(c->this_type, name)) {
                error_at(loc, "`%s` is already the name of a method of `%s`", name, type_str(c->this_type));
                return;
            }
        }
    }
    Sym *s = mod_lookup_own(ctx->mod, name);
    if (s) {
        const char *what = s->kind == SYM_FUNC ? "a function" : s->kind == SYM_GLOBAL ? "a global variable" :
                           s->kind == SYM_MODULE ? "an imported module" : "a type";
        error_at(loc, "`%s` is already the name of %s\nnote: a name that is visible cannot be declared again\nhelp: give this one another name", name, what);
    }
}

CVar *declare_local(FnCtx *ctx, const char *name, Type *type, Loc loc, bool is_fixed, bool has_init) {
    check_name_free(ctx, name, loc);
    CVar *v = xalloc(sizeof *v);
    v->name = name;
    v->type = type;
    v->id = next_id();
    v->loc = loc;
    v->fn = ctx->fn;
    v->is_fixed = is_fixed;
    v->has_init = has_init;
    v->da = -1;
    v->loop_depth = ctx->loop_depth;
    v->cname = strcmp(name, "_") == 0 ? xfmt("u_%d", v->id) : xfmt("v_%s", name);
    if (!has_init) {
        if (ctx->nda >= 256) error_at(loc, "too many variables declared without a value in one function");
        else {
            v->da = ctx->nda++;
            ctx->flow.assigned[v->da / 64] &= ~(1ull << (v->da % 64));
            ctx->flow.maybe[v->da / 64] &= ~(1ull << (v->da % 64));
        }
    }
    vec_push(ctx->scope->vars, v);
    return v;
}

CVar *new_tmp(FnCtx *ctx, Type *type) {
    CVar *v = xalloc(sizeof *v);
    v->type = type;
    v->id = next_id();
    v->fn = ctx->fn;
    v->is_tmp = true;
    v->has_init = true;
    v->da = -1;
    v->name = "";
    v->cname = xfmt("t%d", v->id);
    return v;
}

// ---------------------------------------------------------------- statements: helpers

void emit(FnCtx *ctx, CStmt *s) { vec_push(*ctx->out, s); }

CStmt *cs_new(CSKind k, Loc loc) {
    CStmt *s = xalloc(sizeof *s);
    s->kind = k;
    s->loc = loc;
    return s;
}
CStmt *cs_let(CVar *v, CExpr *e, Loc loc) { CStmt *s = cs_new(CS_LET, loc); s->var = v; s->e = e; return s; }
CStmt *cs_expr(CExpr *e) { CStmt *s = cs_new(CS_EXPR, e->loc); s->e = e; return s; }
CStmt *cs_assign(CExpr *target, CExpr *e, Loc loc) { CStmt *s = cs_new(CS_ASSIGN, loc); s->target = target; s->e = e; return s; }
CStmt *cs_check(CExpr *cond, int stop, CExpr *msg, Loc loc) {
    CStmt *s = cs_new(CS_CHECK, loc);
    s->e = cond;
    s->stop = stop;
    s->msg = msg;
    return s;
}

Flow flow_merge(Flow a, Flow b) {
    if (a.dead) return b;
    if (b.dead) return a;
    Flow r;
    for (int i = 0; i < 4; i++) { r.assigned[i] = a.assigned[i] & b.assigned[i]; r.maybe[i] = a.maybe[i] | b.maybe[i]; }
    r.dead = false;
    return r;
}

void da_assign(FnCtx *ctx, CVar *v, Loc loc) {
    if (v->da < 0 || v->fn != ctx->fn) return;
    uint64_t bit = 1ull << (v->da % 64);
    int w = v->da / 64;
    if (v->is_fixed) {
        if (ctx->flow.maybe[w] & bit) {
            if (v->is_field_proxy) error_at(loc, "the fixed field `%s` may already have a value here", v->name);
            else error_at(loc, "the fixed variable `%s` may already have a value here", v->name);
        } else if (ctx->loop_depth > v->loop_depth) {
            error_at(loc, "the fixed %s `%s` would be assigned on every pass of this loop", v->is_field_proxy ? "field" : "variable", v->name);
        }
    }
    ctx->flow.assigned[w] |= bit;
    ctx->flow.maybe[w] |= bit;
}

void push_narrow(FnCtx *ctx, CVar *v, Type *t) {
    Narrow n = { v, v->narrowed, false };
    vec_push(ctx->narrows, n);
    v->narrowed = t;
}

void pop_narrows(FnCtx *ctx, int mark) {
    while (ctx->narrows.len > mark) {
        Narrow n = ctx->narrows.data[--ctx->narrows.len];
        if (n.unhide) n.var->hidden = true;
        else n.var->narrowed = n.prev;
    }
}

static CVar *narrowable(FnCtx *ctx, Expr *e) {
    if (e->kind != E_IDENT) return NULL;
    FnCtx *owner = NULL;
    CVar *v = lookup_local(ctx, e->name, &owner);
    // in an `ensures`, `result` names the value being returned
    if (ctx->in_contract && ctx->result_var && strcmp(e->name, "result") == 0) { v = ctx->result_var; owner = ctx; }
    if (!v || owner != ctx || v->alias) return NULL;
    Type *cur = v->narrowed ? v->narrowed : v->type;
    if (!cur || cur->kind != TY_OPT) return NULL;
    return v;
}

// A variable that the same condition hands to a call with `ref` may have been set back
// to `none` by that call, whatever a test elsewhere in the condition found.
static void collect_ref_args(Expr *e, NameVec *out);
static NameVec *narrow_blocked;
void narrow_from_cond(FnCtx *ctx, Expr *cond, bool truth) {
    if (!cond) return;
    if (!narrow_blocked) {
        NameVec refs = {0};
        collect_ref_args(cond, &refs);
        narrow_blocked = &refs;
        narrow_from_cond(ctx, cond, truth);
        narrow_blocked = NULL;
        return;
    }
    if (cond->kind == E_UNARY && cond->op == T_BANG) { narrow_from_cond(ctx, cond->a, !truth); return; }
    if (cond->kind == E_IS) { narrow_is(ctx, cond, truth); return; }
    if (cond->kind != E_BINARY) return;
    if (cond->op == T_ANDAND) {
        if (truth) { narrow_from_cond(ctx, cond->a, true); narrow_from_cond(ctx, cond->b, true); }
        return;
    }
    if (cond->op == T_OROR) {
        if (!truth) { narrow_from_cond(ctx, cond->a, false); narrow_from_cond(ctx, cond->b, false); }
        return;
    }
    if (cond->op == T_NE || cond->op == T_EQ) {
        Expr *other = cond->a->kind == E_NONE ? cond->b : cond->b->kind == E_NONE ? cond->a : NULL;
        if (!other) return;
        bool not_none = (cond->op == T_NE) == truth;
        if (!not_none) return;
        CVar *v = narrowable(ctx, other);
        if (!v) return;
        for (int i = 0; i < narrow_blocked->len; i++) if (narrow_blocked->data[i] == v->name) return;
        Type *cur = v->narrowed ? v->narrowed : v->type;
        push_narrow(ctx, v, cur->elem);
    }
}

// Names of variables assigned directly anywhere inside s.
// Variables handed to a call with `ref` anywhere inside an expression: the call may give them a new value.
static void collect_ref_args(Expr *e, NameVec *out) {
    if (!e) return;
    if (e->kind == E_CALL && e->refs)
        for (int i = 0; i < e->nitems; i++)
            if (e->refs[i] && e->items[i]->kind == E_IDENT) vec_push(*out, e->items[i]->name);
    collect_ref_args(e->a, out);
    collect_ref_args(e->b, out);
    collect_ref_args(e->c, out);
    for (int i = 0; i < e->nitems; i++) {
        if (e->items) collect_ref_args(e->items[i], out);
        if (e->vals) collect_ref_args(e->vals[i], out);
    }
    for (int i = 0; i < e->nparts; i++) if (e->parts[i].is_expr) collect_ref_args(e->parts[i].e, out);
    for (int i = 0; i < e->ncomps; i++) { collect_ref_args(e->comps[i].iter, out); collect_ref_args(e->comps[i].cond, out); }
    for (int i = 0; i < e->narms; i++) { collect_ref_args(e->arms[i].guard, out); collect_ref_args(e->arms[i].value, out); }
}

// The names of the variables that running a statement may give a new value.
static void collect_assigned(Stmt *s, NameVec *out) {
    if (!s) return;
    collect_ref_args(s->init, out);
    collect_ref_args(s->cond, out);
    collect_ref_args(s->iter, out);
    collect_ref_args(s->scrut, out);
    collect_ref_args(s->expr, out);
    collect_ref_args(s->msg, out);
    for (int i = 0; i < s->nvalues; i++) collect_ref_args(s->values[i], out);
    for (int i = 0; i < s->ntargets; i++) collect_ref_args(s->targets[i], out);
    switch (s->kind) {
    case S_ASSIGN: case S_INCDEC:
        for (int i = 0; i < s->ntargets; i++)
            if (s->targets[i]->kind == E_IDENT) vec_push(*out, s->targets[i]->name);
        break;
    case S_IF: collect_assigned(s->then_s, out); collect_assigned(s->else_s, out); break;
    case S_WHILE: case S_FORIN: case S_LOCK: case S_PARALLEL: collect_assigned(s->body, out); break;
    case S_USING: for (int i = 0; i < s->nstmts; i++) collect_assigned(s->stmts[i], out); collect_assigned(s->body, out); break;
    case S_FORC: collect_assigned(s->init_s, out); collect_assigned(s->step_s, out); collect_assigned(s->body, out); break;
    case S_CASE: for (int i = 0; i < s->narms; i++) { collect_ref_args(s->arms[i].guard, out); collect_assigned(s->arms[i].body, out); } break;
    case S_BLOCK: for (int i = 0; i < s->nstmts; i++) collect_assigned(s->stmts[i], out); break;
    default: break;
    }
}

static void forget_narrowings_in(FnCtx *ctx, Stmt *body, Stmt *extra) {
    NameVec names = {0};
    collect_assigned(body, &names);
    collect_assigned(extra, &names);
    for (int i = 0; i < names.len; i++) {
        FnCtx *owner = NULL;
        CVar *v = lookup_local(ctx, names.data[i], &owner);
        if (v && owner == ctx) v->narrowed = NULL;
    }
}

void check_body_stmts(FnCtx *ctx, Stmt *s, StmtVec *out) {
    StmtVec *save = ctx->out;
    ctx->out = out;
    push_scope(ctx);
    if (s->kind == S_BLOCK) for (int i = 0; i < s->nstmts; i++) check_stmt(ctx, s->stmts[i]);
    else check_stmt(ctx, s);
    pop_scope(ctx);
    ctx->out = save;
}

static bool is_true_lit(Expr *e) { return e && e->kind == E_BOOL && e->ival; }
static bool is_false_lit(Expr *e) { return e && e->kind == E_BOOL && !e->ival; }

static CExpr *unchecked_add(CExpr *a, int64_t k, Loc loc) {
    CExpr *e = ce_bin(OP_ADD, a, ce_int(k, a->type, loc), a->type, loc);
    e->checked = false;
    return e;
}

static void emit_contract_checks(FnCtx *ctx, Expr **conds, int n, int stop) {
    bool save = ctx->in_contract, save_q = ctx->allow_quant;
    ctx->in_contract = true;
    ctx->allow_quant = true;
    Func *f = ctx->fn;
    bool record_req = stop == STOP_REQUIRES && n && !f->req;
    bool record_ens = stop == STOP_ENSURES && n && !f->ens;
    if (record_req) { f->req = xalloc(sizeof(CStmt *) * (size_t)n); f->nreq = n; }
    if (record_ens) { f->ens = xalloc(sizeof(CExpr *) * (size_t)n); f->nens = n; f->ens_result = ctx->result_var; }
    for (int i = 0; i < n; i++) {
        CExpr *c = check_cond(ctx, conds[i], "a contract");
        note_contract_cond(c, stop == STOP_REQUIRES ? "requires" : stop == STOP_ENSURES ? "ensures" : "invariant");
        CStmt *s = cs_check(c, stop, NULL, conds[i]->loc);
        emit(ctx, s);
        if (record_req) f->req[i] = s;
        if (record_ens) f->ens[i] = c;
    }
    ctx->in_contract = save;
    ctx->allow_quant = save_q;
}

// ---------------------------------------------------------------- for ... in

static void lock_root(CExpr *iter, bool on) {
    if (iter && iter->kind == CE_VAR && !iter->var->is_tmp) iter->var->locked = on;
}

// The step of `a..b by s`, worked out once. `*sign` is 1 or -1 when the step is a literal,
// and 0 when it is known only when running; such a step is tested for 0, an obligation like
// a divisor. NULL after an error.
CExpr *range_step(FnCtx *ctx, Expr *step_ast, int *sign) {
    Expr *lit = step_ast;
    bool neg = false;
    if (lit->kind == E_UNARY && lit->op == T_MINUS) { neg = true; lit = lit->a; }
    if (lit->kind == E_INT && lit->ival <= (uint64_t)INT64_MAX) {
        int64_t k = neg ? -(int64_t)lit->ival : (int64_t)lit->ival;
        if (k == 0) { error_at(step_ast->loc, "the step of a range cannot be 0"); return NULL; }
        *sign = k > 0 ? 1 : -1;
        return ce_int(k, t_int, step_ast->loc);
    }
    *sign = 0;
    CExpr *s = check_expr_to(ctx, step_ast, t_int, "the step of the range");
    if (s->type->kind == TY_ERROR) return NULL;
    CVar *v = new_tmp(ctx, t_int);
    emit(ctx, cs_let(v, s, step_ast->loc));
    emit(ctx, cs_check(ce_cmp(OP_NE, ce_var(v, step_ast->loc), ce_int(0, t_int, step_ast->loc), step_ast->loc), STOP_STEP, NULL, step_ast->loc));
    return ce_var(v, step_ast->loc);
}

static CExpr *ce_or(CExpr *a, CExpr *b) {
    CExpr *e = ce_new(CE_OR, t_bool, a->loc);
    e->a = a;
    e->b = b;
    return e;
}

static CExpr *ce_choose(CExpr *c, CExpr *a, CExpr *b, Type *t, Loc loc) {
    CExpr *e = ce_new(CE_COND, t, loc);
    e->a = c;
    e->b = a;
    e->c = b;
    return e;
}

static CExpr *unchecked(int op, CExpr *a, CExpr *b, Loc loc) {
    CExpr *e = ce_bin(op, a, b, t_int, loc);
    e->checked = false;
    return e;
}

// Going on in `a..b by s` from `i`, with `n` the end: whether i comes before the end, and
// the next i. With s > 0 that is `i < n` and, as long as i + s < n, i + s; with s < 0 it is
// the same the other way round. When the next value would pass the end, i becomes the end,
// so the last step cannot overflow. (`n - s` is worked out only where it fits.)
static void range_step_parts(CVar *i, CVar *n, CExpr *s, int sign, CExpr **cond, CExpr **next, Loc loc) {
#define I ce_var(i, loc)
#define N ce_var(n, loc)
#define S ce_copy(s)
    CExpr *up_cond = ce_cmp(OP_LT, I, N, loc);
    CExpr *down_cond = ce_cmp(OP_GT, I, N, loc);
    // s > 0: n >= INT_MIN + s && i < n - s;  s < 0: n <= INT_MAX + s && i > n - s
    CExpr *up_go = sign < 0 ? NULL : ce_and(ce_cmp(OP_GE, N, s->kind == CE_INT ? ce_int(INT64_MIN + s->ival, t_int, loc) : unchecked(OP_ADD, ce_int(INT64_MIN, t_int, loc), S, loc), loc),
                          ce_cmp(OP_LT, I, unchecked(OP_SUB, N, S, loc), loc));
    CExpr *down_go = sign > 0 ? NULL : ce_and(ce_cmp(OP_LE, N, s->kind == CE_INT ? ce_int(INT64_MAX + s->ival, t_int, loc) : unchecked(OP_ADD, ce_int(INT64_MAX, t_int, loc), S, loc), loc),
                            ce_cmp(OP_GT, I, unchecked(OP_SUB, N, S, loc), loc));
    CExpr *pos = ce_cmp(OP_GT, S, ce_int(0, t_int, loc), loc);
    if (sign > 0) { *cond = up_cond; *next = ce_choose(up_go, unchecked(OP_ADD, I, S, loc), N, t_int, loc); }
    else if (sign < 0) { *cond = down_cond; *next = ce_choose(down_go, unchecked(OP_ADD, I, S, loc), N, t_int, loc); }
    else {
        *cond = ce_or(ce_and(pos, up_cond), ce_and(ce_cmp(OP_LT, S, ce_int(0, t_int, loc), loc), down_cond));
        *next = ce_choose(ce_choose(ce_copy(pos), up_go, down_go, t_bool, loc), unchecked(OP_ADD, I, S, loc), N, t_int, loc);
    }
#undef I
#undef N
#undef S
}

static void declare_loop_var(FnCtx *ctx, const char *name, CExpr *value, Loc loc) {
    CVar *v = declare_local(ctx, name, value->type, loc, true, true);
    v->used = true;
    emit(ctx, cs_let(v, value, loc));
}

int64_t forin_count = -1;

void lower_forin(FnCtx *ctx, ForVars *fv, Expr *iter_ast, bool is_ref, Loc loc, void (*body_fn)(FnCtx *, void *), void *arg) {
    push_scope(ctx);                       // holds the loop's hidden variables
    CStmt *loop = cs_new(CS_LOOP, loc);
    StmtVec body = {0}, step = {0};
    Flow f0;
    bool save_break = ctx->break_seen;
    CVar *locked = NULL;

    if (is_ref) {
        CExpr *place = check_place(ctx, iter_ast, true, "loop over with `for ref`");
        if (place->type->kind != TY_LIST && place->type->kind != TY_ARRAY) {
            if (place->type->kind != TY_ERROR) error_at(iter_ast->loc, "`for ref` needs a list or an array, but this is `%s`", type_str(place->type));
            pop_scope(ctx);
            return;
        }
        bool arr = place->type->kind == TY_ARRAY;
        if (!fv->v1 || fv->v2) { error_at(fv->loc, "`for ref` takes one name: `for ref x in xs`"); pop_scope(ctx); return; }
        if (!map_change(ctx, place)) { pop_scope(ctx); return; }       // `for ref x in m[k]`: a missing key gets [] first
        place = stabilize_place(ctx, place);
        CVar *root = place_root(place);
        CVar *n = new_tmp(ctx, t_int), *i = new_tmp(ctx, t_int);
        emit(ctx, cs_let(n, arr ? ce_int(place->type->alen, t_int, loc) : ce_intr(I_LEN, t_int, loc, 1, ce_copy(place)), loc));
        emit(ctx, cs_let(i, ce_int(0, t_int, loc), loc));
        loop->e = ce_cmp(OP_LT, ce_var(i, loc), ce_var(n, loc), loc);
        vec_push(step, cs_assign(ce_var(i, loc), unchecked_add(ce_var(i, loc), 1, loc), loc));
        f0 = ctx->flow;
        ctx->loop_depth++;
        ctx->break_seen = false;
        StmtVec *save = ctx->out;
        ctx->out = &body;
        push_scope(ctx);
        CVar *x = declare_local(ctx, fv->v1, place->type->elem, fv->loc, false, true);
        x->alias = ce_index(ce_copy(place), ce_var(i, loc), place->type->elem, !arr, loc);      // (an array keeps its length: no test)
        x->used = true;
        if (root) root->mutated = true;
        body_fn(ctx, arg);
        pop_scope(ctx);
        ctx->out = save;
    } else {
        // `a..b by s`: the range without its step, which is worked out after it
        Expr *step_ast = iter_ast->kind == E_RANGE ? iter_ast->c : NULL;
        if (step_ast) iter_ast->c = NULL;
        CExpr *iter = check_expr(ctx, iter_ast, NULL);
        if (step_ast) iter_ast->c = step_ast;
        Type *it = iter->type;
        if (it->kind == TY_ERROR && probing && !fv->pat) {
            // a function nothing calls, checked without its types: the body is still looked at
            StmtVec none = {0};
            StmtVec *save = ctx->out;
            Flow f1 = ctx->flow;
            ctx->out = &none;
            ctx->loop_depth++;
            push_scope(ctx);
            if (fv->v1) declare_local(ctx, fv->v1, t_error, fv->loc, true, true)->used = true;
            if (fv->v2) declare_local(ctx, fv->v2, t_error, fv->loc, true, true)->used = true;
            body_fn(ctx, arg);
            pop_scope(ctx);
            ctx->loop_depth--;
            ctx->out = save;
            ctx->flow = f1;
        }
        if (it->kind == TY_ERROR) { pop_scope(ctx); return; }
        if (it->kind == TY_EMPTY_LIST) { iter = coerce(ctx, iter, type_list(t_int), loc, "the loop"); it = iter->type; }
        if (type_provides(it, BI_ITERABLE)) {
            // `for x in mine` goes through the stream that `mine.items()` gives
            if (!bi_use(it, BI_ITERABLE, iter_ast->loc)) { pop_scope(ctx); return; }
            iter = call_method_values(ctx, iter, "items", NULL, 0, iter_ast->loc);
            it = iter->type;
            if (it->kind == TY_ERROR) { pop_scope(ctx); return; }
        }
        if (it->kind != TY_LIST && it->kind != TY_ARRAY && it->kind != TY_SET && it->kind != TY_MAP && it->kind != TY_STRING && it->kind != TY_RANGE && it->kind != TY_STREAM && it->kind != TY_PY && it->kind != TY_CHANNEL) {
            error_at(iter_ast->loc, "cannot loop over a `%s`%s", type_str(it), bi_hint(it, BI_ITERABLE, "`for ... in`"));
            pop_scope(ctx);
            return;
        }
        {
            int64_t lo, hi;
            forin_count = -1;
            if (it->kind == TY_ARRAY) forin_count = it->alen;
            else if (iter->kind == CE_RANGE && core_const_int(iter->a, &lo) && core_const_int(iter->b, &hi)) forin_count = hi > lo ? hi - lo : 0;
        }
        if (it->kind == TY_PY) {
            // whatever Python can go through with its own `for`
            CVar *pit = new_tmp(ctx, t_py);
            emit(ctx, cs_let(pit, ce_intr(I_PY_ITER, t_py, loc, 1, iter), loc));
            iter = ce_var(pit, loc);
            it = type_stream(t_py);
        }
        if (it->kind == TY_STREAM || it->kind == TY_CHANNEL) {
            // ask the stream for values until it has none left; the first name of two counts them
            // (a channel: receive until it is closed and empty)
            CVar *sv = new_tmp(ctx, iter->type), *cnt = new_tmp(ctx, t_int), *nx = new_tmp(ctx, type_opt(it->elem));
            sv->fresh_stream = iter->kind == CE_CALL && iter->fn && iter->fn->is_generator;
            emit(ctx, cs_let(sv, iter, loc));
            emit(ctx, cs_let(cnt, ce_int(0, t_int, loc), loc));
            vec_push(step, cs_assign(ce_var(cnt, loc), unchecked_add(ce_var(cnt, loc), 1, loc), loc));
            f0 = ctx->flow;
            ctx->loop_depth++;
            ctx->break_seen = false;
            StmtVec *save = ctx->out;
            ctx->out = &body;
            push_scope(ctx);
            emit(ctx, cs_let(nx, ce_intr(iter->type->kind == TY_PY ? I_PY_NEXT : it->kind == TY_CHANNEL ? I_CHAN_RECEIVE : I_STREAM_NEXT, nx->type, loc, 1, ce_var(sv, loc)), loc));
            CStmt *stop = cs_new(CS_IF, loc);
            CExpr *has = ce_new(CE_OPT_HAS, t_bool, loc);
            has->a = ce_var(nx, loc);
            stop->e = ce_not(has);
            stop->body = xalloc(sizeof(CStmt *));
            stop->body[0] = cs_new(CS_BREAK, loc);
            stop->nbody = 1;
            emit(ctx, stop);
            CExpr *elem = ce_new(CE_OPT_GET, it->elem, loc);
            elem->a = ce_var(nx, loc);
            if (fv->pat) {
                CVar *tmp = new_tmp(ctx, elem->type);
                emit(ctx, cs_let(tmp, elem, loc));
                bind_pattern(ctx, fv->pat, ce_var(tmp, loc), true);
            } else if (fv->v2) {
                declare_loop_var(ctx, fv->v1, ce_var(cnt, loc), fv->loc);
                declare_loop_var(ctx, fv->v2, elem, fv->loc);
            } else {
                declare_loop_var(ctx, fv->v1, elem, fv->loc);
            }
            body_fn(ctx, arg);
            pop_scope(ctx);
            ctx->out = save;
            goto finish;
        }
        if (fv->v2 && (it->kind == TY_SET || it->kind == TY_RANGE)) {
            error_at(fv->loc, "a %s has no positions or keys; use one name: `for x in ...`", it->kind == TY_SET ? "set" : "range");
            pop_scope(ctx);
            return;
        }
        CVar *lockvar = (iter->kind == CE_VAR && !iter->var->is_tmp && iter->var->fn == ctx->fn) ? iter->var : NULL;
        CVar *i = new_tmp(ctx, t_int);
        CVar *src = NULL, *n = new_tmp(ctx, t_int), *clen = NULL;
        CExpr *asrc = NULL;        // an array: where its elements are read from
        if (it->kind == TY_RANGE) {
            CExpr *lo, *hi;
            if (iter->kind == CE_RANGE) { lo = iter->a; hi = iter->b; }
            else {
                src = new_tmp(ctx, it);
                emit(ctx, cs_let(src, iter, loc));
                lo = ce_new(CE_TUPLE_GET, t_int, loc); lo->a = ce_var(src, loc); lo->index = 0;
                hi = ce_new(CE_TUPLE_GET, t_int, loc); hi->a = ce_var(src, loc); hi->index = 1;
            }
            emit(ctx, cs_let(i, lo, loc));
            emit(ctx, cs_let(n, hi, loc));
            if (step_ast) {
                int sign;
                CExpr *st = range_step(ctx, step_ast, &sign);
                if (!st) { pop_scope(ctx); return; }
                CExpr *next;
                range_step_parts(i, n, st, sign, &loop->e, &next, loc);
                vec_push(step, cs_assign(ce_var(i, loc), next, loc));
            }
        } else if (it->kind == TY_ARRAY) {
            // An array that is a variable of this function is read in place: the loop locks it, so
            // it cannot change while it is gone through. Any other array is copied first.
            if (lockvar || (iter->kind == CE_VAR && iter->var->is_fixed && !iter->var->is_global)) asrc = iter;
            else {
                src = new_tmp(ctx, it);
                src->is_snapshot = true;
                emit(ctx, cs_let(src, iter, loc));
                asrc = ce_var(src, loc);
            }
            emit(ctx, cs_let(i, ce_int(0, t_int, loc), loc));
            emit(ctx, cs_let(n, ce_int(it->alen, t_int, loc), loc));
        } else {
            src = new_tmp(ctx, it);
            src->is_snapshot = true;
            emit(ctx, cs_let(src, iter, loc));
            emit(ctx, cs_let(i, ce_int(0, t_int, loc), loc));
            if (it->kind == TY_LIST || it->kind == TY_STRING) emit(ctx, cs_let(n, ce_intr(I_LEN, t_int, loc, 1, ce_var(src, loc)), loc));
            else emit(ctx, cs_let(n, ce_intr(I_MAP_CAP, t_int, loc, 1, ce_var(src, loc)), loc));
            if (it->kind == TY_STRING) {
                clen = new_tmp(ctx, t_int);
                emit(ctx, cs_let(clen, ce_int(1, t_int, loc), loc));
            }
        }
        if (!step_ast) {                   // (a range with a step has its test and step already)
            loop->e = ce_cmp(OP_LT, ce_var(i, loc), ce_var(n, loc), loc);
            if (clen) {
                CExpr *sum = ce_bin(OP_ADD, ce_var(i, loc), ce_var(clen, loc), t_int, loc);
                sum->checked = false;
                vec_push(step, cs_assign(ce_var(i, loc), sum, loc));
            } else vec_push(step, cs_assign(ce_var(i, loc), unchecked_add(ce_var(i, loc), 1, loc), loc));
        }

        f0 = ctx->flow;
        ctx->loop_depth++;
        ctx->break_seen = false;
        StmtVec *save = ctx->out;
        StmtVec inner = {0};
        ctx->out = &inner;
        push_scope(ctx);
        // the element(s) for this pass
        CExpr *elem = NULL, *key = NULL;
        switch (it->kind) {
        case TY_RANGE: elem = ce_var(i, loc); break;
        case TY_LIST: elem = ce_index(ce_var(src, loc), ce_var(i, loc), it->elem, false, loc); key = ce_var(i, loc); break;
        case TY_ARRAY: elem = ce_index(ce_copy(asrc), ce_var(i, loc), it->elem, false, loc); key = ce_var(i, loc); break;
        case TY_STRING:
            emit(ctx, cs_assign(ce_var(clen, loc), ce_intr(I_STR_CHARLEN, t_int, loc, 2, ce_var(src, loc), ce_var(i, loc)), loc));
            elem = ce_intr(I_STR_DECODE, t_char, loc, 2, ce_var(src, loc), ce_var(i, loc));
            key = ce_var(i, loc);
            break;
        case TY_SET: elem = ce_intr(I_MAP_KEY_AT, it->elem, loc, 2, ce_var(src, loc), ce_var(i, loc)); break;
        case TY_MAP:
            key = ce_intr(I_MAP_KEY_AT, it->elem, loc, 2, ce_var(src, loc), ce_var(i, loc));
            elem = fv->v2 ? ce_intr(I_MAP_VAL_AT, it->val, loc, 2, ce_var(src, loc), ce_var(i, loc)) : key;
            break;
        default: break;
        }
        if (fv->pat) {
            CVar *tmp = new_tmp(ctx, elem->type);
            emit(ctx, cs_let(tmp, elem, loc));
            bind_pattern(ctx, fv->pat, ce_var(tmp, loc), true);
        } else if (fv->v2) {
            declare_loop_var(ctx, fv->v1, key, fv->loc);
            declare_loop_var(ctx, fv->v2, elem, fv->loc);
        } else {
            declare_loop_var(ctx, fv->v1, elem, fv->loc);
        }
        if (lockvar && !lockvar->locked) { lockvar->locked = true; locked = lockvar; }
        body_fn(ctx, arg);
        pop_scope(ctx);
        ctx->out = save;
        if (it->kind == TY_SET || it->kind == TY_MAP) {
            // skip slots whose entry was removed
            CStmt *live = cs_new(CS_IF, loc);
            live->e = ce_intr(I_MAP_LIVE, t_bool, loc, 2, ce_var(src, loc), ce_var(i, loc));
            live->body = inner.data;
            live->nbody = inner.len;
            vec_push(body, live);
        } else body = inner;
    }
finish:
    if (locked) locked->locked = false;
    (void)lock_root;
    ctx->loop_depth--;
    Flow fb = ctx->flow;
    ctx->flow = f0;
    for (int k = 0; k < 4; k++) ctx->flow.maybe[k] |= fb.maybe[k];
    ctx->flow.dead = false;
    ctx->break_seen = save_break;
    loop->body = body.data;
    loop->nbody = body.len;
    loop->step = step.data;
    loop->nstep = step.len;
    emit(ctx, loop);
    pop_scope(ctx);
}

static void forin_stmt_body(FnCtx *ctx, void *arg) {
    Stmt *s = arg;
    emit_contract_checks(ctx, s->invariants, s->ninvariants, STOP_INVARIANT);
    for (int k = 0; k < s->body->nstmts; k++) check_stmt(ctx, s->body->stmts[k]);
}

static void check_forin(FnCtx *ctx, Stmt *s) {
    if (s->is_parallel) { check_parallel_for(ctx, s); return; }
    forget_narrowings_in(ctx, s->body, NULL);
    lower_forin(ctx, &s->fv, s->iter, s->is_ref, s->loc, forin_stmt_body, s);
}

// ---------------------------------------------------------------- assignment

static int binop_of_assign(int op) {
    switch (op) {
    case T_PLUSEQ: return T_PLUS;
    case T_MINUSEQ: return T_MINUS;
    case T_STAREQ: return T_STAR;
    case T_SLASHEQ: return T_SLASH;
    case T_PERCENTEQ: return T_PERCENT;
    case T_PLUSWEQ: return T_PLUSW;
    case T_MINUSWEQ: return T_MINUSW;
    case T_STARWEQ: return T_STARW;
    case T_AMPEQ: return T_AMP;
    case T_PIPEEQ: return T_PIPE;
    case T_CARETEQ: return T_CARET;
    case T_SHLEQ: return T_SHL;
    case T_SHREQ: return T_SHR;
    default: return 0;
    }
}

CExpr *binary_values(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc);   // check_expr.c

static void note_assigned(FnCtx *ctx, CExpr *place, Loc loc) {
    if (place->kind == CE_VAR) {
        CVar *v = place->var;
        da_assign(ctx, v, loc);
        v->narrowed = NULL;
    } else if (ctx->in_ctor && ctx->field_proxy && place->kind == CE_FIELD && place->a->kind == CE_VAR &&
               place->a->var == ctx->this_var && place->index < ctx->nfield_proxy) {
        da_assign(ctx, ctx->field_proxy[place->index], loc);
    }
}

// `(a, b) = e;`: the places to store into, left to right, and the tuple type they make up.
typedef VEC(CExpr *) PlaceVec;
static Type *tuple_places(FnCtx *ctx, Expr *t, PlaceVec *out) {
    if (t->kind != E_TUPLE) {
        CExpr *p = check_place(ctx, t, true, "assign to");
        vec_push(*out, p);
        return p->type;
    }
    Type **parts = xalloc(sizeof(Type *) * (size_t)(t->nitems + 1));
    bool bad = false;
    for (int i = 0; i < t->nitems; i++) {
        parts[i] = tuple_places(ctx, t->items[i], out);
        if (parts[i]->kind == TY_ERROR) bad = true;
    }
    return bad ? t_error : type_tuple(parts, t->nitems);
}

static void store_parts(FnCtx *ctx, Expr *t, CExpr *src, CExpr **places, int *k, Loc loc) {
    if (t->kind != E_TUPLE) {
        CExpr *p = places[(*k)++];
        emit(ctx, cs_assign(p, src, loc));
        note_assigned(ctx, p, loc);
        return;
    }
    for (int i = 0; i < t->nitems; i++) {
        CExpr *g = ce_new(CE_TUPLE_GET, src->type->args[i], loc);
        g->a = ce_copy(src);
        g->index = i;
        store_parts(ctx, t->items[i], g, places, k, loc);
    }
}

// `(a, b) = (b, a + b);` and `(q, r) = div_mod(17, 5);`: the right side is worked out
// first, as one tuple, and then its parts are stored, left to right.
static void assign_tuple(FnCtx *ctx, Stmt *s) {
    Loc loc = s->loc;
    PlaceVec places = {0};
    Type *t = tuple_places(ctx, s->targets[0], &places);
    if (t->kind == TY_ERROR) { check_expr(ctx, s->values[0], NULL); return; }
    CExpr *v = check_expr(ctx, s->values[0], t);
    if (v->type->kind == TY_ERROR) return;
    if (v->type->kind == TY_TUPLE && v->type->nargs != t->nargs) {
        error_at(s->values[0]->loc, "%d targets on the left but a tuple of %d on the right", t->nargs, v->type->nargs);
        return;
    }
    if (v->type->kind != TY_TUPLE) {
        error_at(s->values[0]->loc, "a tuple of targets needs a tuple, but this is `%s`", type_str(v->type));
        return;
    }
    v = coerce(ctx, v, t, s->values[0]->loc, "the assignment");
    if (v->type->kind == TY_ERROR) return;
    CVar *tmp = new_tmp(ctx, t);
    emit(ctx, cs_let(tmp, v, loc));
    int k = 0;
    store_parts(ctx, s->targets[0], ce_var(tmp, loc), places.data, &k, loc);
}

// `x[key] = value` where the type of `x` has `get`: the method `set` that stores, or NULL with the mistake reported.
static Func *index_setter(CExpr *recv, Loc loc) {
    Func *get = bi_func(recv->type, BI_INDEXED, false);
    Func *set = get ? bi_use_set(recv->type, get, loc) : NULL;
    if (!set && get && !find_method(recv->type, intern("set"))) {
        error_at(loc, "cannot assign into a `%s`: it has `get` but no `set`\nnote: `x[key] = value` is `x.set(key, value)`\nhelp: add `void set(%s key, %s value)` to `%s`",
                 type_str(recv->type), type_str(get->params[0]->type), type_str(get->ret), type_str(recv->type));
    }
    return set;
}

static void emit_set(FnCtx *ctx, CExpr *recv, CExpr *key, CExpr *val, Loc loc) {
    CExpr *args[2] = { key, val };
    CExpr *c = call_method_values(ctx, recv, "set", args, 2, loc);
    if (c->type->kind != TY_ERROR) emit(ctx, cs_expr(c));
}

static void check_assign(FnCtx *ctx, Stmt *s) {
    Loc loc = s->loc;
    if (s->kind == S_ASSIGN && s->ntargets == 1 && s->targets[0]->kind == E_TUPLE) { assign_tuple(ctx, s); return; }
    if (s->ntargets > 1) {
        // work out every right side first, then store
        CVar **tmps = xalloc(sizeof(CVar *) * (size_t)s->ntargets);
        CExpr **places = xalloc(sizeof(CExpr *) * (size_t)s->ntargets);
        CExpr **recvs = xalloc(sizeof(CExpr *) * (size_t)s->ntargets), **keys = xalloc(sizeof(CExpr *) * (size_t)s->ntargets);
        Type **types = xalloc(sizeof(Type *) * (size_t)s->ntargets);
        for (int i = 0; i < s->ntargets; i++) {
            Expr *rest;
            if (user_index_target(ctx, s->targets[i], &recvs[i], &keys[i], &rest)) {
                Func *set = index_setter(recvs[i], s->targets[i]->loc);
                places[i] = NULL;
                types[i] = set && keys[i]->type->kind != TY_ERROR ? set->params[1]->type : t_error;
            } else {
                places[i] = check_place(ctx, rest, true, "assign to");
                types[i] = places[i]->type;
            }
        }
        for (int i = 0; i < s->ntargets; i++) {
            CExpr *v = check_expr_to(ctx, s->values[i], types[i], "the assignment");
            tmps[i] = new_tmp(ctx, types[i]);
            emit(ctx, cs_let(tmps[i], v, loc));
        }
        for (int i = 0; i < s->ntargets; i++) {
            if (types[i]->kind == TY_ERROR) continue;
            if (!places[i]) { emit_set(ctx, recvs[i], keys[i], ce_var(tmps[i], loc), loc); continue; }
            emit(ctx, cs_assign(places[i], ce_var(tmps[i], loc), loc));
            note_assigned(ctx, places[i], loc);
        }
        return;
    }
    if (program_uses_python && py_assign(ctx, s)) return;
    CExpr *recv, *key;
    Expr *target;
    if (user_index_target(ctx, s->targets[0], &recv, &key, &target)) {
        // `m[k] = v` is `m.set(k, v)`, and `m[k] += v` is `m.set(k, m.get(k) + v)`
        Func *set = index_setter(recv, s->targets[0]->loc);
        if (!set || key->type->kind == TY_ERROR) { if (s->nvalues) check_expr(ctx, s->values[0], NULL); return; }
        Type *vt = set->params[1]->type;
        if (s->kind == S_INCDEC || s->op != T_ASSIGN) {
            int bop = s->kind == S_INCDEC ? (s->op == T_INC ? T_PLUS : T_MINUS) : binop_of_assign(s->op);
            // the object and the key are mentioned twice and worked out once
            if (recv->type->kind == TY_STRUCT) recv = stabilize_place(ctx, recv);
            else if (!is_pure(recv)) recv = to_tmp(ctx, recv);
            if (!is_pure(key)) key = to_tmp(ctx, key);
            CExpr *read = call_method_values(ctx, ce_copy(recv), "get", (CExpr *[]){ ce_copy(key) }, 1, loc);
            if (read->type->kind == TY_ERROR) { if (s->nvalues) check_expr(ctx, s->values[0], NULL); return; }
            CExpr *rhs;
            if (s->kind == S_INCDEC) {
                if (!type_is_number(read->type)) { error_at(loc, "`%s` works on numbers, but this is `%s`", tok_name((Tok)s->op), type_str(read->type)); return; }
                rhs = type_is_float(read->type) ? ce_new(CE_FLOAT, read->type, loc) : ce_int(1, read->type, loc);
                if (type_is_float(read->type)) rhs->fval = 1.0;
            } else {
                Type *want = (bop == T_SHL || bop == T_SHR) ? NULL : (read->type->kind == TY_LIST && bop == T_STAR) ? t_int : read->type;
                if (user_operand_type(read->type, bop)) want = user_operand_type(read->type, bop);
                rhs = check_expr(ctx, s->values[0], want);
            }
            CExpr *val = binary_values(ctx, bop, read, rhs, loc);
            val = coerce(ctx, val, vt, loc, "the assignment");
            if (val->type->kind != TY_ERROR) emit_set(ctx, recv, key, val, loc);
            return;
        }
        // the right side first, as in every assignment
        CExpr *val = check_expr_to(ctx, s->values[0], vt, "the assignment");
        if (val->type->kind == TY_ERROR) return;
        if (!(is_pure(recv) && is_pure(key)) && !is_pure(val)) val = to_tmp(ctx, val);
        emit_set(ctx, recv, key, val, loc);
        return;
    }
    CExpr *place = check_place(ctx, target, true, "assign to");
    if (place->type->kind == TY_ERROR) { if (s->nvalues) check_expr(ctx, s->values[0], NULL); return; }
    if (s->kind == S_INCDEC || s->op != T_ASSIGN) {
        int bop = s->kind == S_INCDEC ? (s->op == T_INC ? T_PLUS : T_MINUS) : binop_of_assign(s->op);
        if (place->kind == CE_VAR && place->var->da >= 0 && place->var->fn == ctx->fn &&
            !(ctx->flow.assigned[place->var->da / 64] & (1ull << (place->var->da % 64))) && !ctx->flow.dead)
            error_at(loc, "`%s` may not have a value yet here", place->var->name);
        // `m[k] += v` with `k` missing starts from the empty value (SPEC 4.5)
        if (!map_change(ctx, place)) { if (s->nvalues) check_expr(ctx, s->values[0], NULL); return; }
        place = stabilize_place(ctx, place);
        CExpr *rhs;
        Type *pt = type_strip(place->type);         // arithmetic on an `Index` is arithmetic on an `int`; the result is tested as it is stored
        if (s->kind == S_INCDEC) {
            if (!type_is_number(pt)) { error_at(loc, "`%s` works on numbers, but this is `%s`", tok_name((Tok)s->op), type_str(place->type)); return; }
            rhs = type_is_float(pt) ? ce_new(CE_FLOAT, pt, loc) : ce_int(1, pt, loc);
            if (type_is_float(pt)) rhs->fval = 1.0;
        } else {
            Type *want = (bop == T_SHL || bop == T_SHR) ? NULL :
                         (pt->kind == TY_LIST && bop == T_STAR) ? t_int : pt;
            if (user_operand_type(pt, bop)) want = user_operand_type(pt, bop);
            rhs = check_expr(ctx, s->values[0], want);
        }
        CExpr *read = strip_cond(ce_copy(place));
        if (read->kind == CE_MAP_GET) read->checked = true;
        read->place_read = true;
        CExpr *val = binary_values(ctx, bop, read, rhs, loc);
        val = coerce(ctx, val, place->type, loc, "the assignment");
        CStmt *as = cs_assign(place, val, loc);
        as->compound = true;
        emit(ctx, as);
        note_assigned(ctx, place, loc);
        return;
    }
    CExpr *val = check_expr_to(ctx, s->values[0], place->type, "the assignment");
    emit(ctx, cs_assign(place, val, loc));
    note_assigned(ctx, place, loc);
}

// ---------------------------------------------------------------- statements

// A class's invariants hold whenever none of its methods is running: each method tests them coming in and going out.
static void emit_class_invariants(FnCtx *ctx) {
    if (ctx->nclass_inv) emit_contract_checks(ctx, ctx->class_inv, ctx->nclass_inv, STOP_INVARIANT);
}

// What a function owes on the way out, for a `return` that is not written as one (`try`
// handing a failure back): its `ensures`, with `result` standing for the value handed back,
// and its class's invariants.
void emit_exit_checks(FnCtx *ctx, CVar *result) {
    FuncDecl *d = ctx->fn->decl;
    if (d && d->nensures && !ctx->fn->is_ctor && !ctx->fn->is_lambda) {
        CVar *save = ctx->result_var;
        ctx->result_var = result;
        emit_contract_checks(ctx, d->ensures, d->nensures, STOP_ENSURES);
        ctx->result_var = save;
    }
    emit_class_invariants(ctx);
}

// A call of a function by itself, when the function has `decreases`: the measure worked
// out for the new arguments must be smaller than it was on entry, and that one not negative.
CExpr *wrap_decreases(FnCtx *ctx, CExpr *c, Loc loc) {
    Func *f = ctx->fn;
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    push_scope(ctx);
    int off = c->nargs - f->nparams;         // 1 when there is an object the method is called on
    for (int i = 0; i < f->nparams; i++) {
        // the parameter names stand for the new arguments while the measure is worked out
        CVar *p = f->params[i];
        CVar *sh = xalloc(sizeof *sh);
        sh->name = p->name;
        sh->type = p->type;
        sh->id = next_id();
        sh->loc = loc;
        sh->fn = f;
        sh->is_fixed = sh->has_init = sh->used = sh->is_tmp = true;
        sh->da = -1;
        sh->cname = xfmt("d_%d", sh->id);
        if (c->refs && c->refs[i + off]) sh->alias = c->args[i + off];
        else {
            emit(ctx, cs_let(sh, c->args[i + off], loc));
            c->args[i + off] = ce_var(sh, loc);
        }
        vec_push(ctx->scope->vars, sh);
    }
    bool save_c = ctx->in_contract;
    ctx->in_contract = true;
    CExpr *m = check_expr_to(ctx, f->decl->decreases, t_int, "the `decreases` measure");
    ctx->in_contract = save_c;
    note_contract_cond(m, "decreases");
    pop_scope(ctx);
    CExpr *cond = ce_and(ce_cmp(OP_LT, m, ce_var(ctx->dec0, loc), loc), ce_cmp(OP_GE, ce_var(ctx->dec0, loc), ce_int(0, t_int, loc), loc));
    emit(ctx, cs_check(cond, STOP_DECREASES, NULL, loc));
    ctx->out = save;
    CExpr *b = ce_block(sv, c, c->type, loc);
    b->index = DEC_WRAP;
    return b;
}

// `decreases e` on a loop: e is noted at the start of each pass and compared at its end.
typedef struct { CVar *d0; Expr *measure; } LoopDec;
static LoopDec loop_dec_begin(FnCtx *ctx, Stmt *s) {
    LoopDec ld = { NULL, s->decreases };
    if (!s->decreases) return ld;
    ld.d0 = new_tmp(ctx, t_int);
    ld.d0->is_measure = true;
    emit(ctx, cs_let(ld.d0, ce_int(0, t_int, s->loc), s->loc));
    return ld;
}
static CExpr *loop_measure(FnCtx *ctx, LoopDec *ld) {
    bool save = ctx->in_contract;
    ctx->in_contract = true;
    CExpr *m = check_expr_to(ctx, ld->measure, t_int, "the `decreases` measure");
    ctx->in_contract = save;
    note_contract_cond(m, "decreases");
    return m;
}
static void loop_dec_body(FnCtx *ctx, LoopDec *ld, StmtVec *body) {      // goes first in the body
    if (!ld->d0) return;
    StmtVec nb = {0};
    StmtVec *save = ctx->out;
    ctx->out = &nb;
    emit(ctx, cs_assign(ce_var(ld->d0, ld->measure->loc), loop_measure(ctx, ld), ld->measure->loc));
    ctx->out = save;
    for (int i = 0; i < body->len; i++) vec_push(nb, body->data[i]);
    *body = nb;
}
static void loop_dec_step(FnCtx *ctx, LoopDec *ld, StmtVec *step) {      // goes last in what runs between passes
    if (!ld->d0) return;
    Loc loc = ld->measure->loc;
    StmtVec *save = ctx->out;
    ctx->out = step;
    CExpr *cond = ce_and(ce_cmp(OP_LT, loop_measure(ctx, ld), ce_var(ld->d0, loc), loc), ce_cmp(OP_GE, ce_var(ld->d0, loc), ce_int(0, t_int, loc), loc));
    emit(ctx, cs_check(cond, STOP_DECREASES, NULL, loc));
    ctx->out = save;
}

// ---------------------------------------------------------------- using

// The method `close` of a type, when it has the form `void close()` that `using` calls (SPEC 8.9).
// Otherwise NULL, with *why saying what is wrong with it ("" when there is none).
static Func *close_method(Type *t, const char **why) {
    *why = "";
    if (!t || !type_is_user(t)) return NULL;
    Method *m = find_method(t, intern("close"));
    if (!m) return NULL;
    if (m->decl->is_private) { *why = "it is `private`"; return NULL; }
    if (m->decl->ntparams) { *why = "it has type placeholders of its own"; return NULL; }
    Func *f = m->impl ? m->impl : method_instance(m->owner, m->decl, NULL, 0);
    if (f->nparams) *why = f->nparams == 1 ? "it takes one parameter" : xfmt("it takes %d parameters", f->nparams);
    else if (f->ret != t_void) *why = xfmt("it gives `%s`", type_str(f->ret));
    return **why ? NULL : f;
}

bool type_is_closable(Type *t) {
    const char *why;
    return close_method(t, &why) != NULL;
}

// `name.close();` for a resource of a `using` block. The statement closes it, though the
// name is fixed inside the block (a struct's `close` may change the struct).
static void emit_close(FnCtx *ctx, UsingRes *r) {
    Expr *recv = xalloc(sizeof *recv);
    recv->kind = E_CORE;
    recv->loc = r->loc;
    recv->core = ce_var(r->var, r->loc);
    Expr *fld = xalloc(sizeof *fld);
    fld->kind = E_FIELD;
    fld->loc = r->loc;
    fld->a = recv;
    fld->name = intern("close");
    Expr *call = xalloc(sizeof *call);
    call->kind = E_CALL;
    call->loc = r->loc;
    call->a = fld;
    bool fx = r->var->is_fixed, us = r->var->is_using;
    r->var->is_fixed = r->var->is_using = false;
    CExpr *c = check_expr(ctx, call, NULL);
    r->var->is_fixed = fx;
    r->var->is_using = us;
    if (c->type->kind != TY_ERROR) emit(ctx, cs_expr(c));
}

void emit_using_closes(FnCtx *ctx, int min_depth) {
    for (int i = ctx->usings.len - 1; i >= 0; i--)
        if (ctx->usings.data[i].loop_depth >= min_depth) emit_close(ctx, &ctx->usings.data[i]);
}

// `using (A a = ..., B b = ...) { body }`: each resource is declared in turn and is closed on
// every way out after it is declared. The ways out (the end, `return`, `break`, `continue`,
// `try`) each call `close()` themselves, so the core program has no new statement.
static void check_using(FnCtx *ctx, Stmt *s) {
    StmtVec body = {0};
    StmtVec *save = ctx->out;
    ctx->out = &body;
    push_scope(ctx);
    int base = ctx->usings.len;
    for (int i = 0; i < s->nstmts; i++) {
        Stmt *d = s->stmts[i];
        check_stmt(ctx, d);
        FnCtx *owner = NULL;
        CVar *v = lookup_local(ctx, d->name, &owner);
        if (!v || owner != ctx || !v->type || v->type->kind == TY_ERROR) continue;
        if (v->type->kind == TY_CHANNEL || v->type->kind == TY_TASK) {
            // (closing a channel is a message to its receivers, which one sender gives when it knows it is the last)
            if (v->type->kind == TY_CHANNEL)
                error_at(d->loc, "`using` closes what it declares, but `%s` is a `%s`\nnote: closing a channel tells the receivers that no more values will come, and only the last sender knows when that is\nhelp: call `%s.close()` after the last `send`", v->name, type_str(v->type), v->name);
            else
                error_at(d->loc, "`using` closes what it declares, but `%s` is a `%s`, which has nothing to close\nnote: `join()` waits for its result", v->name, type_str(v->type));
            continue;
        }
        const char *why;
        if (!close_method(v->type, &why)) {
            if (*why) {
                error_at(d->loc, "`using` closes `%s` with its method `close`, but %s\nhelp: write it as `void close()`", v->name, why);
                note_at(find_method(v->type, intern("close"))->decl->loc, "`close` is declared here");
            } else if (type_is_user(v->type) && !type_is_or(v->type))
                error_at(d->loc, "`using` closes what it declares, so `%s` must have a method `void close()`, but `%s` has none\nhelp: give `%s` the method `void close()`", v->name, type_str(v->type), type_str(v->type));
            else
                error_at(d->loc, "`using` closes what it declares, so `%s` must have a method `void close()`, but it is `%s`", v->name, type_str(v->type));
            continue;
        }
        v->is_fixed = true;
        v->is_using = true;
        UsingRes r = { v, ctx->loop_depth, d->loc };
        vec_push(ctx->usings, r);
    }
    push_scope(ctx);
    for (int i = 0; i < s->body->nstmts; i++) check_stmt(ctx, s->body->stmts[i]);
    pop_scope(ctx);
    if (!ctx->flow.dead)
        for (int i = ctx->usings.len - 1; i >= base; i--) emit_close(ctx, &ctx->usings.data[i]);
    for (int i = base; i < ctx->usings.len; i++) ctx->usings.data[i].var->is_using = false;
    ctx->usings.len = base;
    pop_scope(ctx);
    ctx->out = save;
    CStmt *b = cs_new(CS_BLOCK, s->loc);
    b->body = body.data;
    b->nbody = body.len;
    emit(ctx, b);
}

// The warning for the one that got away: a local of a `Closable` type, given a new value
// (not a name for one held elsewhere), that is not closed, returned, stored or passed on.
typedef struct { CVar *v; bool away; } Unclosed;
static VEC(Unclosed) unclosed;

static Unclosed *unclosed_of(CVar *v) {
    for (int i = 0; i < unclosed.len; i++) if (unclosed.data[i].v == v) return &unclosed.data[i];
    return NULL;
}
static bool makes_value(CExpr *e) {
    switch (e->kind) {
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_CLOSURE: case CE_NEW: case CE_STRUCT: case CE_ENUM:
    case CE_BLOCK: case CE_INTR:
        return true;
    default: return false;
    }
}
static void unclosed_stmts(CStmt **ss, int n, int pass);
static void unclosed_expr(CExpr *e, int pass) {
    if (!e) return;
    if (pass == 1 && e->kind == CE_VAR) {
        Unclosed *u = unclosed_of(e->var);
        if (u) u->away = true;
        return;
    }
    if (pass == 1 && (e->kind == CE_CALL || e->kind == CE_CALL_VIRT) && e->fn && e->fn->is_method && e->nargs > 0) {
        // a method called on it: not handing it on, unless the method is `close`
        CExpr *r = e->args[0];
        while (r->kind == CE_UPCAST) r = r->a;
        if (r->kind == CE_VAR && unclosed_of(r->var)) {
            if (strcmp(e->fn->name, "close") == 0) unclosed_of(r->var)->away = true;
            for (int i = 1; i < e->nargs; i++) unclosed_expr(e->args[i], pass);
            return;
        }
    }
    if (pass == 1 && e->kind == CE_FIELD && e->a->kind == CE_VAR && unclosed_of(e->a->var)) return;
    if (e->kind == CE_BLOCK) unclosed_stmts(e->stmts, e->nstmts, pass);
    unclosed_expr(e->a, pass);
    unclosed_expr(e->b, pass);
    unclosed_expr(e->c, pass);
    for (int i = 0; i < e->nargs; i++) unclosed_expr(e->args[i], pass);
}
static void unclosed_stmts(CStmt **ss, int n, int pass) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (pass == 0 && s->kind == CS_LET && s->var && !s->var->is_tmp && !s->var->is_using && !s->var->is_param &&
            s->e && makes_value(s->e) && type_is_closable(s->var->type)) {
            Unclosed u = { s->var, false };
            vec_push(unclosed, u);
        }
        unclosed_expr(s->e, pass);
        if (s->target && !(s->kind == CS_ASSIGN && s->target->kind == CE_VAR)) unclosed_expr(s->target, pass);
        unclosed_expr(s->msg, pass);
        unclosed_stmts(s->body, s->nbody, pass);
        unclosed_stmts(s->els, s->nels, pass);
        unclosed_stmts(s->step, s->nstep, pass);
    }
}

void warn_unclosed(Func *f) {
    unclosed.len = 0;
    unclosed_stmts(f->body, f->nbody, 0);
    if (!unclosed.len) return;
    unclosed_stmts(f->body, f->nbody, 1);
    for (int i = 0; i < unclosed.len; i++)
        if (!unclosed.data[i].away)
            warn_at(unclosed.data[i].v->loc, "`%s` is never closed; declare it in `using`", unclosed.data[i].v->name);
}

static void check_return(FnCtx *ctx, Stmt *s) {
    Func *f = ctx->fn;
    Loc loc = s->loc;
    if (ctx->in_global_init) { error_at(loc, "`return` outside a function"); return; }
    if (ctx->is_task) {
        error_at(loc, "`return` cannot leave a parallel body: the other tasks are already running");
        if (s->expr) check_expr(ctx, s->expr, NULL);
        ctx->flow.dead = true;
        return;
    }
    bool in_using = ctx->usings.len > 0;
    if (in_using && s->is_tail)
        error_at(loc, "`tail return` cannot be used inside `using`\nnote: `%s` is closed after the call comes back, so the call is not the last thing the function does\nhelp: write `return`; the call is then an ordinary one", ctx->usings.data[ctx->usings.len - 1].var->name);
    if (f->is_ctor) {
        if (s->expr) error_at(loc, "a constructor does not return a value");
        emit_using_closes(ctx, 0);
        emit_class_invariants(ctx);
        emit(ctx, cs_new(CS_RETURN, loc));
        ctx->flow.dead = true;
        return;
    }
    FuncDecl *d = f->decl;
    int nens = d ? d->nensures : 0;
    int ninv = ctx->nclass_inv;
    if (f->is_generator && ctx->case_loops) {
        error_at(loc, "a generator cannot `return` from inside a `case` that gives a value\nhelp: use a `case` statement");
        ctx->flow.dead = true;
        return;
    }
    if (s->expr && s->expr->kind == E_CASE && !ctx->ret_unknown && !f->is_generator && ctx->ret_type != t_void) {
        // `return case (x) { | P => v; ... };` is `case (x) { | P => return v; ... }`, so that a call
        // that gives an arm's value is a tail call
        Expr *ce = s->expr;
        Stmt *cs = xalloc(sizeof *cs);
        cs->kind = S_CASE;
        cs->loc = ce->loc;
        cs->scrut = ce->a;
        cs->narms = ce->narms;
        cs->arms = xalloc(sizeof(Arm) * (size_t)(ce->narms + 1));
        bool any_call = false;
        for (int i = 0; i < ce->narms; i++) {
            Arm a = ce->arms[i];
            if (a.value) {
                Stmt *r = xalloc(sizeof *r);
                r->kind = S_RETURN;
                r->loc = a.value->loc;
                r->expr = a.value;
                r->tail_if_call = s->is_tail;
                if (a.value->kind == E_CALL) any_call = true;
                a.body = r;
                a.value = NULL;
            } else a.must_leave = true;
            cs->arms[i] = a;
        }
        if (s->is_tail && !any_call)
            error_at(loc, "`tail return case` needs an arm whose value is a call\nhelp: write `return case`; a call that gives an arm's value is a tail call there");
        check_stmt(ctx, cs);
        return;
    }
    if (f->is_generator && s->expr) {
        error_at(loc, "a generator hands back values with `give`; its `return` cannot have a value");
        check_expr(ctx, s->expr, NULL);
        ctx->flow.dead = true;
        return;
    }
    if (!s->expr) {
        if (ctx->ret_unknown) {
            ctx->ret_type = t_void;
            ctx->ret_unknown = false;
            if (!f->is_lambda) set_func_ret(f, t_void);
        }
        if (ctx->ret_type != t_void && ctx->ret_type->kind != TY_ERROR)
            error_at(loc, "this function returns `%s`, so `return` needs a value", type_str(ctx->ret_type));
        emit_using_closes(ctx, 0);
        if (nens) emit_contract_checks(ctx, d->ensures, nens, STOP_ENSURES);
        emit_class_invariants(ctx);
        emit(ctx, cs_new(CS_RETURN, loc));
        ctx->flow.dead = true;
        return;
    }
    if (!ctx->ret_unknown && ctx->ret_type == t_void) {
        error_at(loc, "this function returns nothing (`void`), so `return` cannot have a value");
        check_expr(ctx, s->expr, NULL);
        ctx->flow.dead = true;
        return;
    }
    CExpr *e = check_expr(ctx, s->expr, ctx->ret_unknown ? NULL : ctx->ret_type);
    if (e->kind == CE_BLOCK && e->index == DEC_WRAP) {
        // the `decreases` test goes before the statement, so that the call itself can still be a tail call
        for (int i = 0; i < e->nstmts; i++) emit(ctx, e->stmts[i]);
        e = e->a;
    }
    if (ctx->ret_unknown) {
        if (e->type->kind == TY_NONE || e->type->kind == TY_EMPTY_LIST || e->type->kind == TY_EMPTY_BRACES) {
            if (f->is_lambda) error_at(loc, "cannot work out what this lambda returns\nhelp: write the types of its parameters, as in `(int x) => ...`");
            else error_at(loc, "cannot work out what `%s` returns from this `return`, the first one\nnote: the first `return` with a value says what a function without a written return type gives\nhelp: write the return type before `%s`, or return a value whose type is known first", f->name, f->name);
            e = ce_new(CE_INT, t_error, loc);
        }
        ctx->ret_type = e->type;
        ctx->ret_unknown = false;
        if (!f->is_lambda) set_func_ret(f, e->type);
    }
    if (in_using) {
        // the value is worked out first, then what `using` closes is closed, then the function returns
        e = coerce(ctx, e, ctx->ret_type, s->expr->loc, "the returned value");
        CVar *r = new_tmp(ctx, e->type);
        emit(ctx, cs_let(r, e, loc));
        emit_using_closes(ctx, 0);
        e = ce_var(r, loc);
    }
    // a call in tail position
    bool is_call = e->kind == CE_CALL || e->kind == CE_CALL_VIRT || e->kind == CE_CALL_CLOSURE;
    nens += ninv;           // either kind of test runs after the call comes back
    bool self = !in_using && e->kind == CE_CALL && e->fn == f && !f->is_lambda && e->type == ctx->ret_type && nens == 0;
    if (!in_using && e->kind == CE_CALL_CLOSURE && ctx->self_fn && e->a->kind == CE_VAR && e->a->var == ctx->self_fn && e->type == ctx->ret_type && nens == 0) {
        // a function declared in a block calling itself by its name: it starts again
        CExpr *c = ce_new(CE_CALL, e->type, e->loc);
        c->fn = f;
        c->nargs = e->nargs;
        c->args = e->args;
        e = c;
        self = true;
    }
    if (self && f->is_method) self = e->nargs > 0 && e->args[0]->kind == CE_VAR && e->args[0]->var == f->this_var;
    if (self) for (int i = 0; i < e->nargs; i++) if (e->refs && e->refs[i]) {
        // a ref argument must pass the same ref parameter straight through
        int pi = f->is_method ? i - 1 : i;
        if (!(e->args[i]->kind == CE_VAR && pi >= 0 && e->args[i]->var == f->params[pi])) self = false;
    }
    if (self) {
        CStmt *t = cs_new(CS_TAILCALL, loc);
        t->e = e;
        f->has_self_tail = true;
        emit(ctx, t);
        ctx->flow.dead = true;
        return;
    }
    if (!in_using && (s->is_tail || (s->tail_if_call && is_call))) {
        if (!is_call) error_at(loc, "`tail return` must return a call directly, such as `tail return f(x);`");
        else if (e->type != ctx->ret_type) error_at(loc, "this is not a tail call: the result of the call is converted from `%s` to `%s` afterwards", type_str(e->type), type_str(ctx->ret_type));
        else if (nens) error_at(loc, "this is not a tail call: the function's `ensures`%s checked after the call returns", ninv ? " or its class's `invariant` is" : " is");
        else {
            bool same = e->kind == CE_CALL && !f->is_lambda && !e->fn->is_lambda && e->fn->nparams == f->nparams &&
                        e->fn->is_method == f->is_method && (!f->is_method || e->fn->owner->kind == f->owner->kind);
            if (same) for (int i = 0; i < f->nparams; i++)
                if (e->fn->params[i]->type != f->params[i]->type || e->fn->params[i]->is_ref != f->params[i]->is_ref) same = false;
            if (same && f->is_method && e->fn->owner != f->owner && f->owner->kind == TY_STRUCT) same = false;
            if (!same)
                error_at(loc, "this version of the compiler can only guarantee a tail call to the function itself, or to a function with the same parameter types");
            else {
                CStmt *t = cs_new(CS_TAILCALL, loc);
                t->e = e;
                emit(ctx, t);
                ctx->flow.dead = true;
                return;
            }
        }
    }
    int nerr = error_count;
    e = coerce(ctx, e, ctx->ret_type, s->expr->loc, "the returned value");
    if (error_count != nerr && f->decl && f->decl->ret) note_at(f->decl->ret->loc, "`%s` is declared to return `%s`", f->name, type_str(ctx->ret_type));
    if (nens) {
        CVar *r = new_tmp(ctx, ctx->ret_type);
        r->stop_name = "result";
        emit(ctx, cs_let(r, e, loc));
        CVar *save = ctx->result_var;
        ctx->result_var = r;
        if (d && d->nensures) emit_contract_checks(ctx, d->ensures, d->nensures, STOP_ENSURES);
        ctx->result_var = save;
        emit_class_invariants(ctx);
        e = ce_var(r, loc);
    }
    CStmt *r = cs_new(CS_RETURN, loc);
    r->e = e;
    emit(ctx, r);
    ctx->flow.dead = true;
}

void check_stmt(FnCtx *ctx, Stmt *s) {
    Loc loc = s->loc;
    switch (s->kind) {
    case S_VARDECL: {
        if (s->pat) {
            CExpr *v = check_expr(ctx, s->init, NULL);
            if (v->type->kind == TY_ERROR) return;
            CVar *tmp = new_tmp(ctx, v->type);
            emit(ctx, cs_let(tmp, v, loc));
            int before = ctx->scope->vars.len;
            bind_pattern(ctx, s->pat, ce_var(tmp, loc), s->is_fixed);
            // the variables of one `var` pattern: the warning that they never change is about them all
            static int groups;
            if (!s->is_fixed && ctx->scope->vars.len - before > 1) {
                groups++;
                for (int i = before; i < ctx->scope->vars.len; i++) ctx->scope->vars.data[i]->pat_group = groups;
            }
            return;
        }
        Type *t = s->texpr ? resolve_type(ctx->mod, ctx->tbinds, s->texpr) : NULL;
        if (t == t_void) { error_at(s->texpr->loc, "a variable cannot be `void`"); t = t_error; }
        CExpr *init = NULL;
        if (s->init) {
            init = check_expr(ctx, s->init, t);
            if (t) init = coerce(ctx, init, t, s->init->loc, xfmt("`%s`", s->name));
            else {
                t = init->type;
                // `var` and `fixed` take the type of the value, with its condition (SPEC 5.6)
                if (init->full) { t = init->full; init = coerce(ctx, init, t, s->init->loc, NULL); }
                if (t->kind == TY_NONE || t->kind == TY_EMPTY_LIST || t->kind == TY_EMPTY_BRACES) {
                    error_at(s->init->loc, "cannot work out the type of `%s` from this value\nhelp: write the type instead of `%s`", s->name, s->is_fixed ? "fixed" : "var");
                    t = t_error;
                } else if (t == t_void) {
                    error_at(s->init->loc, "this gives no value, so `%s` cannot be set from it", s->name);
                    t = t_error;
                }
            }
        }
        CVar *v = declare_local(ctx, s->name, t, loc, s->is_fixed, s->init != NULL);
        emit(ctx, cs_let(v, init, loc));
        return;
    }
    case S_ASSIGN: case S_INCDEC:
        check_assign(ctx, s);
        return;
    case S_IF: {
        CExpr *cond = check_cond(ctx, s->cond, "the condition of `if`");
        CStmt *c = cs_new(CS_IF, loc);
        c->e = cond;
        StmtVec tv = {0}, ev = {0};
        Flow f0 = ctx->flow;
        int mark = ctx->narrows.len;
        narrow_from_cond(ctx, s->cond, true);
        check_body_stmts(ctx, s->then_s, &tv);
        pop_narrows(ctx, mark);
        Flow f1 = ctx->flow;
        ctx->flow = f0;
        if (s->else_s) {
            narrow_from_cond(ctx, s->cond, false);
            check_body_stmts(ctx, s->else_s, &ev);
            pop_narrows(ctx, mark);
        }
        Flow f2 = ctx->flow;
        ctx->flow = flow_merge(f1, f2);
        if (f0.dead) ctx->flow.dead = true;
        c->body = tv.data; c->nbody = tv.len;
        c->els = ev.data; c->nels = ev.len;
        emit(ctx, c);
        // when one branch always leaves, the rest of the block knows the other was taken
        if (f1.dead && !f2.dead) narrow_from_cond(ctx, s->cond, false);
        else if (f2.dead && !f1.dead && s->else_s) narrow_from_cond(ctx, s->cond, true);
        return;
    }
    case S_WHILE: {
        forget_narrowings_in(ctx, s->body, NULL);
        emit_contract_checks(ctx, s->invariants, s->ninvariants, STOP_INVARIANT);
        LoopDec ld = loop_dec_begin(ctx, s);
        CExpr *cond = check_cond(ctx, s->cond, "the condition of `while`");
        CStmt *l = cs_new(CS_LOOP, loc);
        l->e = cond;
        Flow f0 = ctx->flow;
        bool save_break = ctx->break_seen;
        ctx->break_seen = false;
        ctx->loop_depth++;
        StmtVec body = {0}, step = {0};
        int mark = ctx->narrows.len;
        narrow_from_cond(ctx, s->cond, true);
        check_body_stmts(ctx, s->body, &body);
        loop_dec_body(ctx, &ld, &body);
        pop_narrows(ctx, mark);
        if (s->ninvariants) {
            StmtVec *save = ctx->out;
            ctx->out = &step;
            emit_contract_checks(ctx, s->invariants, s->ninvariants, STOP_INVARIANT);
            ctx->out = save;
        }
        loop_dec_step(ctx, &ld, &step);
        ctx->loop_depth--;
        Flow fb = ctx->flow;
        ctx->flow = f0;
        for (int k = 0; k < 4; k++) ctx->flow.maybe[k] |= fb.maybe[k];
        ctx->flow.dead = f0.dead || (is_true_lit(s->cond) && !ctx->break_seen);
        bool had_break = ctx->break_seen;
        ctx->break_seen = save_break;
        l->body = body.data; l->nbody = body.len;
        l->step = step.data; l->nstep = step.len;
        emit(ctx, l);
        if (!had_break) narrow_from_cond(ctx, s->cond, false);
        return;
    }
    case S_FORC: {
        push_scope(ctx);
        StmtVec outer = {0};
        StmtVec *save = ctx->out;
        ctx->out = &outer;
        if (s->init_s) check_stmt(ctx, s->init_s);
        forget_narrowings_in(ctx, s->body, s->step_s);
        emit_contract_checks(ctx, s->invariants, s->ninvariants, STOP_INVARIANT);
        LoopDec ld = loop_dec_begin(ctx, s);
        CStmt *l = cs_new(CS_LOOP, loc);
        l->e = s->cond ? check_cond(ctx, s->cond, "the condition of `for`") : NULL;
        Flow f0 = ctx->flow;
        bool save_break = ctx->break_seen;
        ctx->break_seen = false;
        ctx->loop_depth++;
        StmtVec body = {0}, step = {0};
        check_body_stmts(ctx, s->body, &body);
        loop_dec_body(ctx, &ld, &body);
        ctx->flow.dead = false;
        ctx->out = &step;
        if (s->step_s) check_stmt(ctx, s->step_s);
        emit_contract_checks(ctx, s->invariants, s->ninvariants, STOP_INVARIANT);
        loop_dec_step(ctx, &ld, &step);
        ctx->out = &outer;
        ctx->loop_depth--;
        Flow fb = ctx->flow;
        ctx->flow = f0;
        for (int k = 0; k < 4; k++) ctx->flow.maybe[k] |= fb.maybe[k];
        ctx->flow.dead = f0.dead || ((!s->cond || is_true_lit(s->cond)) && !ctx->break_seen);
        ctx->break_seen = save_break;
        l->body = body.data; l->nbody = body.len;
        l->step = step.data; l->nstep = step.len;
        emit(ctx, l);
        ctx->out = save;
        pop_scope(ctx);
        CStmt *b = cs_new(CS_BLOCK, loc);
        b->body = outer.data;
        b->nbody = outer.len;
        emit(ctx, b);
        return;
    }
    case S_FORIN: {
        StmtVec outer = {0};
        StmtVec *save = ctx->out;
        ctx->out = &outer;
        check_forin(ctx, s);
        ctx->out = save;
        CStmt *b = cs_new(CS_BLOCK, loc);
        b->body = outer.data;
        b->nbody = outer.len;
        emit(ctx, b);
        return;
    }
    case S_CASE: {
        StmtVec outer = {0};
        StmtVec *save = ctx->out;
        ctx->out = &outer;
        push_scope(ctx);
        CExpr *v = check_expr(ctx, s->scrut, NULL);
        if (v->type->kind == TY_NONE || v->type->kind == TY_EMPTY_LIST || v->type->kind == TY_EMPTY_BRACES) {
            error_at(s->scrut->loc, "cannot work out the type of the value being matched");
        } else if (v->type->kind != TY_ERROR) {
            CExpr *subj = v;
            if (!(v->kind == CE_VAR && !v->var->alias)) {
                CVar *tmp = new_tmp(ctx, v->type);
                emit(ctx, cs_let(tmp, v, loc));
                subj = ce_var(tmp, loc);
            }
            check_arms(ctx, subj, s->arms, s->narms, loc, "this `case`", NULL);
        }
        pop_scope(ctx);
        ctx->out = save;
        CStmt *b = cs_new(CS_BLOCK, loc);
        b->body = outer.data;
        b->nbody = outer.len;
        emit(ctx, b);
        return;
    }
    case S_RETURN:
        check_return(ctx, s);
        return;
    case S_BREAK: case S_CONTINUE:
        if (ctx->loop_depth == 0) { error_at(loc, "`%s` outside a loop", s->kind == S_BREAK ? "break" : "continue"); return; }
        if (ctx->case_loops && ctx->loop_depth < ctx->case_loops) {
            error_at(loc, "`%s` cannot leave a `case` that gives a value\nnote: an arm of such a `case` gives a value, or leaves the function with `return`, or stops the program\nhelp: use a `case` statement, which can `%s`", s->kind == S_BREAK ? "break" : "continue", s->kind == S_BREAK ? "break" : "continue");
            ctx->flow.dead = true;
            return;
        }
        if (ctx->is_task && s->kind == S_BREAK && ctx->loop_depth == ctx->task_loop_depth) {
            error_at(loc, "`break` cannot leave a `parallel for`: the other passes are already running");
            return;
        }
        if (s->kind == S_BREAK) ctx->break_seen = true;
        emit_using_closes(ctx, ctx->loop_depth);
        emit(ctx, cs_new(s->kind == S_BREAK ? CS_BREAK : CS_CONTINUE, loc));
        ctx->flow.dead = true;
        return;
    case S_ASSERT: case S_CHECK: {
        bool save_q = ctx->allow_quant;
        ctx->allow_quant = true;
        CExpr *cond = check_cond(ctx, s->cond, s->kind == S_ASSERT ? "`assert`" : "`check`");
        ctx->allow_quant = save_q;
        if (s->kind == S_ASSERT) note_contract_cond(cond, "assert");
        CExpr *msg = s->msg ? check_expr_to(ctx, s->msg, t_string, "the message after `else`") : NULL;
        emit(ctx, cs_check(cond, s->kind == S_ASSERT ? STOP_ASSERT : STOP_CHECK, msg, loc));
        narrow_from_cond(ctx, s->cond, true);
        if (is_false_lit(s->cond)) ctx->flow.dead = true;
        return;
    }
    case S_YIELD: {
        Func *f = ctx->fn;
        if (ctx->in_global_init || !f || !f->is_generator) {
            error_at(loc, "`give` can only be used in a function whose return type is `seq[T]`");
            return;
        }
        if (ctx->lock_depth) { error_at(loc, "`give` cannot be used inside `lock`\nnote: the lock would stay held while the generator is paused"); return; }
        if (ctx->usings.len) {
            error_at(loc, "`give` cannot be used inside `using`\nnote: whoever reads the `seq` may never ask for the next value, and then `%s` would never be closed\nhelp: collect the values in a list inside the block, and `give` them after it", ctx->usings.data[ctx->usings.len - 1].var->name);
            return;
        }
        if (ctx->case_loops) { error_at(loc, "`give` cannot be used inside a `case` that gives a value\nhelp: work the value out first, then `give` it"); return; }
        CStmt *y = cs_new(CS_YIELD, loc);
        bool handed_on = s->expr->kind == E_IDENT && strcmp(s->expr->name, "give from") == 0;
        if (!f->yield_type) {
            // the return type was left out: the first `give` says what the values are
            y->e = check_expr(ctx, s->expr, NULL);
            Type *t = y->e->type;
            if (t->kind == TY_NONE || t->kind == TY_EMPTY_LIST || t->kind == TY_EMPTY_BRACES || t == t_void) {
                if (t != t_void) error_at(s->expr->loc, "cannot work out what `%s` gives from this `give`, the first one\nhelp: write the return type before `%s`, as in `seq[int] %s(...)`", f->name, f->name, f->name);
                t = t_error;
            }
            f->yield_type = t;
            set_func_ret(f, t->kind == TY_ERROR ? t : type_stream(t));
        } else
        y->e = check_expr_to(ctx, s->expr, f->yield_type, handed_on ? "each value handed on by `give from`" : "the value handed back by `give`");
        f->nyields++;
        emit(ctx, y);
        return;
    }
    case S_PARALLEL:
        check_parallel_block(ctx, s);
        return;
    case S_LOCK:
        check_lock(ctx, s);
        return;
    case S_FUNC:
        check_nested_func(ctx, s);
        return;
    case S_USING:
        check_using(ctx, s);
        return;
    case S_BLOCK: {
        StmtVec body = {0};
        check_body_stmts(ctx, s, &body);
        CStmt *b = cs_new(CS_BLOCK, loc);
        b->body = body.data;
        b->nbody = body.len;
        emit(ctx, b);
        return;
    }
    case S_EXPR: {
        CExpr *e = check_expr(ctx, s->expr, NULL);
        if (e->type->kind == TY_ERROR) return;
        bool ok = e->kind == CE_CALL || e->kind == CE_CALL_VIRT || e->kind == CE_CALL_CLOSURE ||
                  e->kind == CE_INTR || e->kind == CE_BLOCK;
        if (!ok) { error_at(loc, "the value of this expression is not used\nhelp: a statement must do something: keep the value in a variable, pass it on, or remove the line"); return; }
        emit(ctx, cs_expr(e));
        return;
    }
    }
}

// ---------------------------------------------------------------- functions

static CExpr *this_field(FnCtx *ctx, int index, Loc loc) {
    TypeInfo *ti = type_info(ctx->this_type);
    return ce_field(ce_var(ctx->this_var, loc), index, ti->fields[index].type, loc);
}

static void ctor_prologue(FnCtx *ctx, Func *f) {
    FuncDecl *d = f->decl;
    Type *cls = f->owner;
    TypeInfo *ti = type_info(cls);
    Type *parent = ti->parent;
    ctx->nfield_proxy = ti->nfields;
    ctx->field_proxy = xalloc(sizeof(CVar *) * (size_t)(ti->nfields + 1));
    for (int i = 0; i < ti->nfields; i++) {
        CVar *p = xalloc(sizeof *p);
        p->name = ti->fields[i].name;
        p->type = ti->fields[i].type;
        p->fn = f;
        p->is_fixed = ti->fields[i].is_fixed;
        p->is_field_proxy = true;
        p->da = ctx->nda < 256 ? ctx->nda++ : -1;
        ctx->field_proxy[i] = p;
    }
    int ninherited = parent ? type_info(parent)->nfields : 0;
    bool calls_super = d->body && d->body->nstmts > 0 && d->body->stmts[0]->kind == S_EXPR &&
                       d->body->stmts[0]->expr->kind == E_CALL && d->body->stmts[0]->expr->a->kind == E_SUPER;
    if (parent && !calls_super) {
        TypeInfo *pi = type_info(parent);
        if (pi->nctors > 0) {
            Func *pc = pi->ctors[0];
            if (pc->nparams > 0) {
                error_at(d->loc, "this constructor must start with `super(...);`\nnote: `%s` has a constructor that takes arguments", type_str(parent));
            } else {
                CExpr *call = ce_new(CE_CALL, t_void, d->loc);
                call->fn = pc;
                call->nargs = 1;
                call->args = xalloc(sizeof(CExpr *));
                CExpr *up = ce_new(CE_UPCAST, parent, d->loc);
                up->a = ce_var(ctx->this_var, d->loc);
                call->args[0] = up;
                emit(ctx, cs_expr(call));
            }
            for (int i = 0; i < ninherited; i++) da_assign(ctx, ctx->field_proxy[i], d->loc);
        } else {
            for (int i = 0; i < ninherited; i++) {
                Field *fl = &ti->fields[i];
                if (!fl->decl->def) continue;
                Module *save = ctx->mod;
                ctx->mod = fl->owner->decl->module;
                CExpr *v = check_expr_to(ctx, fl->decl->def, fl->type, "the field's default value");
                ctx->mod = save;
                emit(ctx, cs_assign(this_field(ctx, i, d->loc), v, d->loc));
                da_assign(ctx, ctx->field_proxy[i], d->loc);
            }
        }
    }
    if (calls_super && !parent) error_at(d->body->stmts[0]->loc, "`super(...)` is only for a class that has a parent class");
    if (!calls_super) {
        for (int i = ninherited; i < ti->nfields; i++) {
            Field *fl = &ti->fields[i];
            if (!fl->decl->def) continue;
            CExpr *v = check_expr_to(ctx, fl->decl->def, fl->type, "the field's default value");
            emit(ctx, cs_assign(this_field(ctx, i, d->loc), v, d->loc));
            da_assign(ctx, ctx->field_proxy[i], d->loc);
        }
    }
}

// Called right after `super(...)` has been checked as the first statement.
void ctor_after_super(FnCtx *ctx, Loc loc) {
    Type *cls = ctx->fn->owner;
    TypeInfo *ti = type_info(cls);
    int ninherited = ti->parent ? type_info(ti->parent)->nfields : 0;
    for (int i = 0; i < ninherited; i++) da_assign(ctx, ctx->field_proxy[i], loc);
    for (int i = ninherited; i < ti->nfields; i++) {
        Field *fl = &ti->fields[i];
        if (!fl->decl->def) continue;
        CExpr *v = check_expr_to(ctx, fl->decl->def, fl->type, "the field's default value");
        emit(ctx, cs_assign(this_field(ctx, i, loc), v, loc));
        da_assign(ctx, ctx->field_proxy[i], loc);
    }
}

// The `old(e)` calls inside a condition.
typedef VEC(Expr *) ExprVec;
static void collect_old(Expr *e, ExprVec *out) {
    if (!e) return;
    if (e->kind == E_CALL && e->a && e->a->kind == E_IDENT && strcmp(e->a->name, "old") == 0) { vec_push(*out, e); return; }
    collect_old(e->a, out);
    collect_old(e->b, out);
    collect_old(e->c, out);
    for (int i = 0; i < e->nitems; i++) {
        if (e->items) collect_old(e->items[i], out);
        if (e->vals) collect_old(e->vals[i], out);
    }
    for (int i = 0; i < e->nparts; i++) if (e->parts[i].is_expr) collect_old(e->parts[i].e, out);
}

// What a foreign function promises about its result cannot be tested from here: it is taken on trust.
static void trust_ensures(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_CHECK && s->stop == STOP_ENSURES) s->proved = true;
        trust_ensures(s->body, s->nbody);
        trust_ensures(s->els, s->nels);
    }
}

static void check_func_in(Func *f, FnCtx *outer, FnCtx *done);

static FuncDecl *find_nested(Stmt *s, const char *name) {
    if (!s) return NULL;
    if (s->kind == S_FUNC) {
        if (s->fn->name == name) return s->fn;
        return find_nested(s->fn->body, name);
    }
    FuncDecl *r = NULL;
    if (s->kind == S_BLOCK) for (int i = 0; i < s->nstmts && !r; i++) r = find_nested(s->stmts[i], name);
    for (int i = 0; i < s->narms && !r; i++) r = find_nested(s->arms[i].body, name);
    if (!r) r = find_nested(s->then_s, name);
    if (!r) r = find_nested(s->else_s, name);
    if (!r) r = find_nested(s->body, name);
    if (!r) r = find_nested(s->init_s, name);
    return r;
}

// A name that was not found: when a function of that name is declared in a block of this
// function, where it cannot be seen from here, a note says where it is.
void note_nested_elsewhere(FnCtx *ctx, const char *name) {
    Func *f = ctx->fn;
    while (f && f->is_lambda && f->outer) f = f->outer;
    if (!f || !f->decl) return;
    FuncDecl *d = find_nested(f->decl->body, name);
    for (int i = 0; !d && i < f->decl->narms; i++) d = find_nested(f->decl->arms[i].body, name);
    if (d) note_at(d->loc, "`%s` is declared here; a function declared in a block can be used only from its declaration to the end of that block", name);
}

static bool cexpr_uses_var(CExpr *e, CVar *v);
static bool cstmts_use_var(CStmt **ss, int n, CVar *v) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (cexpr_uses_var(s->e, v) || cexpr_uses_var(s->target, v) || cstmts_use_var(s->body, s->nbody, v) ||
            cstmts_use_var(s->els, s->nels, v) || cstmts_use_var(s->step, s->nstep, v)) return true;
    }
    return false;
}
static bool cexpr_uses_var(CExpr *e, CVar *v) {
    if (!e) return false;
    if (e->kind == CE_VAR && e->var == v) return true;
    if (cexpr_uses_var(e->a, v) || cexpr_uses_var(e->b, v) || cexpr_uses_var(e->c, v)) return true;
    for (int i = 0; i < e->nargs; i++) if (cexpr_uses_var(e->args[i], v)) return true;
    return cstmts_use_var(e->stmts, e->nstmts, v);
}

void check_func(Func *f) {
    if (f->state != 0) return;
    check_func_in(f, NULL, NULL);
}

// A function declared in a block. It is checked as a lambda is: what it uses from around
// it becomes its own copies, taken where it is declared. Its name is a fixed local from
// there to the end of the block, holding the function as a value.
void check_nested_func(FnCtx *ctx, Stmt *s) {
    FuncDecl *d = s->fn;
    bool bad = false;
    for (int i = 0; i < d->nparams; i++) {
        Param *p = &d->params[i];
        if (!p->type) {
            error_at(p->loc, "a function declared in a block writes the type of each parameter, as in `int %s`\nnote: it is called through its value, so its types are needed where it is declared\nhelp: or declare `%s` outside the function, where the types can be left out", p->name, d->name);
            bad = true;
        } else if (p->is_ref) {
            error_at(p->loc, "a function declared in a block cannot take a `ref` parameter\nnote: it is called through its value, as a lambda is\nhelp: give back the new value instead, or declare `%s` outside the function", d->name);
            bad = true;
        } else if (p->def) {
            error_at(p->def->loc, "a parameter of a function declared in a block cannot have a default value\nnote: it is called through its value, as a lambda is, and every argument is written\nhelp: declare `%s` outside the function if it needs defaults", d->name);
            bad = true;
        }
    }
    const char *ph; Loc ph_loc;
    if (!bad && nested_placeholder(ctx, d, &ph, &ph_loc)) {
        error_at(ph_loc, "there is no type named `%s`, and a function declared in a block cannot have type placeholders\nhelp: declare `%s` outside the function, where `%s` is a placeholder", ph, d->name, ph);
        bad = true;
    }
    Func *f = bad ? NULL : new_nested_func(ctx, d);
    if (f && f->ret->kind == TY_STREAM) {
        error_at(d->loc, "a function declared in a block cannot be a generator\nhelp: declare `%s` outside the function", d->name);
        bad = true;
    }
    if (bad) {
        declare_local(ctx, d->name, t_error, d->loc, true, true);
        return;
    }
    FnCtx nc;
    check_func_in(f, ctx, &nc);
    f->captures = nc.cap_inner.data;
    f->ncaptures = nc.cap_inner.len;
    vec_push(all_funcs, f);
    CVar *v = declare_local(ctx, d->name, f->ftype, d->loc, true, true);
    v->used = true;
    v->nested_fn = f;
    CExpr *c = ce_new(CE_CLOSURE, f->ftype, d->loc);
    c->fn = f;
    c->nargs = nc.cap_init.len;
    c->args = nc.cap_init.data;
    emit(ctx, cs_let(v, c, d->loc));
}

// The body of f. With an outer function, f is declared in a block of it (see above), and
// done is left with what f captured.
// Whether a body hands back values with `give` (not counting lambdas and functions declared in it).
static bool stmt_gives(Stmt *s) {
    if (!s) return false;
    switch (s->kind) {
    case S_YIELD: return true;
    case S_IF: return stmt_gives(s->then_s) || stmt_gives(s->else_s);
    case S_WHILE: case S_FORIN: case S_LOCK: case S_PARALLEL: return stmt_gives(s->body);
    case S_USING: return stmt_gives(s->body);
    case S_FORC: return stmt_gives(s->body);
    case S_CASE: for (int i = 0; i < s->narms; i++) if (stmt_gives(s->arms[i].body)) return true; return false;
    case S_BLOCK: for (int i = 0; i < s->nstmts; i++) if (stmt_gives(s->stmts[i])) return true; return false;
    default: return false;
    }
}

static void check_func_in(Func *f, FnCtx *outer, FnCtx *done) {
    f->state = 1;
    Func *was_checking = checking_fn;
    checking_fn = f;
    FuncDecl *d = f->decl;
    FnCtx ctx;
    ctx_init(&ctx, f, d->module, outer);
    ctx.ret_type = f->is_ctor ? t_void : f->ret;
    if (!f->is_ctor && !f->ret) ctx.ret_unknown = true;     // left out: the first `return` says
    bool gives = !f->is_ctor && !f->ret && !d->arms && stmt_gives(d->body);    // left out, with `give`: the first `give` says
    if (!f->is_ctor && ((f->ret && f->ret->kind == TY_STREAM) || gives)) {
        ctx.ret_unknown = false;
        f->is_generator = true;
        f->yield_type = gives ? NULL : f->ret->elem;
        ctx.ret_type = t_void;
        if (d->nensures) error_at(d->ensures[0]->loc, "a generator has no single result, so it cannot have `ensures`");
        for (int i = 0; i < f->nparams; i++)
            if (f->params[i]->is_ref) error_at(f->params[i]->loc, "a generator cannot take a `ref` parameter\nnote: it keeps running after the call returns");
    }
    f->is_strict = d->is_strict;
    if (f->is_method) { ctx.this_type = f->owner; ctx.this_var = f->this_var; }
    ctx.in_ctor = f->is_ctor;
    StmtVec body = {0};
    ctx.out = &body;
    push_scope(&ctx);
    for (int i = 0; i < f->nparams; i++) {
        check_name_free(&ctx, f->params[i]->name, f->params[i]->loc);
        vec_push(ctx.scope->vars, f->params[i]);
    }
    if (d->foreign) check_foreign_signature(f);
    CStmt *self_let = NULL;
    if (outer) {
        // the function's own name, for calling itself: the same function with the same copies
        CVar *sv = xalloc(sizeof *sv);
        sv->name = d->name;
        sv->type = f->ftype;
        sv->id = next_id();
        sv->loc = d->loc;
        sv->fn = f;
        sv->is_fixed = sv->has_init = true;
        sv->da = -1;
        sv->cname = xfmt("v_%s", d->name);
        vec_push(ctx.scope->vars, sv);
        ctx.self_fn = sv;
        CExpr *c = ce_new(CE_CLOSURE, f->ftype, d->loc);
        c->fn = f;
        self_let = cs_let(sv, c, d->loc);
        emit(&ctx, self_let);
    }
    if (f->is_method && f->owner->kind == TY_CLASS) {
        // the invariants of the class and of every class it extends
        VEC(Expr *) inv = {0};
        for (Type *c = f->owner; c; c = type_info(c)->parent)
            for (int i = 0; i < c->decl->ninvariants; i++) vec_push(inv, c->decl->invariants[i]);
        ctx.class_inv = inv.data;
        ctx.nclass_inv = inv.len;
    }
    if (!f->is_ctor && !d->is_abstract) emit_class_invariants(&ctx);
    emit_contract_checks(&ctx, d->requires, d->nrequires, STOP_REQUIRES);
    if (d->decreases && !f->is_ctor && !f->is_generator) {
        ctx.in_contract = true;
        CExpr *m = check_expr_to(&ctx, d->decreases, t_int, "the `decreases` measure");
        ctx.in_contract = false;
        CVar *d0 = new_tmp(&ctx, t_int);
        d0->is_measure = true;
        emit(&ctx, cs_let(d0, m, d->decreases->loc));
        ctx.dec0 = d0;
    }
    if (d->nensures) {
        // every old(e) in the `ensures` is worked out now, while e still has its value from the start
        ExprVec olds = {0};
        for (int i = 0; i < d->nensures; i++) collect_old(d->ensures[i], &olds);
        ctx.old_exprs = olds.data;
        ctx.nold = olds.len;
        ctx.old_vars = xalloc(sizeof(CVar *) * (size_t)(olds.len + 1));
        ctx.in_contract = true;
        for (int i = 0; i < olds.len; i++) {
            Expr *call = olds.data[i];
            CExpr *v = call->nitems == 1 ? check_expr(&ctx, call->items[0], NULL) : NULL;
            if (!v) { error_at(call->loc, "`old(...)` takes one expression"); v = ce_int(0, t_int, call->loc); }
            if (v->type == t_void || v->type->kind == TY_NONE || v->type->kind == TY_EMPTY_LIST || v->type->kind == TY_EMPTY_BRACES) {
                error_at(call->loc, "`old(...)` needs an expression with a value of a known type");
                v = ce_int(0, t_int, call->loc);
            }
            ctx.old_vars[i] = new_tmp(&ctx, v->type);
            ctx.old_vars[i]->stop_name = source_call_text(call->loc);
            emit(&ctx, cs_let(ctx.old_vars[i], v, call->loc));
        }
        ctx.in_contract = false;
    }
    if (f->is_ctor) ctor_prologue(&ctx, f);
    if (d->cond_of) {
        // `type Name = T where c;`: the function returns c, which may use what a contract may
        ctx.in_contract = true;
        ctx.allow_quant = true;
        int errs = error_count;
        CExpr *c = check_cond(&ctx, d->cond_of->cond, xfmt("the condition of `%s`", d->cond_of->name));
        ctx.in_contract = false;
        ctx.allow_quant = false;
        note_contract_cond(c, xfmt("type %s", d->cond_of->name));
        if (errs == error_count && !cexpr_uses_var(c, f->params[0]))
            error_at(d->cond_of->cond->loc, "the condition of `%s` does not use `value`\nnote: the condition says which values of `%s` belong to `%s`, and `value` names the one being tested\nhelp: write it in terms of `value`, as in `type %s = %s where value >= 0;`",
                     d->cond_of->name, type_str(f->params[0]->type), d->cond_of->name, d->cond_of->name, type_str(f->params[0]->type));
        f->cond_expr = c;
        CStmt *r = cs_new(CS_RETURN, d->cond_of->cond->loc);
        r->e = c;
        emit(&ctx, r);
        ctx.flow.dead = true;
    } else if (d->arms) {
        if (f->nparams == 0) {
            error_at(d->loc, "`%s` is written by cases but has no parameter to match%s", f->name,
                     f->owner && f->owner->kind == TY_ENUM ? "\nnote: the cases of a method match its parameters, not `this`\nhelp: match `this` with `case (this) { ... }`" : "");
            ctx.flow.dead = true;     // (and no second error about the end)
        } else {
            push_scope(&ctx);
            CExpr *subj;
            if (f->nparams == 1) subj = read_var(&ctx, f->params[0], &ctx, d->loc);
            else {
                Type *parts[64];
                subj = ce_new(CE_TUPLE, NULL, d->loc);
                subj->nargs = f->nparams;
                subj->args = xalloc(sizeof(CExpr *) * (size_t)f->nparams);
                for (int i = 0; i < f->nparams && i < 64; i++) {
                    subj->args[i] = read_var(&ctx, f->params[i], &ctx, d->loc);
                    parts[i] = subj->args[i]->type;
                }
                subj->type = type_tuple(parts, f->nparams);
            }
            check_arms(&ctx, subj, d->arms, d->narms, d->loc, xfmt("the cases of `%s`", f->name), NULL);
            pop_scope(&ctx);
        }
    } else if (d->body) {
        for (int i = 0; i < d->body->nstmts; i++) {
            check_stmt(&ctx, d->body->stmts[i]);
        }
    } else if (d->is_abstract) {
        // a method declared without a body: no object it could run on can be made
        emit(&ctx, cs_new(CS_UNREACHABLE, d->loc));
        ctx.flow.dead = true;
    }
    if (f->is_generator && !f->ret) set_func_ret(f, t_error);      // no `give` was reached
    if (ctx.ret_unknown) {
        // no `return` gave a value: it gives nothing
        ctx.ret_unknown = false;
        ctx.ret_type = t_void;
        set_func_ret(f, t_void);
    }
    if (f->is_ctor) {
        TypeInfo *ti = type_info(f->owner);
        if (!ctx.flow.dead || true) {
            for (int i = 0; i < ti->nfields; i++) {
                CVar *p = ctx.field_proxy[i];
                if (p->da >= 0 && !(ctx.flow.assigned[p->da / 64] & (1ull << (p->da % 64))) && !ctx.flow.dead)
                    error_at(d->end_loc, "the constructor of `%s` does not give the field `%s` a value on every path", type_str(f->owner), p->name);
            }
        }
        if (!ctx.flow.dead) emit_class_invariants(&ctx);
    } else if (f->is_generator) {
        if (f->mutates_this) error_at(d->loc, "a generator cannot change the struct it is called on: it works on its own copy");
    } else if (f->ret != t_void && f->ret->kind != TY_ERROR && !ctx.flow.dead) {
        error_at(d->end_loc, "`%s` returns `%s`, but its end can be reached without returning a value\nhelp: add a `return` here, or make sure every path before it returns", f->name, type_str(f->ret));
    } else if (f->ret == t_void && !ctx.flow.dead) {
        if (d->nensures) emit_contract_checks(&ctx, d->ensures, d->nensures, STOP_ENSURES);
        emit_class_invariants(&ctx);
    }
    pop_scope(&ctx);
    if (self_let) {
        if (!ctx.self_fn->used) {
            // never calls itself: the value is not made
            for (int i = 0; i + 1 < body.len; i++) body.data[i] = body.data[i + 1];
            body.len--;
        } else {
            CExpr *c = self_let->e;
            c->nargs = ctx.cap_inner.len;
            c->args = xalloc(sizeof(CExpr *) * (size_t)(c->nargs + 1));
            for (int i = 0; i < c->nargs; i++) c->args[i] = ce_var(ctx.cap_inner.data[i], d->loc);
        }
    }
    f->body = body.data;
    f->nbody = body.len;
    f->state = 2;
    checking_fn = was_checking;
    if (d->foreign) trust_ensures(f->body, f->nbody);
    else warn_unclosed(f);
    if (done) *done = ctx;
}

extern Func *init_func;

void check_global_inits(Func *init, void *order_) {
    VEC(Module *) *order = order_;
    FnCtx ctx;
    ctx_init(&ctx, init, init->module, NULL);
    ctx.ret_type = t_void;
    ctx.in_global_init = true;
    StmtVec body = {0};
    ctx.out = &body;
    push_scope(&ctx);
    for (int i = 0; i < order->len; i++) {
        Module *m = order->data[i];
        ctx.mod = m;
        for (int k = 0; k < m->nglobals; k++) {
            GlobalDecl *g = m->globals[k];
            CVar *v = g->var;
            CExpr *e = check_expr_to(&ctx, g->init, v->type, xfmt("the global `%s`", g->name));
            v->ginit = e;
            emit(&ctx, cs_assign(ce_var(v, g->loc), e, g->loc));
            vec_push(all_globals, v);
        }
    }
    pop_scope(&ctx);
    init->body = body.data;
    init->nbody = body.len;
}
