// Parallel code: `parallel for`, `parallel { }`, `parallel [ ... ]`, `lock`.
//
// The body of a parallel form becomes a *task*: a function that the run-time library
// calls from several threads. A task reaches the variables around it in place (the
// code that started the tasks waits for all of them), so what has to be decided when
// compiling is that no two tasks can touch the same place while one of them changes
// it. That is done in two parts once the whole program has been checked:
//
//   1. what each function may change outside its own variables (globals, fields of
//      class instances), followed through every call, so a task cannot reach shared
//      state by calling something;
//   2. how each task uses each outer variable. A pass of a loop may change only the
//      element at its own position (`out[i]`, or its own stripe `m[i * w + j]`), and
//      nothing may look at what another pass may be changing. The statements of a
//      `parallel` block must use different variables.
//
// `spawn call` is here too. A spawned call runs on a thread of its own and nothing waits
// for it, so it reaches nothing in place: its arguments are copied in, and what has to be
// decided when compiling is that no object (class instance, stream) goes with them and
// that the code it runs, through every call, leaves alone the globals that can change.
#include "check.h"

bool program_uses_threads;
static CExpr *ce_error(Loc loc) { return ce_new(CE_INT, t_error, loc); }

typedef struct {
    Func **tasks; int ntasks;       // one for a loop, one per statement for a block
    CExpr **closures;               // how each task is created: the arguments are the outer variables
    CVar *dvars[4]; int ndvars;     // loop: variables whose value differs between passes
    CStmt *prep;                    // an empty block before the tasks start
    Loc loc;
    bool is_loop;
} Region;
static VEC(Region) regions;

// ---------------------------------------------------------------- building a task

typedef struct { Func *f; FnCtx tc; StmtVec body; CVar *lo, *hi, *chunk; } TaskB;

static CVar *task_param(Func *f, const char *what) {
    CVar *v = xalloc(sizeof *v);
    v->name = "";
    v->type = t_int;
    v->id = next_id();
    v->fn = f;
    v->is_param = v->is_fixed = v->has_init = v->used = v->is_tmp = true;
    v->da = -1;
    v->cname = xfmt("%s_%d", what, v->id);
    return v;
}

static void task_begin(FnCtx *ctx, TaskB *t) {
    Func *f = new_lambda_func(ctx, NULL);
    f->name = "parallel task";
    f->is_task = true;
    t->f = f;
    ctx_init(&t->tc, f, ctx->mod, ctx);
    t->tc.is_task = true;
    t->tc.ret_type = t_void;
    t->tc.task_loop_depth = -1;
    memset(&t->body, 0, sizeof t->body);
    t->tc.out = &t->body;
    push_scope(&t->tc);
    t->lo = task_param(f, "lo");
    t->hi = task_param(f, "hi");
    t->chunk = task_param(f, "chunk");
    f->nparams = 3;
    f->params = xalloc(sizeof(CVar *) * 3);
    f->params[0] = t->lo; f->params[1] = t->hi; f->params[2] = t->chunk;
}

static CExpr *task_end(FnCtx *ctx, TaskB *t, Loc loc) {
    pop_scope(&t->tc);
    Func *f = t->f;
    Type *pt[3] = { t_int, t_int, t_int };
    f->ret = t_void;
    f->ftype = type_func(pt, 3, t_void);
    f->body = t->body.data;
    f->nbody = t->body.len;
    f->captures = t->tc.cap_inner.data;
    f->ncaptures = t->tc.cap_inner.len;
    vec_push(all_funcs, f);
    CExpr *c = ce_new(CE_CLOSURE, f->ftype, loc);
    c->fn = f;
    c->nargs = t->tc.cap_init.len;
    c->args = t->tc.cap_init.data;
    c->refs = xalloc(sizeof(bool) * (size_t)(c->nargs + 1));
    for (int i = 0; i < c->nargs; i++) {
        CVar *inner = f->captures[i];
        c->refs[i] = inner->is_ref;
        if (inner->is_ref && inner->mutated && c->args[i]->kind == CE_VAR) {
            // what a task changes is changed out here too
            CVar *src = c->args[i]->var;
            src->mutated = true;
            if (src->is_this) ctx->fn->mutates_this = true;
        }
    }
    return c;
}

static bool par_allowed(FnCtx *ctx, Loc loc) {
    if (ctx->in_global_init) { error_at(loc, "parallel code cannot be used in the starting value of a global"); return false; }
    for (FnCtx *c = ctx; c; c = c->outer)
        if (c->in_ctor) { error_at(loc, "parallel code cannot be used in a constructor: the object is not complete yet"); return false; }
    return true;
}

// ---------------------------------------------------------------- reduce

static CExpr *ce_float(double v, Type *t, Loc loc) {
    CExpr *e = ce_new(CE_FLOAT, t, loc);
    e->fval = v;
    return e;
}

static const char *rd_name(int op) {
    return op == T_PLUS ? "+" : op == T_STAR ? "*" : op == T_ANDAND ? "&&" : op == T_OROR ? "||" : op == RD_MIN ? "min" : "max";
}

static bool rd_type_ok(int op, Type *t) {
    if (op == T_ANDAND || op == T_OROR) return t == t_bool;
    if (op == T_PLUS && t->kind == TY_LIST) return true;
    return type_is_number(t);
}

// The value that leaves the other operand unchanged.
static CExpr *rd_neutral(int op, Type *t, Loc loc) {
    if (t == t_bool) return ce_bool(op == T_ANDAND, loc);
    if (t->kind == TY_LIST) return ce_new(CE_LIST, t, loc);
    if (type_is_float(t)) {
        double v = op == T_PLUS ? 0.0 : op == T_STAR ? 1.0 : op == RD_MIN ? __builtin_inf() : -__builtin_inf();
        return ce_float(v, t, loc);
    }
    if (op == T_PLUS) return ce_int(0, t, loc);
    if (op == T_STAR) return ce_int(1, t, loc);
    int bits = type_bits(t);
    bool sg = type_is_signed(t);
    uint64_t maxv = sg ? (bits == 64 ? (uint64_t)INT64_MAX : (1ull << (bits - 1)) - 1) : (bits == 64 ? UINT64_MAX : (1ull << bits) - 1);
    int64_t minv = sg ? (bits == 64 ? INT64_MIN : -(int64_t)(1ull << (bits - 1))) : 0;
    return ce_int(op == RD_MIN ? (int64_t)maxv : minv, t, loc);
}

static CExpr *rd_apply(int op, CExpr *a, CExpr *b, Type *t, Loc loc) {
    switch (op) {
    case T_PLUS: return ce_bin(OP_ADD, a, b, t, loc);
    case T_STAR: return ce_bin(OP_MUL, a, b, t, loc);
    case T_ANDAND: return ce_and(a, b);
    case T_OROR: { CExpr *e = ce_new(CE_OR, t_bool, loc); e->a = a; e->b = b; return e; }
    default: {
        CExpr *e = ce_new(CE_COND, t, loc);
        e->a = ce_cmp(op == RD_MIN ? OP_LT : OP_GT, ce_copy(b), ce_copy(a), loc);
        e->b = b;
        e->c = a;
        return e;
    }
    }
}

static CExpr *add1(CVar *v, Loc loc) {
    CExpr *sum = ce_bin(OP_ADD, ce_var(v, loc), ce_int(1, t_int, loc), t_int, loc);
    sum->checked = false;
    return sum;
}

// for c in 0..nch { body(c) }
static void emit_chunk_loop(FnCtx *ctx, CVar *nch, CStmt *(*body)(CVar *c, void *arg), void *arg, Loc loc) {
    CVar *c = new_tmp(ctx, t_int);
    emit(ctx, cs_let(c, ce_int(0, t_int, loc), loc));
    CStmt *loop = cs_new(CS_LOOP, loc);
    loop->e = ce_cmp(OP_LT, ce_var(c, loc), ce_var(nch, loc), loc);
    loop->body = xalloc(sizeof(CStmt *));
    loop->body[0] = body(c, arg);
    loop->nbody = 1;
    loop->step = xalloc(sizeof(CStmt *));
    loop->step[0] = cs_assign(ce_var(c, loc), add1(c, loc), loc);
    loop->nstep = 1;
    emit(ctx, loop);
}

typedef struct { int op; CExpr *place; Type *t; CVar *accs; CVar *mine; Loc loc; } Red;

static CStmt *combine_stmt(CVar *c, void *arg) {
    Red *r = arg;
    Loc loc = r->loc;
    CExpr *part = ce_index(ce_var(r->accs, loc), ce_var(c, loc), r->t, false, loc);
    if (r->t->kind == TY_LIST) return cs_expr(ce_intr(I_LIST_EXTEND, t_void, loc, 2, ce_copy(r->place), part));
    return cs_assign(ce_copy(r->place), rd_apply(r->op, ce_copy(r->place), part, r->t, loc), loc);
}

// ---------------------------------------------------------------- parallel for, parallel [...]

static CExpr *cond_int(CExpr *c, CExpr *a, CExpr *b, Loc loc) {
    CExpr *e = ce_new(CE_COND, t_int, loc);
    e->a = c;
    e->b = a;
    e->c = b;
    return e;
}

// How many passes `lo..hi by s` has: (hi - lo - 1) / s + 1 when s > 0 and hi > lo, the same
// the other way round when s < 0, and otherwise none.
static CExpr *range_count(CVar *lo, CVar *hi, CExpr *s, int sign, Loc loc) {
    CExpr *up = NULL, *down = NULL;
    if (sign >= 0) {
        CExpr *d = ce_bin(OP_SUB, ce_bin(OP_SUB, ce_var(hi, loc), ce_var(lo, loc), t_int, loc), ce_int(1, t_int, loc), t_int, loc);
        d->checked = false;
        CExpr *q = ce_bin(OP_ADD, ce_bin(OP_DIV, d, ce_copy(s), t_int, loc), ce_int(1, t_int, loc), t_int, loc);
        q->checked = false;
        up = cond_int(ce_cmp(OP_GT, ce_var(hi, loc), ce_var(lo, loc), loc), q, ce_int(0, t_int, loc), loc);
    }
    if (sign <= 0) {
        CExpr *d = ce_bin(OP_SUB, ce_bin(OP_SUB, ce_var(lo, loc), ce_var(hi, loc), t_int, loc), ce_int(1, t_int, loc), t_int, loc);
        d->checked = false;
        CExpr *m = s->kind == CE_INT ? ce_int(-s->ival, t_int, loc) : ce_bin(OP_SUB, ce_int(0, t_int, loc), ce_copy(s), t_int, loc);
        CExpr *q = ce_bin(OP_ADD, ce_bin(OP_DIV, d, m, t_int, loc), ce_int(1, t_int, loc), t_int, loc);
        q->checked = false;
        down = cond_int(ce_cmp(OP_GT, ce_var(lo, loc), ce_var(hi, loc), loc), q, ce_int(0, t_int, loc), loc);
    }
    if (sign > 0) return up;
    if (sign < 0) return down;
    return cond_int(ce_cmp(OP_GT, ce_copy(s), ce_int(0, t_int, loc), loc), up, down, loc);
}

// Lowers a loop whose passes run as tasks. With `comp`, the passes build the list a
// comprehension describes, and the variable holding that list is returned.
static CVar *par_loop(FnCtx *ctx, ForVars *fv, Expr *iter_ast, Loc loc, ReduceVar *rv, int nrv, Stmt *stmt, Expr *comp, Type *want_elem) {
    program_uses_threads = true;
    Expr *step_ast = iter_ast->kind == E_RANGE ? iter_ast->c : NULL;     // `a..b by s`: the step is worked out after the range
    if (step_ast) iter_ast->c = NULL;
    CExpr *iter = check_expr(ctx, iter_ast, NULL);
    if (step_ast) iter_ast->c = step_ast;
    Type *it = iter->type;
    if (it->kind == TY_ERROR || !par_allowed(ctx, loc)) return NULL;
    if (it->kind == TY_EMPTY_LIST) { iter = coerce(ctx, iter, type_list(t_int), loc, "the loop"); it = iter->type; }
    if (it->kind != TY_LIST && it->kind != TY_ARRAY && it->kind != TY_RANGE) {
        error_at(iter_ast->loc, "a parallel loop goes through a list, an array or a range, but this is `%s`%s", type_str(it),
                 type_provides(it, BI_ITERABLE) ? xfmt("\nnote: the values of a `%s` come one after the other from `items()`, so they cannot be shared out among the processors\nhelp: collect them first, as in `parallel for x in [y for y in ...]`", type_str(it)) : "");
        return NULL;
    }
    if (fv->v2 && it->kind == TY_RANGE) { error_at(fv->loc, "a range has no positions or keys; use one name: `for x in ...`"); return NULL; }
    if (stmt && stmt->ninvariants) { error_at(stmt->invariants[0]->loc, "a `parallel for` cannot have an `invariant`: its passes do not run one after another"); return NULL; }

    // what is gone through, and how many passes there are
    CVar *src = NULL, *lo0 = NULL, *n = new_tmp(ctx, t_int);
    CExpr *st = NULL;           // the step of `a..b by s`
    int sign = 0;
    if (it->kind == TY_LIST || it->kind == TY_ARRAY) {
        src = new_tmp(ctx, it);
        src->is_snapshot = true;
        emit(ctx, cs_let(src, iter, loc));
        emit(ctx, cs_let(n, it->kind == TY_ARRAY ? ce_int(it->alen, t_int, loc) : ce_intr(I_LEN, t_int, loc, 1, ce_var(src, loc)), loc));
    } else {
        CVar *hi0 = new_tmp(ctx, t_int);
        lo0 = new_tmp(ctx, t_int);
        CExpr *lo, *hi;
        if (iter->kind == CE_RANGE) { lo = iter->a; hi = iter->b; }
        else {
            CVar *r = new_tmp(ctx, it);
            emit(ctx, cs_let(r, iter, loc));
            lo = ce_new(CE_TUPLE_GET, t_int, loc); lo->a = ce_var(r, loc); lo->index = 0;
            hi = ce_new(CE_TUPLE_GET, t_int, loc); hi->a = ce_var(r, loc); hi->index = 1;
        }
        emit(ctx, cs_let(lo0, lo, loc));
        emit(ctx, cs_let(hi0, hi, loc));
        if (step_ast) {
            st = range_step(ctx, step_ast, &sign);
            if (!st) return NULL;
            emit(ctx, cs_let(n, range_count(lo0, hi0, st, sign, loc), loc));
        } else {
            CExpr *count = ce_new(CE_COND, t_int, loc);
            count->a = ce_cmp(OP_GT, ce_var(hi0, loc), ce_var(lo0, loc), loc);
            count->b = ce_bin(OP_SUB, ce_var(hi0, loc), ce_var(lo0, loc), t_int, loc);
            count->c = ce_int(0, t_int, loc);
            emit(ctx, cs_let(n, count, loc));
        }
    }

    // variables the passes combine into
    Red *reds = xalloc(sizeof(Red) * (size_t)(nrv + 1));
    int nred = 0;
    CVar *nch = NULL;
    if (nrv || comp) {
        nch = new_tmp(ctx, t_int);
        emit(ctx, cs_let(nch, ce_intr(I_PAR_CHUNKS, t_int, loc, 1, ce_var(n, loc)), loc));
    }
    for (int k = 0; k < nrv; k++) {
        ReduceVar *r = &rv[k];
        FnCtx *owner = NULL;
        CVar *v = lookup_local(ctx, r->name, &owner);
        if (!v) {
            near_start(r->name);
            near_locals(ctx);
            const char *near = near_help();
            error_at(r->loc, "there is no variable named `%s` to combine into%s", r->name, near[0] ? near : "\nhelp: declare it before the loop");
            return NULL;
        }
        for (int q = 0; q < nred; q++)
            if (reds[q].place->var->name == v->name) { error_at(r->loc, "`%s` is listed twice in `reduce`", r->name); return NULL; }
        CExpr *place = read_var(ctx, v, owner, r->loc);
        if (place->type->kind == TY_ERROR) return NULL;
        if (place->kind != CE_VAR) { error_at(r->loc, "`%s` cannot be a `reduce` variable here", r->name); return NULL; }
        if (!require_writable(ctx, place, r->loc, "combine results into", false)) return NULL;
        Type *t = place->type;
        if (!rd_type_ok(r->op, t)) {
            error_at(r->loc, "`reduce (%s: %s)` does not work on `%s`: `%s` combines %s%s", r->name, rd_name(r->op), type_str(t), rd_name(r->op),
                     r->op == T_ANDAND || r->op == T_OROR ? "`bool` values" : r->op == T_PLUS ? "numbers or lists" : "numbers",
                     bi_of_operator(r->op) >= 0 && type_provides(t, bi_of_operator(r->op))
                         ? xfmt("\nnote: each processor starts from the value that changes nothing under `%s`, and the parts are joined in any grouping; for the `%s` of a `%s` neither is known\nhelp: let each pass store its value in a list at its own position, and combine them after the loop", rd_name(r->op), bi_method(bi_of_operator(r->op)), type_str(t)) : "");
            return NULL;
        }
        Red *d = &reds[nred++];
        d->op = r->op;
        d->place = place;
        d->t = t;
        d->loc = r->loc;
        d->accs = new_tmp(ctx, type_list(t));
        CExpr *one = ce_new(CE_LIST, type_list(t), loc);
        one->nargs = 1;
        one->args = xalloc(sizeof(CExpr *));
        one->args[0] = rd_neutral(r->op, t, loc);
        emit(ctx, cs_let(d->accs, ce_intr(I_LIST_REPEAT, type_list(t), loc, 2, one, ce_var(nch, loc)), loc));
    }
    CVar *caccs = NULL;
    CExpr *crep = NULL;
    if (comp) {
        caccs = new_tmp(ctx, t_error);
        CExpr *one = ce_new(CE_LIST, t_error, loc);
        one->nargs = 1;
        one->args = xalloc(sizeof(CExpr *));
        one->args[0] = ce_new(CE_LIST, t_error, loc);
        crep = ce_intr(I_LIST_REPEAT, t_error, loc, 2, one, ce_var(nch, loc));
        emit(ctx, cs_let(caccs, crep, loc));
    }

    CStmt *prep = cs_new(CS_BLOCK, loc);
    emit(ctx, prep);

    // the task: for j in lo..hi { one pass }
    TaskB t;
    task_begin(ctx, &t);
    FnCtx *tc = &t.tc;
    Region rg = {0};
    rg.is_loop = true;
    rg.loc = loc;
    rg.prep = prep;
    rg.dvars[rg.ndvars++] = t.chunk;
    for (int k = 0; k < nred; k++) {
        // inside the task the name stands for the task's own running value
        Red *d = &reds[k];
        CVar *mine = xalloc(sizeof *mine);
        mine->name = d->place->var->name;
        mine->type = d->t;
        mine->id = next_id();
        mine->loc = d->loc;
        mine->fn = t.f;
        mine->has_init = mine->used = mine->mutated = true;
        mine->da = -1;
        mine->cname = xfmt("r_%s_%d", mine->name, mine->id);
        vec_push(tc->scope->vars, mine);
        emit(tc, cs_let(mine, rd_neutral(d->op, d->t, loc), loc));
        d->mine = mine;
    }
    CompState cst = {0};
    if (comp) {
        cst.e = comp;
        cst.want_elem = want_elem;
        cst.out = new_tmp(tc, t_error);
        cst.init = ce_new(CE_LIST, t_error, loc);
        emit(tc, cs_let(cst.out, cst.init, loc));
    }
    CVar *j = new_tmp(tc, t_int);
    emit(tc, cs_let(j, ce_var(t.lo, loc), loc));
    CStmt *loop = cs_new(CS_LOOP, loc);
    loop->e = ce_cmp(OP_LT, ce_var(j, loc), ce_var(t.hi, loc), loc);
    StmtVec lbody = {0};
    tc->out = &lbody;
    tc->loop_depth = 1;
    tc->task_loop_depth = 1;
    push_scope(tc);
    CExpr *elem;
    if (src) elem = ce_index(read_var(tc, src, ctx, loc), ce_var(j, loc), it->elem, false, loc);
    else {
        CExpr *off = ce_var(j, loc);
        if (st) {               // pass j has lo + j * s, which lies in the range and so fits
            off = ce_bin(OP_MUL, off, st->kind == CE_VAR ? read_var(tc, st->var, ctx, loc) : ce_copy(st), t_int, loc);
            off->checked = false;
        }
        elem = ce_bin(OP_ADD, read_var(tc, lo0, ctx, loc), off, t_int, loc);
        elem->checked = false;
    }
    if (fv->pat) {
        CVar *tmp = new_tmp(tc, elem->type);
        emit(tc, cs_let(tmp, elem, loc));
        bind_pattern(tc, fv->pat, ce_var(tmp, loc), true);
    } else if (fv->v2) {
        CVar *pos = declare_local(tc, fv->v1, t_int, fv->loc, true, true);
        pos->used = true;
        emit(tc, cs_let(pos, ce_var(j, loc), loc));
        rg.dvars[rg.ndvars++] = pos;
        CVar *x = declare_local(tc, fv->v2, elem->type, fv->loc, true, true);
        x->used = true;
        emit(tc, cs_let(x, elem, loc));
    } else {
        CVar *x = declare_local(tc, fv->v1, elem->type, fv->loc, true, true);
        x->used = true;
        emit(tc, cs_let(x, elem, loc));
        if (!src) rg.dvars[rg.ndvars++] = x;        // every pass of a range has a different number
    }
    if (comp) comp_body(tc, &cst);
    else for (int k = 0; k < stmt->body->nstmts; k++) check_stmt(tc, stmt->body->stmts[k]);
    pop_scope(tc);
    tc->out = &t.body;
    tc->loop_depth = 0;
    loop->body = lbody.data;
    loop->nbody = lbody.len;
    loop->step = xalloc(sizeof(CStmt *));
    loop->step[0] = cs_assign(ce_var(j, loc), add1(j, loc), loc);
    loop->nstep = 1;
    emit(tc, loop);
    bool failed = false;
    if (comp) {
        if (cst.failed || cst.out->type->kind == TY_ERROR) failed = true;
        else {
            Type *lt = cst.out->type;
            caccs->type = type_list(lt);
            crep->type = caccs->type;
            crep->args[0]->type = caccs->type;
            crep->args[0]->args[0]->type = lt;
        }
    }
    // hand the task's results over, in the slot of its chunk
    for (int k = 0; k < nred && !failed; k++) {
        Red *d = &reds[k];
        CVar *slot = capture_by_ref(tc, d->accs, ctx, loc);
        slot->mutated = true;
        emit(tc, cs_assign(ce_index(ce_var(slot, loc), ce_var(t.chunk, loc), d->t, false, loc), ce_var(d->mine, loc), loc));
    }
    if (comp && !failed) {
        CVar *slot = capture_by_ref(tc, caccs, ctx, loc);
        slot->mutated = true;
        emit(tc, cs_assign(ce_index(ce_var(slot, loc), ce_var(t.chunk, loc), cst.out->type, false, loc), ce_var(cst.out, loc), loc));
    }
    CExpr *clo = task_end(ctx, &t, loc);
    if (failed) return NULL;
    rg.tasks = xalloc(sizeof(Func *));
    rg.tasks[0] = t.f;
    rg.ntasks = 1;
    rg.closures = xalloc(sizeof(CExpr *));
    rg.closures[0] = clo;
    vec_push(regions, rg);
    emit(ctx, cs_expr(ce_intr(I_PAR_FOR, t_void, loc, 2, ce_var(n, loc), clo)));

    // combine, always in the order of the chunks
    for (int k = 0; k < nred; k++) emit_chunk_loop(ctx, nch, combine_stmt, &reds[k], loc);
    if (comp) {
        CVar *res = new_tmp(ctx, cst.out->type);
        emit(ctx, cs_let(res, ce_new(CE_LIST, cst.out->type, loc), loc));
        Red d = { T_PLUS, ce_var(res, loc), cst.out->type, caccs, NULL, loc };
        Red *dp = xalloc(sizeof d);
        *dp = d;
        emit_chunk_loop(ctx, nch, combine_stmt, dp, loc);
        return res;
    }
    return NULL;
}

void check_parallel_for(FnCtx *ctx, Stmt *s) {
    if (s->is_ref) { error_at(s->loc, "`parallel for` cannot be `for ref`\nhelp: change the list by position instead: `for i, x in xs { xs[i] = ...; }`"); return; }
    push_scope(ctx);
    par_loop(ctx, &s->fv, s->iter, s->loc, s->reduces, s->nreduces, s, NULL, NULL);
    pop_scope(ctx);
}

CExpr *check_parallel_comp(FnCtx *ctx, Expr *e, Type *expected) {
    Loc loc = e->loc;
    if (expected && expected->kind == TY_OPT) expected = expected->elem;
    Type *want = expected && expected->kind == TY_LIST ? expected->elem : NULL;
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    int nerr = error_count;
    ctx->out = &sv;
    push_scope(ctx);
    CVar *res = par_loop(ctx, &e->comps[0].vars, e->comps[0].iter, loc, NULL, 0, NULL, e, want);
    pop_scope(ctx);
    ctx->out = save;
    if (!res) {
        if (error_count == nerr) error_at(loc, "cannot work out what this comprehension holds");
        return ce_error(loc);
    }
    return ce_block(sv, ce_var(res, loc), res->type, loc);
}

// ---------------------------------------------------------------- parallel { ... }

void check_parallel_block(FnCtx *ctx, Stmt *s) {
    Loc loc = s->loc;
    program_uses_threads = true;
    if (!par_allowed(ctx, loc)) return;
    Stmt *b = s->body;
    int n = b->nstmts;
    if (n == 0) return;
    Region rg = {0};
    rg.loc = loc;
    rg.tasks = xalloc(sizeof(Func *) * (size_t)n);
    rg.closures = xalloc(sizeof(CExpr *) * (size_t)n);
    rg.ntasks = n;
    Type *pt[3] = { t_int, t_int, t_int };
    CExpr *list = ce_new(CE_LIST, type_list(type_func(pt, 3, t_void)), loc);
    list->nargs = n;
    list->args = xalloc(sizeof(CExpr *) * (size_t)n);
    VarVec assigned = {0};
    for (int k = 0; k < n; k++) {
        TaskB t;
        task_begin(ctx, &t);
        check_stmt(&t.tc, b->stmts[k]);
        // a variable that a task always gives a value has one after the block
        for (int i = 0; i < t.tc.cap_inner.len; i++) {
            CVar *inner = t.tc.cap_inner.data[i];
            if (inner->is_ref && inner->da >= 0 && !t.tc.flow.dead && (t.tc.flow.assigned[inner->da / 64] & (1ull << (inner->da % 64))))
                vec_push(assigned, t.tc.cap_outer.data[i]);
        }
        CExpr *clo = task_end(ctx, &t, loc);
        rg.tasks[k] = t.f;
        rg.closures[k] = clo;
        list->args[k] = clo;
    }
    vec_push(regions, rg);
    emit(ctx, cs_expr(ce_intr(I_PAR_RUN, t_void, loc, 1, list)));
    for (int i = 0; i < assigned.len; i++) da_assign(ctx, assigned.data[i], loc);
}

// ---------------------------------------------------------------- lock

void check_lock(FnCtx *ctx, Stmt *s) {
    Loc loc = s->loc;
    CExpr *m = check_expr(ctx, s->expr, NULL);
    if (m->type->kind == TY_ERROR) return;
    if (m->type->kind != TY_MUTEX) { error_at(s->expr->loc, "`lock` needs a `Mutex`, but this is `%s`", type_str(m->type)); return; }
    push_scope(ctx);
    CVar *v = declare_local(ctx, s->name, m->type->elem, loc, false, true);
    v->is_ref = true;
    v->used = v->mutated = true;
    StmtVec body = {0};
    StmtVec *save = ctx->out;
    ctx->out = &body;
    ctx->lock_depth++;
    for (int i = 0; i < s->body->nstmts; i++) check_stmt(ctx, s->body->stmts[i]);
    ctx->lock_depth--;
    ctx->out = save;
    pop_scope(ctx);
    CStmt *l = cs_new(CS_LOCK, loc);
    l->e = m;
    l->var = v;
    l->body = body.data;
    l->nbody = body.len;
    emit(ctx, l);
}

// ---------------------------------------------------------------- what functions change

typedef struct { Func *from, *to; int kind; const char *name; Type *ftype; Loc loc; } Edge;   // kind: 0 direct, 1 virtual, 2 by method name, 3 by function type
static VEC(Edge) edges;
static Func *cur;

static bool heap_add(Func *f, Type *cls, int idx) {
    for (int i = 0; i < f->nheap; i++) if (f->heap_cls[i] == cls && f->heap_fidx[i] == idx) return false;
    f->heap_cls = xgrow(f->heap_cls, sizeof(Type *) * (size_t)f->nheap, sizeof(Type *) * (size_t)(f->nheap + 1));
    f->heap_fidx = xgrow(f->heap_fidx, sizeof(int) * (size_t)f->nheap, sizeof(int) * (size_t)(f->nheap + 1));
    f->heap_cls[f->nheap] = cls;
    f->heap_fidx[f->nheap++] = idx;
    return true;
}

static void eff_note(Func *f, int bit, Loc loc, const char *what) {
    if (f->effects & bit) return;
    // the description kept is of a change to a global or an object if there is one, else of the first effect
    if (!f->effects || (bit != EFF_IO && !(f->effects & (EFF_GLOBAL | EFF_HEAP)))) { f->eff_loc = loc; f->eff_what = what; }
    f->effects |= bit;
}

static const char *intr_io(int op) {
    switch (op) {
    case I_PRINT: case I_WRITE: case I_EPRINT: return "prints";
    case I_READ_LINE: case I_READ_ALL: return "reads input";
    case I_EXIT: return "ends the program";
    case I_WRITE_FILE: case I_APPEND_FILE: case I_REMOVE_FILE: return "changes a file";
    case I_READ_FILE: case I_LIST_DIR: case I_FILE_EXISTS: case I_ENV: case I_ARGS: return NULL;       // only looks
    case I_FD_OPEN: case I_FD_READ: case I_FD_WRITE: case I_FD_WRITE_TEXT: case I_FD_SEEK: case I_FD_TELL:
    case I_FD_SYNC: case I_FD_CLOSE: case I_OS_ERROR: return "uses a file";
    case I_MAKE_DIR: return "changes a file";
    case I_PROC_RUN: case I_PROC_START: case I_PROC_WAIT: return "runs a program";
    case I_SLEEP: return "waits";
    case I_RANDOM: case I_SEED: return "uses random numbers";
    case I_CLOCK: case I_NOW: return "reads the clock";
    case I_FOREIGN: return "calls foreign code";
    case I_PY_IMPORT: case I_PY_GETATTR: case I_PY_SETATTR: case I_PY_CALL: case I_PY_GETITEM: case I_PY_SETITEM:
    case I_PY_BINOP: case I_PY_CMP: case I_PY_LEN: case I_PY_ITER: case I_PY_NEXT: case I_PY_ATTEMPT: return "runs Python code";
    case I_PAR_FOR: case I_PAR_RUN: return NULL;
    case I_SPAWN: return "starts a thread";
    case I_TASK_JOIN: return "waits for a task";
    case I_CHAN_SEND: return "sends on a channel";
    case I_CHAN_RECEIVE: case I_CHAN_TRY: return "takes a value from a channel";
    case I_CHAN_CLOSE: return "closes a channel";
    default: return NULL;
    }
}

// What only the first thread may do, noted once for each function: the first such place in its body.
static void bar_note(int kind, CVar *v, Loc loc) {
    extern Func *init_func;
    if (cur->own_thread_bar || cur == init_func) return;
    cur->own_thread_bar = kind == 2 ? "runs Python code" : xfmt("uses `%s`", v->name);
    cur->own_thread_var = v;
    cur->own_thread_loc = loc;
}

static Type *unsendable_part(Type *t);

// Changing this place: does it change a global, or an object that others may hold?
static void eff_write(CExpr *p) {
    CExpr *top = p;
    for (;;) {
        switch (p->kind) {
        case CE_VAR:
            if (p->var->is_global) eff_note(cur, EFF_GLOBAL, top->loc, xfmt("changes the global variable `%s`", p->var->name));
            return;
        case CE_FIELD:
            if (p->a->type->kind == TY_CLASS) {
                // a constructor filling in the object it is building changes nothing anyone else can see,
                // unless it lets the object out before it is finished
                bool building = cur->is_ctor && !cur->this_escapes && p->a->kind == CE_VAR && p->a->var == cur->this_var;
                if (!building) {
                    heap_add(cur, p->a->type, p->index);
                    TypeInfo *ti = type_info(p->a->type);
                    eff_note(cur, EFF_HEAP, top->loc, xfmt("changes the field `%s` of a `%s`, which other code may share", ti->fields[p->index].name, type_str(p->a->type)));
                }
                return;
            }
            p = p->a;
            break;
        case CE_INDEX: case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET: case CE_ENUM_GET:
            p = p->a;
            break;
        default:
            return;
        }
    }
}

static bool intr_writes(int op) {
    switch (op) {
    case I_LIST_PUSH: case I_LIST_POP: case I_LIST_INSERT: case I_LIST_REMOVE_AT: case I_LIST_CLEAR: case I_LIST_EXTEND:
    case I_MAP_SET: case I_MAP_REMOVE: case I_MAP_CLEAR: case I_SET_ADD:
        return true;
    default:
        return false;
    }
}

static bool call_writes_arg(CExpr *e, int i) {
    if (e->refs && e->refs[i]) return true;
    if (i == 0 && (e->kind == CE_CALL || e->kind == CE_CALL_VIRT) && e->fn && e->fn->is_method && !e->fn->is_ctor &&
        e->fn->owner && e->fn->owner->kind == TY_STRUCT && e->fn->mutates_this) return true;
    return false;
}

// `<`, `<=`, `>` and `>=` on lists and tuples that hold values of a type that lists `Ordered`
// run the `less` method of that type: calls that the core form does not show as calls. (On
// two such values themselves the comparison is written as the call it is.) A `less` may
// change nothing, but it is a call into its class all the same.
static void cmp_collect(Type *t, FuncVec *out) {
    switch (t->kind) {
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) cmp_collect(t->args[i], out);
        break;
    case TY_LIST:
        cmp_collect(t->elem, out);
        break;
    case TY_STRUCT: case TY_CLASS: case TY_ENUM: {
        Func *f = type_provides(t, BI_ORDERED) ? bi_func(t, BI_ORDERED, false) : NULL;
        if (f) vec_push(*out, f);
        break;
    }
    default: break;
    }
}
void cmp_calls(CExpr *e, FuncVec *out) {
    out->len = 0;
    if (!e || e->kind != CE_CMP || e->op == OP_EQ || e->op == OP_NE || !e->a || !e->a->type) return;
    cmp_collect(e->a->type, out);
    if (e->fn) {
        for (int i = 0; i < out->len; i++) if (out->data[i] == e->fn) return;
        vec_push(*out, e->fn);
    }
}
static FuncVec cmp_fns;

// Printing a value, or turning it into text, runs the `to_text` of each type inside it that
// lists `Printable`, and the run-time library may order values by their `less`: calls that the
// core form does not show. They change nothing (check_builtin_methods), so the effects need not
// follow them, but a spawned call must not reach a global that can change through them. Noted
// only in a program that spawns.
extern bool program_uses_spawn;
static VEC(Edge) hidden_edges;
static VEC(Type *) hidden_visiting;
static void hidden_calls(Type *t, Loc loc) {
    if (!t) return;
    switch (t->kind) {
    case TY_LIST: case TY_ARRAY: case TY_SET: case TY_OPT: hidden_calls(t->elem, loc); return;
    case TY_MAP: hidden_calls(t->elem, loc); hidden_calls(t->val, loc); return;
    case TY_TUPLE: for (int i = 0; i < t->nargs; i++) hidden_calls(t->args[i], loc); return;
    case TY_STRUCT: case TY_CLASS: case TY_ENUM: {
        for (int i = 0; i < hidden_visiting.len; i++) if (hidden_visiting.data[i] == t) return;
        vec_push(hidden_visiting, t);
        for (int bi = 0; bi < BI_COUNT; bi++) {
            if (bi != BI_ORDERED && bi != BI_PRINTABLE) continue;
            Func *f = type_provides(t, bi) ? bi_func(t, bi, false) : NULL;
            if (f && f != cur) { Edge ed = { cur, f, 0, NULL, NULL, loc }; vec_push(hidden_edges, ed); }
        }
        if (t->kind != TY_CLASS) {
            TypeInfo *ti = type_info(t);
            for (int i = 0; i < ti->nfields; i++) hidden_calls(ti->fields[i].type, loc);
            for (int i = 0; i < ti->ncases; i++)
                for (int k = 0; k < ti->cases[i].nfields; k++) hidden_calls(ti->cases[i].fields[k].type, loc);
        }
        hidden_visiting.len--;
        return;
    }
    default: return;
    }
}

static void eff_stmts(CStmt **ss, int n);
static void eff_expr(CExpr *e) {
    if (!e) return;
    switch (e->kind) {
    case CE_INTR:
        if (intr_writes(e->op) && e->nargs) eff_write(e->args[0]);
        if (e->op == I_STREAM_NEXT && !(e->args[0]->kind == CE_VAR && e->args[0]->var->fresh_stream)) {
            eff_note(cur, EFF_HEAP, e->loc, "takes a value from a `seq` that other code may share");
            cur->heap_any = true;
        }
        if (intr_io(e->op)) eff_note(cur, EFF_IO, e->loc, intr_io(e->op));
        if (e->op >= I_PY_IMPORT && e->op <= I_PY_ATTEMPT) bar_note(2, NULL, e->loc);
        if (e->op == I_CHAN_NEW) type_sendable(e->type->elem, e->loc, "a `Channel` cannot carry");
        if (program_uses_spawn) for (int i = 0; i < e->nargs; i++) hidden_calls(e->args[i]->type, e->loc);
        break;
    case CE_STRBUILD:
        if (program_uses_spawn) for (int i = 0; i < e->nargs; i++) hidden_calls(e->args[i]->type, e->loc);
        break;
    case CE_VAR:
        // a global that can change belongs to the first thread; so does one that holds an object
        if (e->var->is_global && (!e->var->is_fixed || unsendable_part(e->var->type))) bar_note(1, e->var, e->loc);
        break;
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_IFACE: case CE_CALL_CLOSURE: {
        for (int i = 0; i < e->nargs; i++) if (call_writes_arg(e, i)) eff_write(e->args[i]);
        Edge ed = { cur, e->fn, 0, NULL, NULL, e->loc };
        if (e->kind == CE_CALL_VIRT) ed.kind = 1;
        if (e->kind == CE_CALL_IFACE) {
            ed.kind = 2;
            ed.to = NULL;
            ed.name = type_info(e->type2)->methods[e->index].name;
        }
        if (e->kind == CE_CALL_CLOSURE) { ed.kind = 3; ed.to = NULL; ed.ftype = e->a->type; }
        vec_push(edges, ed);
        break;
    }
    case CE_CLOSURE:
        if (!e->fn->is_task) e->fn->address_taken = true;
        else { Edge ed = { cur, e->fn, 0, NULL, NULL, e->loc }; vec_push(edges, ed); }      // a task started here runs here
        break;
    case CE_CMP:
        cmp_calls(e, &cmp_fns);
        for (int i = 0; i < cmp_fns.len; i++) { Edge ed = { cur, cmp_fns.data[i], 0, NULL, NULL, e->loc }; vec_push(edges, ed); }
        break;
    case CE_FUNCREF:
        e->fn->address_taken = true;
        break;
    case CE_BLOCK:
        eff_stmts(e->stmts, e->nstmts);
        break;
    default:
        break;
    }
    eff_expr(e->a);
    eff_expr(e->b);
    if (e->kind != CE_INDEX) eff_expr(e->c);
    for (int i = 0; i < e->nargs; i++) eff_expr(e->args[i]);
}

static void eff_stmts(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_ASSIGN) eff_write(s->target);
        eff_expr(s->e);
        eff_expr(s->target);
        eff_expr(s->msg);
        eff_stmts(s->body, s->nbody);
        eff_stmts(s->els, s->nels);
        eff_stmts(s->step, s->nstep);
    }
}

static bool overrides(Func *g, Func *base) {
    for (Func *o = g; o; o = o->overridden) if (o == base) return true;
    return false;
}

static bool eff_flow(Func *from, Func *to, Loc loc) {
    if (to == from) return false;
    // the fields it changes, which the prover keeps apart (see prove.c)
    bool more = to->heap_any && !from->heap_any;
    from->heap_any |= to->heap_any;
    for (int i = 0; i < to->nheap; i++) more |= heap_add(from, to->heap_cls[i], to->heap_fidx[i]);
    int add = to->effects & ~from->effects;
    if (!add) return more;
    if (!from->effects) {
        from->eff_loc = loc;
        const char *nm = to->is_task ? "a parallel task" : to->is_lambda && !to->decl ? "a lambda" : xfmt("`%s`", to->name);
        from->eff_what = strncmp(to->eff_what, "calls ", 6) == 0 ? xfmt("calls %s, which %s", nm, to->eff_what)
                                                                  : xfmt("calls %s, which %s", nm, to->eff_what);
    }
    from->effects |= add;
    return true;
}

static void compute_effects(void) {
    extern Func *init_func;
    for (int i = 0; i <= all_funcs.len; i++) {
        Func *f = i < all_funcs.len ? all_funcs.data[i] : init_func;
        if (!f || f->state != 2) continue;
        cur = f;
        eff_stmts(f->body, f->nbody);
    }
    for (bool changed = true; changed; ) {
        changed = false;
        for (int i = 0; i < edges.len; i++) {
            Edge *e = &edges.data[i];
            if (e->kind == 0) { changed |= eff_flow(e->from, e->to, e->loc); continue; }
            for (int k = 0; k < all_funcs.len; k++) {
                Func *g = all_funcs.data[k];
                if (g->state != 2 || !g->effects) continue;
                bool hit = e->kind == 1 ? overrides(g, e->to)
                         : e->kind == 2 ? (g->is_method && g->decl && g->decl->name == e->name)
                         : (g->address_taken && g->ftype == e->ftype);
                if (hit) changed |= eff_flow(e->from, g, e->loc);
            }
        }
    }
}

// ---------------------------------------------------------------- how tasks use outer variables

typedef struct {
    CVar *outer, *inner;
    int task;
    int kind;                    // 0 read, 1 write, 2 length
    CExpr *steps[24]; int nsteps;   // from the variable outward
    int nstatic;                 // leading field / tuple steps: fixed parts of the variable
    CVar *own;                   // the index right after them is this pass's own: this variable ...
    CExpr *width;                // ... times this width, or NULL for the variable alone
    Loc loc;
} Access;
static VEC(Access) accs;
static Region *reg;
static int cur_task;

static bool is_dvar(CVar *v) {
    for (int i = 0; i < reg->ndvars; i++) if (reg->dvars[i] == v) return true;
    return false;
}

static bool core_same(CExpr *a, CExpr *b) {
    if (!a || !b) return a == b;
    if (a->kind != b->kind) return false;
    switch (a->kind) {
    case CE_INT: return a->ival == b->ival;
    case CE_VAR: return a->var == b->var;
    case CE_BINOP: return a->op == b->op && core_same(a->a, b->a) && core_same(a->b, b->b);
    default: return false;
    }
}

// Is `e` the same in every pass and free of effects? Only then can it be the width of a stripe.
static bool is_invariant(CExpr *e) {
    switch (e->kind) {
    case CE_INT: return true;
    case CE_VAR: {
        CVar *v = e->var;
        if (v->is_global) return v->is_fixed;       // a fixed global never changes
        Func *t = reg->tasks[cur_task];
        for (int i = 0; i < t->ncaptures; i++) if (t->captures[i] == v) return true;     // checked again once writes are known
        return false;
    }
    case CE_BINOP: return (e->op == OP_ADD || e->op == OP_SUB || e->op == OP_MUL) && is_invariant(e->a) && is_invariant(e->b);
    default: return false;
    }
}

static bool mul_of_dvar(CExpr *m, CVar **d, CExpr **w) {
    if (m->kind != CE_BINOP || m->op != OP_MUL) return false;
    if (m->a->kind == CE_VAR && is_dvar(m->a->var) && is_invariant(m->b)) { *d = m->a->var; *w = m->b; return true; }
    if (m->b->kind == CE_VAR && is_dvar(m->b->var) && is_invariant(m->a)) { *d = m->b->var; *w = m->a; return true; }
    return false;
}

static void own_index(CExpr *ix, Access *a) {
    if (ix->index2) return;                       // counted from the end
    CExpr *b = ix->b;
    if (b->kind == CE_VAR && is_dvar(b->var)) { a->own = b->var; return; }
    if (b->kind == CE_BINOP && b->op == OP_ADD) {
        if (mul_of_dvar(b->a, &a->own, &a->width)) return;
        if (mul_of_dvar(b->b, &a->own, &a->width)) return;
    }
}

static bool is_static_step(CExpr *s) {
    return (s->kind == CE_FIELD && s->a->type->kind != TY_CLASS) || s->kind == CE_TUPLE_GET || s->kind == CE_OPT_GET || s->kind == CE_ENUM_GET;
}

static void an_stmts(CStmt **ss, int n);
static void an_expr(CExpr *e);

static void an_path(CExpr *p, int kind) {
    CExpr *chain[24];
    int n = 0;
    CExpr *q = p;
    while (n < 24 && (q->kind == CE_FIELD || q->kind == CE_TUPLE_GET || q->kind == CE_INDEX || q->kind == CE_OPT_GET ||
                      q->kind == CE_MAP_GET || q->kind == CE_ENUM_GET)) {
        chain[n++] = q;
        q = q->a;
    }
    for (int i = 0; i < n; i++) if (chain[i]->kind == CE_INDEX || chain[i]->kind == CE_MAP_GET) an_expr(chain[i]->b);
    if (q->kind != CE_VAR) { an_expr(q); return; }
    Func *t = reg->tasks[cur_task];
    CExpr *clo = reg->closures[cur_task];
    int ci = -1;
    for (int i = 0; i < t->ncaptures; i++) if (t->captures[i] == q->var && q->var->is_ref) ci = i;
    if (ci < 0 || clo->args[ci]->kind != CE_VAR) return;
    Access a = {0};
    a.inner = q->var;
    a.outer = clo->args[ci]->var;
    a.task = cur_task;
    a.kind = kind;
    a.loc = p->loc;
    for (int i = n - 1; i >= 0; i--) {
        CExpr *s = chain[i];
        if (s->kind == CE_FIELD && s->a->type->kind == TY_CLASS) { a.kind = 0; break; }     // from here on it is another object
        a.steps[a.nsteps++] = s;
    }
    while (a.nstatic < a.nsteps && is_static_step(a.steps[a.nstatic])) a.nstatic++;
    if (reg->is_loop && a.nstatic < a.nsteps && a.steps[a.nstatic]->kind == CE_INDEX &&
        (a.steps[a.nstatic]->a->type->kind == TY_LIST || a.steps[a.nstatic]->a->type->kind == TY_ARRAY))
        own_index(a.steps[a.nstatic], &a);
    if (a.kind == 1) a.inner->par_written = true;
    vec_push(accs, a);
}

static bool is_path_kind(CExpr *e) {
    return e->kind == CE_VAR || e->kind == CE_FIELD || e->kind == CE_TUPLE_GET || e->kind == CE_INDEX || e->kind == CE_OPT_GET ||
           e->kind == CE_MAP_GET || e->kind == CE_ENUM_GET;
}

static void an_expr(CExpr *e) {
    if (!e) return;
    if (is_path_kind(e)) { an_path(e, 0); return; }
    switch (e->kind) {
    case CE_INTR:
        for (int i = 0; i < e->nargs; i++) {
            if (i == 0 && intr_writes(e->op)) an_path(e->args[0], 1);
            else if (i == 0 && e->op == I_LEN && is_path_kind(e->args[0])) an_path(e->args[0], 2);
            else an_expr(e->args[i]);
        }
        return;
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_IFACE: case CE_CALL_CLOSURE:
        an_expr(e->a);
        for (int i = 0; i < e->nargs; i++) {
            if (call_writes_arg(e, i) && is_path_kind(e->args[i])) an_path(e->args[i], 1);
            else an_expr(e->args[i]);
        }
        return;
    case CE_CLOSURE:
        for (int i = 0; i < e->nargs; i++) {
            // a task started inside this one: what it changes, this one changes
            if (e->refs && e->refs[i] && e->args[i]->kind == CE_VAR) an_path(e->args[i], e->fn->captures[i]->par_written ? 1 : 0);
            else an_expr(e->args[i]);
        }
        return;
    case CE_BLOCK:
        an_stmts(e->stmts, e->nstmts);
        an_expr(e->a);
        return;
    default:
        an_expr(e->a);
        an_expr(e->b);
        an_expr(e->c);
        for (int i = 0; i < e->nargs; i++) an_expr(e->args[i]);
        return;
    }
}

static void an_stmts(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_ASSIGN) {
            if (is_path_kind(s->target)) an_path(s->target, 1); else an_expr(s->target);
        }
        an_expr(s->e);
        an_expr(s->msg);
        an_stmts(s->body, s->nbody);
        an_stmts(s->els, s->nels);
        an_stmts(s->step, s->nstep);
    }
}

// Two uses that go into different fields of the variable cannot meet.
static bool diverge(Access *a, Access *b) {
    int n = a->nstatic < b->nstatic ? a->nstatic : b->nstatic;
    for (int i = 0; i < n; i++) {
        CExpr *x = a->steps[i], *y = b->steps[i];
        if (x->kind != y->kind) return false;
        if ((x->kind == CE_FIELD || x->kind == CE_TUPLE_GET || x->kind == CE_ENUM_GET) && x->index != y->index) return true;
    }
    return false;
}

static bool same_own(Access *a, Access *b) {
    return a->own && a->own == b->own && a->nstatic == b->nstatic && core_same(a->width, b->width);
}

static bool written_in_region(CVar *inner) { return inner->par_written; }

static bool width_ok(CExpr *w) {
    if (!w) return true;
    switch (w->kind) {
    case CE_INT: return true;
    case CE_VAR: return !(w->var->is_ref && written_in_region(w->var));
    case CE_BINOP: return width_ok(w->a) && width_ok(w->b);
    default: return false;
    }
}

static CExpr *outer_place(Access *a, CExpr *root) {
    CExpr *p = ce_copy(root);
    for (int i = 0; i < a->nstatic; i++) {
        CExpr *s = ce_copy(a->steps[i]);
        s->a = p;
        p = s;
    }
    return p;
}

static void analyze_region(Region *r) {
    reg = r;
    accs.len = 0;
    for (int k = 0; k < r->ntasks; k++) {
        cur_task = k;
        an_stmts(r->tasks[k]->body, r->tasks[k]->nbody);
    }
    int nerr = error_count;
    if (r->is_loop) {
        for (int i = 0; i < accs.len; i++) {
            Access *w = &accs.data[i];
            if (w->kind != 1) continue;
            if (!w->own || !width_ok(w->width)) {
                if (w->nsteps == 0)
                {
                    error_at(w->loc, "every pass of this parallel loop would change `%s`\nnote: the passes run at the same time, so they cannot share a variable that changes\nhelp: give each pass its own variable inside the loop, or combine results with `reduce (%s: ...)`", w->outer->name, w->outer->name);
                    note_at(w->outer->loc, "`%s` is declared outside the loop, here", w->outer->name);
                }
                else if (w->nstatic < w->nsteps && w->steps[w->nstatic]->kind == CE_MAP_GET)
                    error_at(w->loc, "two passes of this parallel loop could change the map `%s` at the same time\nhelp: build a list by position instead, or keep the map in a `Mutex`", w->outer->name);
                else
                    error_at(w->loc, "two passes of this parallel loop could change the same part of `%s`\nnote: a pass may change only the element at its own position, as in `%s[i]` with `for i, x in ...`", w->outer->name, w->outer->name);
                return;
            }
        }
        for (int i = 0; i < accs.len; i++) {
            Access *w = &accs.data[i];
            if (w->kind != 1) continue;
            for (int k = 0; k < accs.len; k++) {
                Access *a = &accs.data[k];
                if (a->outer != w->outer || diverge(a, w)) continue;
                if (a->kind == 2 && a->nsteps == a->nstatic && a->nsteps <= w->nstatic) continue;     // the length does not change
                if (same_own(a, w)) continue;
                if (a->kind == 1)
                    error_at(a->loc, "two passes of this parallel loop could change the same part of `%s`\nnote: it is reached here by a different index than in the other place", a->outer->name);
                else
                    error_at(a->loc, "this uses `%s` while other passes of the parallel loop are changing it\nnote: a pass may only use the element at its own position", a->outer->name);
                note_at(w->loc, "`%s` is changed here", a->outer->name);
                return;
            }
        }
    } else {
        for (int i = 0; i < accs.len; i++) {
            Access *w = &accs.data[i];
            if (w->kind != 1) continue;
            for (int k = 0; k < accs.len; k++) {
                Access *a = &accs.data[k];
                if (a->outer != w->outer || a->task == w->task || diverge(a, w)) continue;
                if (a->kind == 1 && k < i) continue;      // reported from the other side
                error_at(a->loc, "`%s` is changed by one statement of this `parallel` block and %s by another\nnote: the statements run at the same time, so they must use different variables",
                         a->outer->name, a->kind == 1 ? "changed" : "used");
                note_at(w->loc, "`%s` is changed here", a->outer->name);
                return;
            }
        }
    }
    if (error_count != nerr || !r->is_loop) return;
    // the lists whose elements the passes change get private storage before the passes start,
    // and the passes then change them in place without asking whether they are shared
    VEC(Access *) done = {0};
    for (int i = 0; i < accs.len; i++) {
        Access *a = &accs.data[i];
        if (!a->own) continue;
        bool written = false;
        for (int k = 0; k < accs.len; k++) if (accs.data[k].kind == 1 && accs.data[k].outer == a->outer && same_own(a, &accs.data[k])) written = true;
        if (!written) continue;
        CExpr *ix = a->steps[a->nstatic];
        if (a->width) { ix->par_check = true; ix->c = a->width; ix->var = a->own; }
        if (a->kind != 1) continue;
        ix->no_cow = true;
        if (ix->a->type->kind == TY_ARRAY) continue;      // an array's storage is never shared
        bool seen = false;
        for (int k = 0; k < done.len; k++)
            if (done.data[k]->outer == a->outer && done.data[k]->nstatic == a->nstatic && !diverge(done.data[k], a)) seen = true;
        if (seen) continue;
        vec_push(done, a);
        CExpr *clo = r->closures[a->task];
        CExpr *root = NULL;
        for (int k = 0; k < clo->nargs; k++) if (clo->fn->captures[k] == a->inner) root = clo->args[k];
        if (!root) continue;
        CStmt *u = cs_expr(ce_intr(I_LIST_UNIQUE, t_void, r->loc, 1, outer_place(a, root)));
        CStmt **nb = xalloc(sizeof(CStmt *) * (size_t)(r->prep->nbody + 1));
        memcpy(nb, r->prep->body, sizeof(CStmt *) * (size_t)r->prep->nbody);
        nb[r->prep->nbody++] = u;
        r->prep->body = nb;
    }
}

bool effects_known;

// ---------------------------------------------------------------- contracts change nothing

// The prover drops a contract's test when it can prove the condition. That is only right
// if working the condition out has no effect of its own, so a contract may not change a
// variable or an object, print, or call anything that does.
typedef struct { CExpr *c; const char *what; } Cond;
static VEC(Cond) conds;
static VarVec cond_locals;
static const char *cond_kind;
static bool cond_bad;

void note_contract_cond(CExpr *c, const char *what) {
    Cond k = { c, what };
    vec_push(conds, k);
}

static void cond_fail(Loc loc, const char *why) {
    if (cond_bad) return;
    cond_bad = true;
    if (strncmp(cond_kind, "type ", 5) == 0)
        error_at(loc, "the condition of a type must not change anything, but this %s\nnote: the compiler leaves out the test of a condition it can prove, so working it out must have no effect", why);
    else error_at(loc, "a contract must not change anything, but this %s\nnote: the compiler leaves a proved `%s` out of the program, so its condition must have no effect", why, cond_kind);
}

static void cond_locals_in(CStmt **ss, int n);
static void cond_locals_expr(CExpr *e) {
    if (!e) return;
    if (e->kind == CE_BLOCK) cond_locals_in(e->stmts, e->nstmts);
    if (e->kind == CE_BLOCK && e->index == PAT_BIND)     // the names `x is P` gives belong to the test
        for (int i = 0; i < e->nstmts; i++)
            if (e->stmts[i]->kind == CS_ASSIGN && e->stmts[i]->target->kind == CE_VAR) vec_push(cond_locals, e->stmts[i]->target->var);
    cond_locals_expr(e->a);
    cond_locals_expr(e->b);
    for (int i = 0; i < e->nargs; i++) cond_locals_expr(e->args[i]);
}
static void cond_locals_in(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_LET) vec_push(cond_locals, s->var);
        cond_locals_expr(s->e);
        cond_locals_in(s->body, s->nbody);
        cond_locals_in(s->els, s->nels);
        cond_locals_in(s->step, s->nstep);
    }
}

// A place that the condition made for itself may be changed; anything else may not.
static bool cond_own_place(CExpr *p) {
    for (;;) {
        switch (p->kind) {
        case CE_VAR:
            for (int i = 0; i < cond_locals.len; i++) if (cond_locals.data[i] == p->var) return true;
            return false;
        case CE_FIELD:
            if (p->a->type->kind == TY_CLASS) return false;
            p = p->a;
            break;
        case CE_INDEX: case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET:
            p = p->a;
            break;
        default:
            return true;        // a temporary value
        }
    }
}

static void cond_stmts(CStmt **ss, int n);
static void cond_expr(CExpr *e) {
    if (!e || cond_bad) return;
    switch (e->kind) {
    case CE_INTR:
        if (intr_writes(e->op) && e->nargs && !cond_own_place(e->args[0])) cond_fail(e->loc, "changes a list, map or set");
        if (intr_io(e->op)) cond_fail(e->loc, intr_io(e->op));
        if (e->op == I_STREAM_NEXT && !(e->args[0]->kind == CE_VAR && e->args[0]->var->fresh_stream)) cond_fail(e->loc, "takes a value from a `seq`");
        break;
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_IFACE: case CE_CALL_CLOSURE: {
        for (int i = 0; i < e->nargs; i++)
            if (call_writes_arg(e, i) && !cond_own_place(e->args[i])) cond_fail(e->loc, "calls a function that changes what it is given");
        int eff = 0;
        const char *what = NULL;
        Func *who = NULL;
        for (int k = 0; k < all_funcs.len; k++) {
            Func *g = all_funcs.data[k];
            if (g->state != 2 || !g->effects) continue;
            bool hit = e->kind == CE_CALL ? g == e->fn
                     : e->kind == CE_CALL_VIRT ? overrides(g, e->fn)
                     : e->kind == CE_CALL_IFACE ? (g->is_method && g->decl && g->decl->name == type_info(e->type2)->methods[e->index].name)
                     : (g->address_taken && g->ftype == e->a->type);
            if (hit && !eff) { eff = g->effects; what = g->eff_what; who = g; }
        }
        if (eff) cond_fail(e->loc, xfmt("calls %s, which %s", who->is_lambda ? "a function value" : xfmt("`%s`", who->name), what));
        break;
    }
    case CE_CMP:
        cmp_calls(e, &cmp_fns);
        for (int i = 0; i < cmp_fns.len && !cond_bad; i++) {
            Func *g = cmp_fns.data[i];
            if (g->state == 2 && g->effects) cond_fail(e->loc, xfmt("calls `%s`, which %s", g->name, g->eff_what));
        }
        break;
    case CE_BLOCK:
        cond_stmts(e->stmts, e->nstmts);
        break;
    default:
        break;
    }
    cond_expr(e->a);
    cond_expr(e->b);
    if (e->kind != CE_INDEX) cond_expr(e->c);
    if (!(e->kind == CE_BLOCK && e->index)) for (int i = 0; i < e->nargs; i++) cond_expr(e->args[i]);
}
static void cond_stmts(CStmt **ss, int n) {
    for (int i = 0; i < n && !cond_bad; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_ASSIGN && !cond_own_place(s->target)) cond_fail(s->loc, "assigns to a variable");
        cond_expr(s->e);
        cond_expr(s->target);
        cond_stmts(s->body, s->nbody);
        cond_stmts(s->els, s->nels);
        cond_stmts(s->step, s->nstep);
    }
}

// What working an expression out may change, as EFF_* bits. The prover asks this before
// it reads a condition a second time or leaves a proved test out of the program.
static int fx_bits;
static void fx_stmts(CStmt **ss, int n);
static void fx_expr(CExpr *e) {
    if (!e) return;
    switch (e->kind) {
    case CE_INTR:
        if (intr_writes(e->op) && e->nargs && !cond_own_place(e->args[0])) fx_bits |= EFF_LOCAL | EFF_HEAP;
        if (intr_io(e->op)) fx_bits |= EFF_IO;
        if (e->op == I_STREAM_NEXT && !(e->args[0]->kind == CE_VAR && e->args[0]->var->fresh_stream)) fx_bits |= EFF_HEAP;
        break;
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_IFACE: case CE_CALL_CLOSURE:
        for (int i = 0; i < e->nargs; i++)
            if (call_writes_arg(e, i) && !cond_own_place(e->args[i])) fx_bits |= EFF_LOCAL | EFF_HEAP;
        for (int k = 0; k < all_funcs.len; k++) {
            Func *g = all_funcs.data[k];
            if (g->state != 2 || !g->effects) continue;
            bool hit = e->kind == CE_CALL ? g == e->fn
                     : e->kind == CE_CALL_VIRT ? overrides(g, e->fn)
                     : e->kind == CE_CALL_IFACE ? (g->is_method && g->decl && g->decl->name == type_info(e->type2)->methods[e->index].name)
                     : (g->address_taken && g->ftype == e->a->type);
            if (hit) fx_bits |= g->effects;
        }
        break;
    case CE_CLOSURE:
        for (int i = 0; i < e->nargs; i++) if (e->refs && e->refs[i]) fx_bits |= EFF_LOCAL;
        if (e->fn->is_task) fx_bits |= e->fn->effects;
        break;
    case CE_CMP:
        cmp_calls(e, &cmp_fns);
        for (int i = 0; i < cmp_fns.len; i++) if (cmp_fns.data[i]->state == 2) fx_bits |= cmp_fns.data[i]->effects;
        break;
    case CE_BLOCK:
        fx_stmts(e->stmts, e->nstmts);
        break;
    default:
        break;
    }
    fx_expr(e->a);
    fx_expr(e->b);
    if (e->kind != CE_INDEX) fx_expr(e->c);
    if (!(e->kind == CE_BLOCK && e->index)) for (int i = 0; i < e->nargs; i++) fx_expr(e->args[i]);
}
static void fx_stmts(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_ASSIGN && !cond_own_place(s->target)) fx_bits |= EFF_LOCAL | EFF_HEAP;
        if (s->kind == CS_YIELD) fx_bits |= EFF_HEAP;
        fx_expr(s->e);
        fx_expr(s->target);
        fx_expr(s->msg);
        fx_stmts(s->body, s->nbody);
        fx_stmts(s->els, s->nels);
        fx_stmts(s->step, s->nstep);
    }
}
int expr_effects(CExpr *e) {
    static struct { CExpr *e; int bits; } memo[64];
    if (!e) return 0;
    unsigned slot = (unsigned)(((uintptr_t)e >> 4) & 63);
    if (memo[slot].e == e) return memo[slot].bits;
    cond_locals.len = 0;
    cond_locals_expr(e);
    fx_bits = 0;
    fx_expr(e);
    memo[slot].e = e;
    memo[slot].bits = fx_bits;
    return fx_bits;
}

// `t = t + p1 + ... + pn` on text, also written `t += p`: the code generators add the pieces
// to t's own storage when nothing else uses it (cs_str_append), so that building a text piece
// by piece does not copy it each time. They work the pieces out first and read t last, which
// is only the same thing if no piece can change t: a piece may not change a variable of this
// function, and unless t is a plain local variable, which no call can reach, it may not change
// a global or an object either. Gives the pieces in `parts` and how many there are; 0 when the
// statement is not of this form, has more than `max` pieces, or must be done the plain way.
static bool same_quiet_place(CExpr *a, CExpr *b) {
    if (a->kind != b->kind) return false;
    if (a->kind == CE_VAR) return a->var == b->var;
    return a->kind == CE_FIELD && a->index == b->index && same_quiet_place(a->a, b->a);
}
int str_append_parts(CStmt *s, CExpr **parts, int max) {
    if (!effects_known || s->kind != CS_ASSIGN || s->target->type != t_string || !s->e) return 0;
    int n = 0;
    CExpr *e = s->e;
    for (; e->kind == CE_INTR && e->op == I_STR_CONCAT && e->nargs == 2; e = e->args[0]) n++;
    if (n == 0 || n > max || e->type != t_string) return 0;
    if (!(s->compound ? e->place_read : same_quiet_place(e, s->target))) return 0;
    CVar *v = s->target->kind == CE_VAR ? s->target->var : NULL;
    bool plain = v && !v->is_ref && !v->is_global && v->fn && !v->fn->is_generator;
    e = s->e;
    for (int i = n - 1; i >= 0; i--, e = e->args[0]) {
        parts[i] = e->args[1];
        int fx = expr_effects(parts[i]);
        if (fx & EFF_LOCAL) return 0;
        if (!plain && (fx & (EFF_HEAP | EFF_GLOBAL))) return 0;
    }
    return n;
}

// A constructor of a class that is extended must not call the object's methods or hand
// the object on: the subclass's own fields have no values yet at that point, and a call
// could land in the subclass. Recorded while checking, settled when every class is known.
typedef struct { Type *cls; Loc loc; } ThisUse;
static VEC(ThisUse) this_uses;
void note_ctor_this_use(Type *cls, Loc loc) {
    ThisUse u = { cls, loc };
    vec_push(this_uses, u);
}
static void check_ctor_this_uses(void) {
    for (int i = 0; i < this_uses.len; i++) {
        TypeInfo *ti = type_info(this_uses.data[i].cls);
        if (ti->nsubclasses > 0)
            error_at(this_uses.data[i].loc, "the constructor of `%s` cannot call the object's methods or hand the object on here: `%s` is extended by `%s`, whose own fields have no values yet at this point",
                     type_str(this_uses.data[i].cls), type_str(this_uses.data[i].cls), type_str(ti->subclasses[0]));
    }
}

// `less` and `to_text` of a type that lists `Ordered` or `Printable` are also called from inside
// sorting, comparing and printing, which are in the middle of going through the values. So
// they may not change a global, an object or the value they are called on.
static void check_builtin_methods(void) {
    for (int i = 0; i < all_funcs.len; i++) {
        Func *f = all_funcs.data[i];
        if (f->state != 2 || !f->is_method || !f->decl || !f->owner) continue;
        int bi = strcmp(f->decl->name, "less") == 0 ? BI_ORDERED : strcmp(f->decl->name, "to_text") == 0 ? BI_PRINTABLE : -1;
        if (bi < 0 || !type_provides(f->owner, bi) || bi_func(f->owner, bi, false) != f) continue;
        const char *why = "\nnote: sorting, comparing and printing call it while they are going through the values";
        if (f->mutates_this)
            error_at(f->decl->loc, "`%s` of `%s`, which lists `%s`, must not change the value it is called on%s", f->decl->name, type_str(f->owner), bi_name(bi), why);
        else if (f->effects & (EFF_GLOBAL | EFF_HEAP))
            error_at(f->eff_loc, "`%s` of `%s`, which lists `%s`, must not change anything, but this %s%s", f->decl->name, type_str(f->owner), bi_name(bi), f->eff_what, why);
    }
}

static void check_contract_conditions(void) {
    for (int i = 0; i < conds.len; i++) {
        cond_locals.len = 0;
        cond_locals_expr(conds.data[i].c);
        cond_kind = conds.data[i].what;
        cond_bad = false;
        cond_expr(conds.data[i].c);
    }
}

// ---------------------------------------------------------------- spawn

bool program_uses_spawn;     // (declared above: hidden_calls)

// What may be given to another thread: values with no object in them. Numbers, text, lists,
// maps, sets, tuples, structs, enums and optionals of such values share their storage
// safely (the counts are atomic once a thread is spawned, and a change makes a copy first);
// a Mutex, an Atomic, a Channel and a Task are made to be shared. A class instance, a
// stream or a function value is changed in place by whoever holds it, so it stays with the
// thread that made it. This gives the part of `t` that cannot go, or NULL.
static VEC(Type *) send_visiting;
static Type *unsendable_part(Type *t) {
    if (!t) return NULL;
    switch (t->kind) {
    case TY_CLASS: case TY_INTERFACE: case TY_STREAM: case TY_FUNC: case TY_PY: case TY_FOREIGN: case TY_WEAK:
        return t;
    case TY_LIST: case TY_ARRAY: case TY_SET: case TY_OPT: case TY_MUTEX: case TY_TASK: case TY_CHANNEL:
        return unsendable_part(t->elem);
    case TY_MAP: {
        Type *p = unsendable_part(t->elem);
        return p ? p : unsendable_part(t->val);
    }
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) {
            Type *p = unsendable_part(t->args[i]);
            if (p) return p;
        }
        return NULL;
    case TY_STRUCT: case TY_ENUM: {
        for (int i = 0; i < send_visiting.len; i++) if (send_visiting.data[i] == t) return NULL;     // a type that holds itself
        vec_push(send_visiting, t);
        TypeInfo *ti = type_info(t);
        Type *p = NULL;
        for (int i = 0; i < ti->nfields && !p; i++) p = unsendable_part(ti->fields[i].type);
        for (int i = 0; i < ti->ncases && !p; i++)
            for (int k = 0; k < ti->cases[i].nfields && !p; k++) p = unsendable_part(ti->cases[i].fields[k].type);
        send_visiting.len--;
        return p;
    }
    default:
        return NULL;
    }
}

static const char *unsendable_why(Type *whole, Type *part) {
    const char *kind, *rule;
    switch (part->kind) {
    case TY_CLASS: kind = "a class"; rule = "an object stays with the thread that made it"; break;
    case TY_INTERFACE: kind = "an interface"; rule = "what it holds may be an object, and an object stays with the thread that made it"; break;
    case TY_STREAM: kind = "a generator's `seq`"; rule = "a generator runs in the thread that made it"; break;
    case TY_FUNC: kind = "a function value"; rule = "it may carry an object with it"; break;
    case TY_PY: kind = "a Python value"; rule = "Python values stay with the first thread"; break;
    default: kind = "a type from foreign code"; rule = "CSafe cannot tell what it shares"; break;
    }
    if (whole == part) return xfmt("`%s` is %s: %s", type_str(part), kind, rule);
    return xfmt("`%s` holds `%s`, %s: %s", type_str(whole), type_str(part), kind, rule);
}

bool type_sendable(Type *t, Loc loc, const char *what) {
    if (!t || t->kind == TY_ERROR) return true;
    Type *p = unsendable_part(t);
    if (!p) return true;
    error_at(loc, "%s `%s`\nnote: %s", what, type_str(t), unsendable_why(t, p));
    return false;
}

typedef struct {
    Func *clo;                  // the function made for the new thread: it makes the call and keeps the result
    CExpr *call;                // the call, inside it
    CExpr **vals;               // the arguments as they were written, evaluated by the thread that spawns
    CExpr *callee;              // a call of a function value: the value as it was written
    Loc loc;
} Spawn;
static VEC(Spawn) spawns;

// `spawn f(a, b)` becomes
//     ta = a; tb = b;                          (on this thread)
//     task = a new Task;
//     start a thread on  () => { put f(ta', tb') into task' }      (ta', tb', task': the thread's own copies)
//     task
CExpr *check_spawn(FnCtx *ctx, Expr *e) {
    Loc loc = e->loc;
    for (FnCtx *c = ctx; c; c = c->outer)
        if (c->in_global_init) { error_at(loc, "`spawn` cannot be used in the starting value of a global"); return ce_error(loc); }
    if (e->a->kind != E_CALL) {
        error_at(e->a->loc, "`spawn` is followed by a call, as in `spawn work(x)`");
        return ce_error(loc);
    }
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    CExpr *c = check_expr(ctx, e->a, NULL);
    if (c->type->kind == TY_ERROR) { ctx->out = save; return ce_error(loc); }
    if (c->kind == CE_BLOCK && c->index == DEC_WRAP) {
        // a function that spawns a call of itself: the `decreases` test is made here, before the thread starts
        for (int i = 0; i < c->nstmts; i++) emit(ctx, c->stmts[i]);
        c = c->a;
    }
    bool is_call = c->kind == CE_CALL || c->kind == CE_CALL_VIRT || c->kind == CE_CALL_IFACE || c->kind == CE_CALL_CLOSURE;
    if (!is_call || (c->kind == CE_CALL && c->fn && c->fn->is_ctor)) {
        error_at(e->a->loc, "`spawn` needs a call of a function, a method or a lambda\nhelp: put this in a function of its own, and spawn that");
        ctx->out = save;
        return ce_error(loc);
    }
    for (int i = 0; i < c->nargs; i++)
        if (c->refs && c->refs[i]) {
            error_at(c->args[i]->loc, "a `ref` argument cannot be given to `spawn`: the new thread would change the variable while this one goes on\nhelp: let the function give the new value back, and take it with `join()`");
            ctx->out = save;
            return ce_error(loc);
        }
    program_uses_threads = program_uses_spawn = true;
    Spawn sp = { NULL, c, xalloc(sizeof(CExpr *) * (size_t)(c->nargs + 1)), NULL, loc };
    CVar **tmps = xalloc(sizeof(CVar *) * (size_t)(c->nargs + 1));
    CVar *fv = NULL;
    if (c->kind == CE_CALL_CLOSURE) {
        sp.callee = c->a;
        fv = new_tmp(ctx, c->a->type);
        emit(ctx, cs_let(fv, c->a, c->a->loc));
    }
    for (int i = 0; i < c->nargs; i++) {
        sp.vals[i] = c->args[i];
        tmps[i] = new_tmp(ctx, c->args[i]->type);
        emit(ctx, cs_let(tmps[i], c->args[i], c->args[i]->loc));
    }
    Type *tt = type_task(c->full ? c->full : c->type);       // (a result of a type with a condition keeps it)
    CVar *task = new_tmp(ctx, tt);
    emit(ctx, cs_let(task, ce_intr(I_TASK_NEW, tt, loc, 0), loc));
    TaskB t;
    task_begin(ctx, &t);
    if (fv) c->a = read_var(&t.tc, fv, ctx, loc);
    for (int i = 0; i < c->nargs; i++) c->args[i] = read_var(&t.tc, tmps[i], ctx, c->args[i]->loc);
    CExpr *tk = read_var(&t.tc, task, ctx, loc);
    if (c->type == t_void) {
        emit(&t.tc, cs_expr(c));
        emit(&t.tc, cs_expr(ce_intr(I_TASK_PUT, t_void, loc, 1, tk)));
    } else {
        emit(&t.tc, cs_expr(ce_intr(I_TASK_PUT, t_void, loc, 2, tk, c)));
    }
    CExpr *clo = task_end(ctx, &t, loc);
    t.f->is_task = false;           // one thread runs it, and nothing out here is reached in place
    sp.clo = t.f;
    vec_push(spawns, sp);
    emit(ctx, cs_expr(ce_intr(I_SPAWN, t_void, c->loc, 1, clo)));
    ctx->out = save;
    return ce_block(sv, ce_var(task, loc), tt, loc);
}

// A function value takes the variables it captured with it. A lambda written right there is
// looked at itself; any other value may be any lambda of that type whose value is taken
// somewhere in the program. Gives a captured variable that cannot go, and the lambda it is in.
static VEC(Type *) fn_visiting;
static CVar *ftype_bad_capture(Type *ft, Func **lam);
static CVar *lambda_bad_capture(Func *f, Func **lam) {
    for (int i = 0; i < f->ncaptures; i++) {
        CVar *c = f->captures[i];
        if (c->type->kind == TY_FUNC) {
            CVar *in = ftype_bad_capture(c->type, lam);
            if (in) return in;
        } else if (unsendable_part(c->type)) {
            *lam = f;
            return c;
        }
    }
    return NULL;
}
static CVar *ftype_bad_capture(Type *ft, Func **lam) {
    for (int i = 0; i < fn_visiting.len; i++) if (fn_visiting.data[i] == ft) return NULL;
    vec_push(fn_visiting, ft);
    CVar *bad = NULL;
    for (int k = 0; k < all_funcs.len && !bad; k++) {
        Func *g = all_funcs.data[k];
        // (the functions made here for tasks are never the value of a variable)
        if (g->state == 2 && g->is_lambda && g->address_taken && g->ftype == ft && strcmp(g->name, "parallel task") != 0) bad = lambda_bad_capture(g, lam);
    }
    fn_visiting.len--;
    return bad;
}

static bool fn_value_ok(CExpr *v, const char *what) {
    Func *lam = NULL;
    // (the name of a function declared in a block holds that function and no other)
    Func *known = v->kind == CE_CLOSURE ? v->fn : v->kind == CE_VAR ? v->var->nested_fn : NULL;
    CVar *bad = v->kind == CE_FUNCREF ? NULL : known ? lambda_bad_capture(known, &lam) : ftype_bad_capture(v->type, &lam);
    if (!bad) return true;
    const char *why = unsendable_why(bad->type, unsendable_part(bad->type));
    const char *name = bad->is_this ? "this" : bad->name;
    if (v->kind == CE_CLOSURE && lam == v->fn) {
        error_at(v->loc, "this lambda cannot be given to the new thread: it uses `%s` from the code around it\nnote: %s", name, why);
    } else if (known && lam == known) {
        error_at(v->loc, "`%s` cannot be given to the new thread: it is declared in a block and uses `%s` from the code around it\nnote: %s", v->var->name, name, why);
        note_at(known->decl->loc, "`%s` is declared here", v->var->name);
    } else {
        error_at(v->loc, "%s cannot be given to the new thread: it may be a lambda that uses `%s` from the code around it\nnote: %s", what, name, why);
        if (lam->lambda) note_at(lam->lambda->loc, "a lambda of this type that uses `%s` is here", name);
    }
    return false;
}

static const char *reach_name(Func *f) {
    if (f->is_lambda) return *func_shown(f) ? xfmt("a lambda in `%s`", func_shown(f)) : "a lambda";
    return xfmt("`%s`", func_shown(f));
}

// The code a spawned call runs, through every call it makes, must leave alone what belongs
// to the first thread: the globals that can change, and Python.
static int reach_stamp;
static void reach(Func *g, Func *from, void *q_) {
    VEC(Func *) *q = q_;
    if (!g || g->reach_mark == reach_stamp) return;
    g->reach_mark = reach_stamp;
    g->reach_from = from;
    vec_push(*q, g);
}
static void check_spawn_reach(Spawn *sp) {
    VEC(Func *) q = {0};
    reach_stamp++;
    reach(sp->clo, NULL, &q);
    for (int h = 0; h < q.len; h++) {
        Func *f = q.data[h];
        if (f->own_thread_bar) {
            // how the spawned call gets there, first call first
            VEC(Func *) path = {0};
            for (Func *p = f; p && p != sp->clo; p = p->reach_from) vec_push(path, p);
            const char *how = reach_name(path.data[path.len - 1]);
            for (int i = path.len - 2; i >= 0; i--) how = xfmt("%s%s%s", how, i == path.len - 2 ? " calls " : ", which calls ", reach_name(path.data[i]));
            how = xfmt("%s%s%s", how, path.len > 1 ? ", which " : " ", f->own_thread_bar);
            CVar *v = f->own_thread_var;
            if (!v)
                error_at(sp->loc, "the spawned code would run Python code\nnote: %s\nnote: Python runs on the first thread only", how);
            else if (!v->is_fixed)
                error_at(sp->loc, "the spawned code would use the global variable `%s`, which is not `fixed`\nnote: %s\nnote: a global that can change belongs to the first thread: two threads could use it at the same moment\nhelp: give the value as an argument, or share it through a `Mutex`, an `Atomic` or a `Channel`", v->name, how);
            else
                error_at(sp->loc, "the spawned code would use the global `%s`, which holds an object\nnote: %s\nnote: %s", v->name, how, unsendable_why(v->type, unsendable_part(v->type)));
            if (v) note_at(f->own_thread_loc, "`%s` is used here", v->name);
            else note_at(f->own_thread_loc, "Python code is run here");
            return;
        }
        for (int i = 0; i < hidden_edges.len; i++) if (hidden_edges.data[i].from == f) reach(hidden_edges.data[i].to, f, &q);
        for (int i = 0; i < edges.len; i++) {
            Edge *e = &edges.data[i];
            if (e->from != f) continue;
            if (e->kind == 0) { reach(e->to, f, &q); continue; }
            for (int k = 0; k < all_funcs.len; k++) {
                Func *g = all_funcs.data[k];
                if (g->state != 2) continue;
                bool hit = e->kind == 1 ? overrides(g, e->to)
                         : e->kind == 2 ? (g->is_method && g->decl && g->decl->name == e->name)
                         : (g->address_taken && g->ftype == e->ftype);
                if (hit) reach(g, f, &q);
            }
        }
    }
}

static void check_spawn_site(Spawn *sp) {
    CExpr *c = sp->call;
    Func *fn = c->kind == CE_CALL || c->kind == CE_CALL_VIRT ? c->fn : NULL;
    if (c->kind == CE_CALL && fn->is_method && fn->owner && fn->owner->kind == TY_STRUCT && fn->mutates_this) {
        error_at(sp->loc, "`spawn` cannot call `%s`, which changes the struct it is called on: the new thread has a copy of the struct\nhelp: let the method give the new value back, and take it with `join()`", fn->name);
        return;
    }
    int extra = fn ? c->nargs - fn->nparams : c->kind == CE_CALL_IFACE ? 1 : 0;
    for (int i = 0; i < c->nargs; i++) {
        CExpr *v = sp->vals[i];
        const char *what = i < extra ? "the value the method is called on"
                         : fn ? xfmt("the argument for `%s`", fn->params[i - extra]->name) : xfmt("argument %d", i - extra + 1);
        if (v->type->kind == TY_FUNC) {
            if (!fn_value_ok(v, what)) return;
            continue;
        }
        Type *p = unsendable_part(v->type);
        if (p) {
            error_at(v->loc, "%s cannot be given to the new thread\nnote: %s\nhelp: give it the values it needs (numbers, text, structs, lists of them), and send results back with the task's result or a `Channel`", what, unsendable_why(v->type, p));
            return;
        }
    }
    if (sp->callee && !fn_value_ok(sp->callee, "this function value")) return;
    Type *p = unsendable_part(c->type);
    if (p) {
        error_at(sp->loc, "a `Task` cannot bring back `%s`\nnote: %s", type_str(c->type), unsendable_why(c->type, p));
        return;
    }
    check_spawn_reach(sp);
}

void check_parallel_regions(void) {
    check_ctor_this_uses();
    compute_effects();
    effects_known = true;
    check_builtin_methods();
    check_contract_conditions();
    for (int i = 0; i < spawns.len; i++) check_spawn_site(&spawns.data[i]);
    for (int i = 0; i < regions.len; i++) {
        Region *r = &regions.data[i];
        bool bad = false;
        for (int k = 0; k < r->ntasks && !bad; k++) {
            Func *t = r->tasks[k];
            if (t->effects & (EFF_GLOBAL | EFF_HEAP)) {
                error_at(t->eff_loc, "in parallel code, this %s\nnote: two tasks could do that at the same moment", t->eff_what);
                bad = true;
            }
        }
        if (!bad) analyze_region(r);
    }
}

// ---------------------------------------------------------------- Py.attempt

// Py.attempt(() => value) runs the function and gives Ok(value), or Err(text) if Python
// raised an error on the way. The function runs as a task-like body so that it can put
// its result straight into a variable out here.
CExpr *py_attempt(FnCtx *ctx, Expr *call) {
    Loc loc = call->loc;
    if (call->nitems != 1) { error_at(loc, "`Py.attempt` takes one function with no parameters: `Py.attempt(() => ...)`"); return ce_error(loc); }
    CExpr *f = check_expr(ctx, call->items[0], NULL);
    if (f->type->kind == TY_ERROR) return f;
    if (f->type->kind != TY_FUNC || f->type->nargs != 0 || f->type->ret == t_void) {
        error_at(call->items[0]->loc, "`Py.attempt` takes a function with no parameters that gives a value: `Py.attempt(() => ...)`");
        return ce_error(loc);
    }
    program_uses_python = true;
    Type *T = f->type->ret;
    Sym *rs = prelude ? mod_lookup_own(prelude, intern("Result")) : NULL;
    if (!rs) return ce_error(loc);
    Type *targs[2] = { T, t_string };
    Type *RT = type_nominal(rs->type, targs, 2);
    TypeInfo *ti = type_info(RT);
    int ok_i = 0, err_i = 1;
    for (int i = 0; i < ti->ncases; i++) {
        if (strcmp(ti->cases[i].name, "Ok") == 0) ok_i = i;
        if (strcmp(ti->cases[i].name, "Err") == 0) err_i = i;
    }
    StmtVec sv = {0};
    StmtVec *save = ctx->out;
    ctx->out = &sv;
    CVar *fv = new_tmp(ctx, f->type), *slot = new_tmp(ctx, T), *err = new_tmp(ctx, type_opt(t_string));
    emit(ctx, cs_let(fv, f, loc));
    emit(ctx, cs_let(slot, NULL, loc));
    TaskB t;
    task_begin(ctx, &t);
    CVar *islot = capture_by_ref(&t.tc, slot, ctx, loc);
    islot->mutated = true;
    CExpr *callx = ce_new(CE_CALL_CLOSURE, T, loc);
    callx->a = read_var(&t.tc, fv, ctx, loc);
    emit(&t.tc, cs_assign(ce_var(islot, loc), callx, loc));
    CExpr *clo = task_end(ctx, &t, loc);
    t.f->is_task = false;           // it runs right here, on this thread
    emit(ctx, cs_let(err, ce_intr(I_PY_ATTEMPT, err->type, loc, 1, clo), loc));
    ctx->out = save;
    CExpr *okv = ce_new(CE_ENUM, RT, loc), *erv = ce_new(CE_ENUM, RT, loc);
    okv->index = ok_i;
    okv->nargs = 1;
    okv->args = xalloc(sizeof(CExpr *));
    okv->args[0] = ce_var(slot, loc);
    erv->index = err_i;
    erv->nargs = 1;
    erv->args = xalloc(sizeof(CExpr *));
    erv->args[0] = ce_new(CE_OPT_GET, t_string, loc);
    erv->args[0]->a = ce_var(err, loc);
    CExpr *has = ce_new(CE_OPT_HAS, t_bool, loc);
    has->a = ce_var(err, loc);
    CExpr *pick = ce_new(CE_COND, RT, loc);
    pick->a = has;
    pick->b = erv;
    pick->c = okv;
    return ce_block(sv, pick, RT, loc);
}
