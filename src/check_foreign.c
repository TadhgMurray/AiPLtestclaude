// Foreign code: C and C++ imports become ordinary types and functions of the importing
// module. Each foreign function gets a small wrapper function whose body is the call
// itself; its `requires` are proved or tested like any other, and what it declares about
// its result (`ensures`, and the types) is trusted.
#include "check.h"

bool program_uses_python;
bool program_uses_weak;
bool opt_leak_check;
bool opt_trace;
extern Func *init_func;

// How a stop names the function a place is in: `name`, `Type.name` for a method, and
// `Type` for a constructor. A function value is named by the function it is written in.
// The values of the global variables are worked out in no function: "".
const char *func_shown(Func *f) {
    while (f && f->is_lambda && f->outer) f = f->outer;
    if (!f || f == init_func || f->is_lambda) return "";
    if (f->is_ctor && f->owner) return type_str(f->owner);
    if (f->is_method && f->owner) return xfmt("%s.%s", type_str_side(f->owner), f->name);
    return f->name;
}
Type *t_py;
ImportList foreign_imports;
char *foreign_cpp_source;

static Expr *mk_e(EKind k, Loc loc) {
    Expr *e = xalloc(sizeof *e);
    e->kind = k;
    e->loc = loc;
    return e;
}

static Stmt *mk_s(SKind k, Loc loc) {
    Stmt *s = xalloc(sizeof *s);
    s->kind = k;
    s->loc = loc;
    return s;
}

static Expr *call_named(const char *fn, Loc loc, int n) {
    Expr *c = mk_e(E_CALL, loc);
    c->a = mk_e(E_IDENT, loc);
    c->a->name = intern(fn);
    c->nitems = n;
    c->items = xalloc(sizeof(Expr *) * (size_t)(n + 1));
    c->refs = xalloc(sizeof(bool) * (size_t)(n + 1));
    return c;
}

// Called while a module's names are being collected. Returns the functions to add to it.
void register_foreign(Module *m, void (*declare)(Module *, Sym, Loc)) {
    VEC(FuncDecl *) funcs = {0};
    VEC(GlobalDecl *) globals = {0};
    for (int i = 0; i < m->nimports; i++) {
        ImportDecl *im = &m->imports[i];
        if (!im->foreign) continue;
        vec_push(foreign_imports, im);
        if (im->foreign == FOREIGN_PYTHON) {
            // `import python numpy as np;` is a fixed global `np` holding the module
            program_uses_python = true;
            GlobalDecl *g = xalloc(sizeof *g);
            g->name = im->alias;
            g->loc = im->loc;
            g->is_fixed = true;
            g->is_private = true;
            g->module = m;
            TypeExpr *te = xalloc(sizeof *te);
            te->kind = TE_NAME;
            te->loc = im->loc;
            te->name = intern("Py");
            g->type = te;
            SB path = {0};
            for (int k = 0; k < im->npath; k++) { if (k) sb_putc(&path, '.'); sb_puts(&path, im->path[k]); }
            Expr *c = call_named("__py_import", im->loc, 1);
            Expr *s = mk_e(E_STR, im->loc);
            s->nparts = 1;
            s->parts = xalloc(sizeof(StrPart));
            s->parts[0].text = intern(sb_str(&path));
            s->parts[0].len = (int)path.len;
            c->items[0] = s;
            g->init = c;
            vec_push(globals, g);
            continue;
        }
        for (int k = 0; k < im->nftypes; k++) {
            ForeignType *ft = &im->ftypes[k];
            TypeDecl *d = xalloc(sizeof *d);
            d->kind = D_FOREIGN;
            d->name = ft->name;
            d->loc = ft->loc;
            d->module = m;
            d->foreign = im->foreign;
            d->foreign_raw = ft->raw;
            d->import = im;
            ft->type = d;
            Sym s = { d->name, SYM_TYPE, NULL, d, NULL, m, false, false };
            declare(m, s, d->loc);
        }
        for (int k = 0; k < im->nffuncs; k++) {
            FuncDecl *f = im->ffuncs[k];
            f->import = im;
            f->module = m;
            const char *key = f->name;
            if (f->recv_type) {
                if (im->foreign != FOREIGN_CPP) { error_at(f->loc, "only a C++ import can declare methods"); continue; }
                // the object the method is called on is the wrapper's first parameter
                Param *np = xalloc(sizeof(Param) * (size_t)(f->nparams + 1));
                memcpy(np + 1, f->params, sizeof(Param) * (size_t)f->nparams);
                memset(np, 0, sizeof(Param));
                np[0].name = intern("self_");
                np[0].loc = f->loc;
                TypeExpr *te = xalloc(sizeof *te);
                te->kind = TE_NAME;
                te->loc = f->loc;
                te->name = f->recv_type;
                np[0].type = te;
                f->params = np;
                f->nparams++;
                key = intern(xfmt("%s.%s", f->recv_type, f->name));
            }
            // body: return __foreign(p1, ..., pn);
            Expr *c = call_named("__foreign", f->loc, f->nparams);
            for (int q = 0; q < f->nparams; q++) {
                c->items[q] = mk_e(E_IDENT, f->loc);
                c->items[q]->name = f->params[q].name;
            }
            bool is_void = f->ret->kind == TE_NAME && f->ret->tok == K_VOID;
            Stmt *st = mk_s(is_void ? S_EXPR : S_RETURN, f->loc);
            st->expr = c;
            Stmt *b = mk_s(S_BLOCK, f->loc);
            b->nstmts = 1;
            b->stmts = xalloc(sizeof(Stmt *));
            b->stmts[0] = st;
            b->end_loc = f->loc;
            f->body = b;
            f->is_sig = false;
            f->end_loc = f->loc;
            Sym s = { key, SYM_FUNC, f, NULL, NULL, m, false, false };
            declare(m, s, f->loc);
            vec_push(funcs, f);
        }
    }
    if (funcs.len) {
        FuncDecl **nf = xalloc(sizeof(FuncDecl *) * (size_t)(m->nfuncs + funcs.len));
        memcpy(nf, m->funcs, sizeof(FuncDecl *) * (size_t)m->nfuncs);
        memcpy(nf + m->nfuncs, funcs.data, sizeof(FuncDecl *) * (size_t)funcs.len);
        m->funcs = nf;
        m->nfuncs += funcs.len;
    }
    if (globals.len) {
        GlobalDecl **ng = xalloc(sizeof(GlobalDecl *) * (size_t)(m->nglobals + globals.len));
        memcpy(ng, globals.data, sizeof(GlobalDecl *) * (size_t)globals.len);
        memcpy(ng + globals.len, m->globals, sizeof(GlobalDecl *) * (size_t)m->nglobals);
        m->globals = ng;
        m->nglobals += globals.len;
    }
}

static bool is_c_scalar(Type *t) {
    return type_is_number(t) || t == t_bool || t == t_char;
}

// Can a value of this type cross the boundary?
static bool crossable(Type *t, int lang, bool is_ref, bool is_ret) {
    if (is_c_scalar(t)) return !is_ret || !is_ref;
    if (t->kind == TY_FOREIGN) return t->decl->foreign == lang;
    if (t->kind == TY_LIST && type_is_number(t->elem)) return lang == FOREIGN_CPP ? !is_ref : !is_ret;
    if (is_ref) return false;
    if (t == t_string) return true;
    if (lang == FOREIGN_C && t->kind == TY_OPT && (t->elem == t_string || t->elem->kind == TY_FOREIGN)) return true;
    return false;
}

void check_foreign_signature(Func *f) {
    FuncDecl *d = f->decl;
    const char *lang = d->foreign == FOREIGN_C ? "C" : "C++";
    for (int i = 0; i < f->nparams; i++) {
        CVar *p = f->params[i];
        if (p->type->kind == TY_ERROR) continue;
        if (p->is_ref && type_has_cond(p->type)) {
            // what foreign code leaves in the variable is not tested
            error_at(p->loc, "a `ref` parameter of type `%s` cannot be handed to %s\nnote: %s could leave a value there that does not meet the condition of `%s`\nhelp: take the plain `%s`, and convert it after the call",
                     type_str(p->type), lang, lang, type_str(p->type), type_str(type_erase(p->type)));
            continue;
        }
        if (!crossable(type_erase(p->type), d->foreign, p->is_ref, false))
            error_at(p->loc, "a %s%s parameter cannot be handed to %s\nnote: numbers, `bool`, `string`, lists of numbers and the import's own types can",
                     p->is_ref ? "`ref` " : "", type_str(p->type), lang);
    }
    if (f->ret != t_void && f->ret->kind != TY_ERROR && !crossable(type_erase(f->ret), d->foreign, false, true))
        error_at(d->loc, "a foreign function cannot give back a `%s` from %s\nnote: numbers, `bool`, `string` and the import's own types can", type_str(f->ret), lang);
    if (d->tmpl) {
        // every $n in the expression must name a parameter
        int first = d->recv_type ? 0 : 1, last = d->recv_type ? f->nparams - 1 : f->nparams;
        for (const char *c = d->tmpl; *c; c++) {
            if (*c != '$') continue;
            if (c[1] < '0' || c[1] > '9') { error_at(d->loc, "in the foreign expression, `$` must be followed by a parameter's number"); break; }
            int n = (int)strtol(c + 1, NULL, 10);
            if (n < first || n > last) { error_at(d->loc, "the foreign expression uses `$%d`, but the parameters are numbered %d to %d", n, first, last); break; }
        }
    }
}

// ---------------------------------------------------------------- Python

// Values of these types can be copied to Python and back, tested on the way back.
bool py_convertible(Type *t) {
    switch (t->kind) {
    case TY_PY: case TY_BOOL: case TY_STRING: case TY_CHAR: return true;
    case TY_LIST: case TY_OPT: return py_convertible(t->elem);
    case TY_MAP: return py_convertible(t->elem) && py_convertible(t->val);
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) if (!py_convertible(t->args[i])) return false;
        return true;
    default: return type_is_number(t);
    }
}

// A Python copy of a CSafe value; NULL if its type cannot cross.
CExpr *py_from(FnCtx *ctx, CExpr *e, Loc loc) {
    Type *t = e->type;
    if (t->kind == TY_PY || t->kind == TY_ERROR) return e;
    if (t->kind == TY_NONE) e = coerce(ctx, e, type_opt(t_int), loc, NULL);
    else if (t->kind == TY_EMPTY_LIST) e = coerce(ctx, e, type_list(t_int), loc, NULL);
    else if (t->kind == TY_EMPTY_BRACES) e = coerce(ctx, e, type_map(t_int, t_int), loc, NULL);
    if (!py_convertible(e->type)) return NULL;
    return ce_intr(I_PY_FROM, t_py, loc, 1, e);
}

CExpr *py_coerce(FnCtx *ctx, CExpr *e, Type *to) {
    if (to->kind == TY_PY) return py_from(ctx, e, e->loc);
    if (type_has_cond(to)) return NULL;         // a condition is tested on the way in: only a whole value converts (see try_coerce)
    if (e->type->kind == TY_PY && py_convertible(to)) return ce_intr(I_PY_TO, to, e->loc, 1, e);
    return NULL;
}

static CExpr *py_arg(FnCtx *ctx, Expr *a) {
    CExpr *v = check_expr(ctx, a, NULL);
    if (v->type->kind == TY_ERROR) return v;
    CExpr *p = py_from(ctx, v, a->loc);
    if (!p) { error_at(a->loc, "a `%s` cannot be handed to Python\nnote: numbers, `bool`, text, lists, maps, tuples and `none` can", type_str(v->type)); return v; }
    return p;
}

CExpr *py_attr(CExpr *base, const char *name, Loc loc) {
    CExpr *g = ce_intr(I_PY_GETATTR, t_py, loc, 1, base);
    g->sval = name;
    g->slen = (int)strlen(name);
    return g;
}

CExpr *py_call(FnCtx *ctx, CExpr *callee, Expr *call) {
    Loc loc = call->loc;
    CExpr *c = ce_new(CE_INTR, t_py, loc);
    c->op = I_PY_CALL;
    c->nargs = call->nitems + 1;
    c->args = xalloc(sizeof(CExpr *) * (size_t)(c->nargs + 1));
    c->args[0] = callee;
    bool bad = false;
    for (int i = 0; i < call->nitems; i++) {
        if (call->refs && call->refs[i]) { error_at(call->items[i]->loc, "`ref` cannot be used when calling Python"); bad = true; }
        c->args[i + 1] = py_arg(ctx, call->items[i]);
        if (c->args[i + 1]->type->kind != TY_PY) bad = true;
    }
    if (bad) c->type = t_error;
    return c;
}

CExpr *py_binary(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc) {
    CExpr *a = py_from(ctx, l, loc), *b = py_from(ctx, r, loc);
    if (!a || !b) {
        error_at(loc, "`%s` cannot be used between a `%s` and a `%s`", tok_name((Tok)tok), type_str(l->type), type_str(r->type));
        CExpr *e = ce_new(CE_INT, t_error, loc);
        return e;
    }
    int op = -1;
    bool cmp = false;
    switch (tok) {
    case T_PLUS: op = OP_ADD; break;
    case T_MINUS: op = OP_SUB; break;
    case T_STAR: op = OP_MUL; break;
    case T_SLASH: op = OP_DIV; break;
    case T_PERCENT: op = OP_MOD; break;
    case T_EQ: op = OP_EQ; cmp = true; break;
    case T_NE: op = OP_NE; cmp = true; break;
    case T_LT: op = OP_LT; cmp = true; break;
    case T_LE: op = OP_LE; cmp = true; break;
    case T_GT: op = OP_GT; cmp = true; break;
    case T_GE: op = OP_GE; cmp = true; break;
    default: break;
    }
    if (op < 0) {
        error_at(loc, "`%s` cannot be used on Python values\nhelp: convert them first, as in `int(x)`", tok_name((Tok)tok));
        return ce_new(CE_INT, t_error, loc);
    }
    CExpr *e = ce_intr(cmp ? I_PY_CMP : I_PY_BINOP, cmp ? t_bool : t_py, loc, 2, a, b);
    e->ival = op;
    return e;
}

// Does this expression start from a Python value? Then all of it is one: `np.linalg`, `a[0].shape`, `f(x).y`.
bool py_starts_in(FnCtx *ctx, Expr *e) {
    for (;;) {
        if (e->kind == E_FIELD || e->kind == E_INDEX || e->kind == E_CALL) { e = e->a; continue; }
        if (e->kind != E_IDENT) return false;
        CVar *v = lookup_local(ctx, e->name, NULL);
        if (v) return v->type && v->type->kind == TY_PY;
        Sym *s = mod_lookup(ctx->mod, e->name);
        return s && s->kind == SYM_GLOBAL && s->global->gdecl && s->global->gdecl->type &&
               s->global->gdecl->type->kind == TE_NAME && s->global->gdecl->type->name && strcmp(s->global->gdecl->type->name, "Py") == 0;
    }
}

// `x[k] = v` and `x.name = v` where x is a Python value. Returns false if the target is not one.
bool py_assign(FnCtx *ctx, Stmt *s) {
    if (s->ntargets != 1 || s->kind != S_ASSIGN) return false;
    Expr *t = s->targets[0];
    if ((t->kind != E_INDEX && !(t->kind == E_FIELD && t->op == 0)) || !py_starts_in(ctx, t->a)) return false;
    Loc loc = s->loc;
    if (s->op != T_ASSIGN) { error_at(loc, "write this out in full for a Python value: `x[k] = x[k] + ...`"); return true; }
    CExpr *base = check_expr(ctx, t->a, NULL);
    if (base->type->kind != TY_PY) { if (base->type->kind != TY_ERROR) error_at(loc, "cannot assign into this"); return true; }
    CExpr *v = py_arg(ctx, s->values[0]);
    if (v->type->kind != TY_PY) return true;
    CExpr *e;
    if (t->kind == E_INDEX) {
        CExpr *k = py_arg(ctx, t->b);
        if (k->type->kind != TY_PY) return true;
        e = ce_intr(I_PY_SETITEM, t_void, loc, 3, base, k, v);
    } else {
        e = ce_intr(I_PY_SETATTR, t_void, loc, 2, base, v);
        e->sval = t->name;
        e->slen = (int)strlen(t->name);
    }
    emit(ctx, cs_expr(e));
    return true;
}
