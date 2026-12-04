// Checker, part 1: modules, names, declared types, and instantiating functions.
#include "check.h"
#include <sys/stat.h>

ModuleList modules;
FuncVec all_funcs;
VarVec all_globals;
Func *main_func;
Func *init_func;
const char *lib_dir;
Module *prelude;

static VEC(Func *) worklist;
static VEC(Module *) init_order;
static int id_counter = 0;

int next_id(void) { return ++id_counter; }

// ---------------------------------------------------------------- modules

static bool file_exists(const char *p) {
    struct stat st;
    return stat(p, &st) == 0 && S_ISREG(st.st_mode);
}

static Module *load_module(const char *path, const char *name, bool is_lib) {
    path = intern(path);
    for (int i = 0; i < modules.len; i++)
        if (modules.data[i]->path == path) return modules.data[i];
    char *text = read_file(path);
    if (!text) fatal("cannot read `%s`", path);
    int file = src_add(path, text);
    Module *m = parse_file(file, name, is_lib);
    for (int i = 0; i < modules.len; i++)
        if (modules.data[i]->name == m->name)
            fatal("two different files are both the module `%s`: %s and %s", m->name, modules.data[i]->path, path);
    vec_push(modules, m);
    const char *slash = strrchr(path, '/');
    char *dir = slash ? xstrndup(path, (size_t)(slash - path)) : xstrndup(".", 1);
    for (int i = 0; i < m->nimports; i++) {
        ImportDecl *im = &m->imports[i];
        if (im->foreign) continue;
        SB rel = {0};
        for (int k = 0; k < im->npath; k++) { if (k) sb_putc(&rel, '/'); sb_puts(&rel, im->path[k]); }
        sb_puts(&rel, ".csafe");
        char *c1 = xfmt("%s/%s", dir, sb_str(&rel));
        char *c2 = xfmt("%s/%s", lib_dir, sb_str(&rel));
        const char *last = im->path[im->npath - 1];
        if (!is_lib && !im->lib_only && file_exists(c1)) im->target = load_module(c1, last, false);
        else if (file_exists(c2)) im->target = load_module(c2, last, true);
        else {
            error_at(im->loc, "cannot find the module `%s` (looked for %s and in the standard library)", last, c1);
            exit(1);
        }
    }
    vec_push(init_order, m);
    return m;
}

// Where a name of a module was declared.
static Loc sym_loc(Sym *s) {
    if (s->kind == SYM_FUNC && s->func) return s->func->loc;
    if (s->kind == SYM_TYPE && s->type) return s->type->loc;
    if (s->kind == SYM_GLOBAL && s->global) return s->global->loc;
    return (Loc){ 0, 0, 0 };
}

static void declare_sym(Module *m, Sym s, Loc loc) {
    ModScope *sc = m->scope;
    for (int i = 0; i < sc->syms.len; i++) {
        if (sc->syms.data[i].name == s.name) {
            error_at(loc, "`%s` is already declared in this file\nhelp: there is no overloading: every function, type and global needs its own name", s.name);
            note_at(sym_loc(&sc->syms.data[i]), "`%s` is first declared here", s.name);
            return;
        }
    }
    vec_push(sc->syms, s);
}

static void build_scope(Module *m) {
    m->scope = xalloc(sizeof(ModScope));
    int own_funcs = m->nfuncs;
    register_foreign(m, declare_sym);
    int all_funcs_n = m->nfuncs;
    m->nfuncs = own_funcs;          // the foreign ones are declared already, under their own names
    for (int i = 0; i < m->ntypes; i++) {
        TypeDecl *d = m->types[i];
        Sym s = { d->name, SYM_TYPE, NULL, d, NULL, m, false, d->is_private };
        declare_sym(m, s, d->loc);
    }
    for (int i = 0; i < m->nfuncs; i++) {
        FuncDecl *f = m->funcs[i];
        Sym s = { f->name, SYM_FUNC, f, NULL, NULL, m, false, f->is_private };
        declare_sym(m, s, f->loc);
    }
    for (int i = 0; i < m->nglobals; i++) {
        GlobalDecl *g = m->globals[i];
        CVar *v = xalloc(sizeof *v);
        v->name = g->name;
        v->is_global = true;
        v->gdecl = g;
        v->module = m;
        v->is_fixed = g->is_fixed;
        v->loc = g->loc;
        v->has_init = true;
        v->da = -1;
        v->id = next_id();
        v->cname = xfmt("g_%s_%s", m->name, g->name);
        g->var = v;
        Sym s = { g->name, SYM_GLOBAL, NULL, NULL, v, m, false, g->is_private };
        declare_sym(m, s, g->loc);
    }
    m->nfuncs = all_funcs_n;
}

Sym *mod_lookup_own(Module *m, const char *name) {
    ModScope *sc = m->scope;
    for (int i = 0; i < sc->syms.len; i++)
        if (sc->syms.data[i].name == name) return &sc->syms.data[i];
    return NULL;
}

Sym *mod_lookup(Module *m, const char *name) {
    Sym *s = mod_lookup_own(m, name);
    if (s) return s;
    if (prelude && m != prelude) {
        s = mod_lookup_own(prelude, name);
        if (s && s->kind == SYM_TYPE && s->type == result_decl) return NULL;      // written `T or E`, never by its name
        if (s && !s->is_private && s->kind != SYM_MODULE && !s->imported) return s;
    }
    return NULL;
}

static void resolve_imports(Module *m) {
    for (int i = 0; i < m->nimports; i++) {
        ImportDecl *im = &m->imports[i];
        if (im->foreign) continue;
        Module *t = im->target;
        if (im->nnames) {
            for (int k = 0; k < im->nnames; k++) {
                Sym *s = mod_lookup_own(t, im->names[k]);
                if (!s || s->imported || s->kind == SYM_MODULE) {
                    near_start(im->names[k]);
                    near_syms(t, 15, true);
                    error_at(im->loc, "the module `%s` has nothing named `%s`%s", t->name, im->names[k], near_help());
                    continue;
                }
                if (s->is_private) {
                    error_at(im->loc, "`%s` is private to the module `%s`", im->names[k], t->name);
                    continue;
                }
                Sym c = *s;
                c.imported = true;
                declare_sym(m, c, im->loc);
            }
        } else {
            Sym s = { im->alias ? im->alias : im->path[im->npath - 1], SYM_MODULE, NULL, NULL, NULL, t, true, false };
            declare_sym(m, s, im->loc);
        }
    }
}

FuncDecl *prelude_func(const char *name) {
    if (!prelude) return NULL;
    Sym *s = mod_lookup_own(prelude, intern(name));
    return s && s->kind == SYM_FUNC ? s->func : NULL;
}

// ---------------------------------------------------------------- types

bool type_is_hashable(Type *t) {
    switch (t->kind) {
    case TY_BOOL: case TY_CHAR: case TY_STRING: case TY_ERROR: case TY_PARAM: return true;
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) if (!type_is_hashable(t->args[i])) return false;
        return true;
    case TY_OPT: case TY_ARRAY: return type_is_hashable(t->elem);
    case TY_STRUCT: {
        TypeInfo *ti = type_info(t);
        for (int i = 0; i < ti->nfields; i++) if (!type_is_hashable(ti->fields[i].type)) return false;
        return true;
    }
    case TY_ENUM: {
        TypeInfo *ti = type_info(t);
        if (ti->state == 1) return true;
        for (int i = 0; i < ti->ncases; i++)
            for (int k = 0; k < ti->cases[i].nfields; k++)
                if (ti->cases[i].fields[k].type != t && !type_is_hashable(ti->cases[i].fields[k].type)) return false;
        return true;
    }
    default: return type_is_number(t);
    }
}

bool type_is_ordered(Type *t) {
    switch (t->kind) {
    case TY_CHAR: case TY_STRING: case TY_ERROR: case TY_PARAM: return true;
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) if (!type_is_ordered(t->args[i])) return false;
        return true;
    case TY_LIST: case TY_ARRAY: return type_is_ordered(t->elem);
    case TY_STRUCT: case TY_CLASS: case TY_ENUM: return type_provides(t, BI_ORDERED);
    default: return type_is_number(t);
    }
}

// ---------------------------------------------------------------- built-in interfaces

static const struct { const char *name, *method; } bi_tab[BI_COUNT] = {
    { "Ordered", "less" }, { "Add", "add" }, { "Sub", "sub" }, { "Mul", "mul" }, { "Div", "div" }, { "Rem", "rem" },
    { "Neg", "neg" }, { "Indexed", "get" }, { "Iterable", "items" }, { "Sized", "len" }, { "Container", "contains" },
    { "Printable", "to_text" },
};

int builtin_iface(const char *name) {
    for (int i = 0; i < BI_COUNT; i++) if (strcmp(name, bi_tab[i].name) == 0) return i;
    return -1;
}
const char *bi_name(int bi) { return bi_tab[bi].name; }
const char *bi_method(int bi) { return bi_tab[bi].method; }

int bi_of_operator(int tok) {
    switch (tok) {
    case T_PLUS: return BI_ADD;
    case T_MINUS: return BI_SUB;
    case T_STAR: return BI_MUL;
    case T_SLASH: return BI_DIV;
    case T_PERCENT: return BI_REM;
    default: return -1;
    }
}

bool type_is_user(Type *t) { return t->kind == TY_STRUCT || t->kind == TY_CLASS || t->kind == TY_ENUM; }

bool type_provides(Type *t, int bi) { return type_is_user(t) && (type_info(t)->builtins & 1u << bi); }

const char *bi_form(Type *t, int bi) {
    const char *n = type_str(t);
    switch (bi) {
    case BI_ORDERED: return xfmt("bool less(%s other)", n);
    case BI_NEG: return xfmt("%s neg()", n);
    case BI_INDEXED: return "V get(K key)";
    case BI_ITERABLE: return "stream[T] items()";
    case BI_SIZED: return "int len()";
    case BI_CONTAINER: return "bool contains(T x)";
    case BI_PRINTABLE: return "string to_text()";
    default: return xfmt("%s %s(%s other)", n, bi_tab[bi].method, n);
    }
}

Func *bi_func(Type *t, int bi, bool setter) {
    if (!type_provides(t, bi)) return NULL;
    Method *m = find_method(t, intern(setter ? "set" : bi_tab[bi].method));
    if (!m || m->decl->ntparams) return NULL;
    return m->impl ? m->impl : method_instance(m->owner, m->decl, NULL, 0);
}

// What to say to someone who used `gives` (an operator, `for`, `len`) on a type of the
// program that does not provide the interface behind it.
const char *bi_hint(Type *t, int bi, const char *gives) {
    if (!type_is_user(t) || type_is_or(t)) return "";
    const char *kind = t->kind == TY_STRUCT ? "struct" : t->kind == TY_CLASS ? "class" : "datatype";
    if (find_method(t, intern(bi_tab[bi].method)))
        return xfmt("\nhelp: `%s` has a method `%s`, but does not list `%s`: write `%s %s : %s` and it gives %s",
                    t->decl->name, bi_tab[bi].method, bi_tab[bi].name, kind, t->decl->name, bi_tab[bi].name, gives);
    return xfmt("\nhelp: a type gives %s by listing `%s` and having the method `%s`", gives, bi_tab[bi].name, bi_form(t, bi));
}

// Is `te`, written after the `:` of a type, one of the built-in interfaces? A type of the
// program with the same name comes first. (BI_COUNT: `Equal` or `Hashable`, which are not listed.)
static int builtin_super(TypeDecl *d, TypeExpr *te) {
    if (te->kind != TE_NAME || te->tok || te->qual) return -1;
    int bi = builtin_iface(te->name);
    if (bi < 0 && strcmp(te->name, "Equal") != 0 && strcmp(te->name, "Hashable") != 0) return -1;
    Sym *s = mod_lookup(d->module, te->name);
    if (s && s->kind == SYM_TYPE) return -1;
    return bi < 0 ? BI_COUNT : bi;
}

// The built-in interfaces a declaration lists. Done before its fields are resolved, so that
// a field whose type asks `T: Ordered` of this very type finds the answer.
static void list_builtins(TypeDecl *d, TypeInfo *ti) {
    for (int i = 0; i < d->nsupers; i++) {
        TypeExpr *te = d->supers[i];
        int bi = builtin_super(d, te);
        if (bi < 0) continue;
        if (bi == BI_COUNT) error_at(te->loc, "`%s` is not listed: every type that can provide it does so by itself", te->name);
        else if (te->nargs) {
            error_at(te->loc, "`%s` does not take type arguments\nnote: the types are those of the method `%s`", te->name, bi_tab[bi].method);
            ti->own_builtins |= 1u << bi;
        } else if (ti->own_builtins & 1u << bi) error_at(te->loc, "`%s` is listed twice", te->name);
        else ti->own_builtins |= 1u << bi;
    }
    ti->builtins = ti->own_builtins;
}

static void drop_builtin(TypeInfo *ti, int bi) {
    ti->builtins &= ~(1u << bi);
    ti->own_builtins &= ~(1u << bi);
    ti->bad_builtins |= 1u << bi;
}

// The type lists the interface, but with a mistake that was reported where the type is declared.
// A use of the operator then has nothing to add.
bool bi_broken(Type *t, int bi) {
    return type_is_user(t) && (type_info(t)->bad_builtins & 1u << bi) != 0;
}

// A type that lists a built-in interface has the method it stands for, in the form it needs.
static void check_builtin_conformance(Type *t, TypeInfo *ti) {
    TypeDecl *d = t->decl;
    for (int bi = 0; bi < BI_COUNT; bi++) {
        if (!(ti->own_builtins & 1u << bi)) continue;
        const char *mn = intern(bi_tab[bi].method);
        Method *m = find_method(t, mn);
        if (!m) {
            Loc at = d->loc;
            for (int i = 0; i < d->nsupers; i++) if (builtin_super(d, d->supers[i]) == bi) at = d->supers[i]->loc;
            error_at(at, "`%s` lists `%s` but has no method `%s`\nhelp: add `%s`", d->name, bi_tab[bi].name, mn, bi_form(t, bi));
            drop_builtin(ti, bi);
            continue;
        }
        Func *f = m->decl->ntparams ? NULL : m->impl ? m->impl : method_instance(m->owner, m->decl, NULL, 0);
        bool ok = f && !m->decl->is_private;
        for (int i = 0; ok && i < f->nparams; i++) if (f->params[i]->is_ref) ok = false;
        if (ok) {
            int np = f->nparams;
            Type *p0 = np ? f->params[0]->type : NULL;
            switch (bi) {
            case BI_ORDERED: ok = np == 1 && f->ret == t_bool && (p0 == t || (t->kind == TY_CLASS && p0->kind == TY_CLASS && class_is_subclass(t, p0))); break;
            case BI_NEG: ok = np == 0 && f->ret == t; break;
            case BI_INDEXED: ok = np == 1 && f->ret != t_void; break;
            case BI_ITERABLE: ok = np == 0 && f->ret->kind == TY_STREAM; break;
            case BI_SIZED: ok = np == 0 && f->ret == t_int; break;
            case BI_CONTAINER: ok = np == 1 && f->ret == t_bool; break;
            case BI_PRINTABLE: ok = np == 0 && f->ret == t_string; break;
            default: ok = np == 1 && f->ret != t_void; break;
            }
        }
        if (!ok) {
            error_at(m->decl->loc, "the method `%s` of `%s` does not have the form that `%s` needs\nhelp: write it as `%s`%s", mn, d->name, bi_tab[bi].name, bi_form(t, bi),
                     bi >= BI_ADD && bi <= BI_REM ? xfmt(" (the parameter and the result may have other types than `%s`)", type_str(t)) :
                     m->decl->is_private ? ", and not `private`" : "");
            drop_builtin(ti, bi);
            continue;
        }
        if (bi == BI_INDEXED) {
            Method *sm = find_method(t, intern("set"));
            Func *sf = !sm || sm->decl->ntparams ? NULL : sm->impl ? sm->impl : method_instance(sm->owner, sm->decl, NULL, 0);
            if (sm && !(sf && !sm->decl->is_private && sf->nparams == 2 && sf->ret == t_void && sf->params[0]->type == f->params[0]->type &&
                        sf->params[1]->type == f->ret && !sf->params[0]->is_ref && !sf->params[1]->is_ref)) {
                error_at(sm->decl->loc, "the method `set` of `%s` does not fit its `get`\nnote: `x[key] = value` is `x.set(key, value)`, with the key and the value that `get` has\nhelp: write it as `void set(%s key, %s value)`",
                         d->name, type_str(f->params[0]->type), type_str(f->ret));
                drop_builtin(ti, bi);
            }
        }
    }
    // printing and ordering reach the type also from inside the run-time library (a list of them
    // is printed, two tuples of them are compared): through these two functions of the library
    FuncDecl *of = prelude_func("__order"), *tf = prelude_func("__text");
    if (type_has_param(t)) return;
    if ((ti->builtins & 1u << BI_ORDERED) && of) ti->order_fn = func_instance(of, &t, 1);
    if ((ti->builtins & 1u << BI_PRINTABLE) && tf) ti->text_fn = func_instance(tf, &t, 1);
}

// Does `arg` provide the built-in interface when it is asked of a placeholder (`where T: Add`)?
// The built-in types provide what their operators give; a type of the program must list it,
// and for the arithmetic ones in the form `T add(T other)`.
static bool bound_holds(Type *arg, int bi, const char **why) {
    *why = "";
    if (type_is_user(arg)) {
        if (bi_broken(arg, bi)) return true;
        if (!type_provides(arg, bi)) {
            const char *kind = arg->kind == TY_STRUCT ? "struct" : arg->kind == TY_CLASS ? "class" : "datatype";
            if (type_is_or(arg)) return false;          // the library's: nothing can be listed on it
            if (find_method(arg, intern(bi_tab[bi].method)))
                *why = xfmt("\nhelp: `%s` has a method `%s`, but does not list `%s`: write `%s %s : %s`", arg->decl->name, bi_tab[bi].method, bi_tab[bi].name,
                            kind, arg->decl->name, bi_tab[bi].name);
            else
                *why = xfmt("\nhelp: write `%s %s : %s` and give it the method `%s`", kind, arg->decl->name, bi_tab[bi].name, bi_form(arg, bi));
            return false;
        }
        if (bi >= BI_ADD && bi <= BI_NEG) {
            Func *f = bi_func(arg, bi, false);
            if (!f || f->ret != arg || (f->nparams && f->params[0]->type != arg)) {
                *why = xfmt("\nnote: asked of a placeholder, `%s` means `%s`", bi_tab[bi].name, bi_form(arg, bi));
                return false;
            }
        }
        return true;
    }
    switch (bi) {
    case BI_ORDERED: return type_is_ordered(arg);
    case BI_PRINTABLE: return true;
    case BI_ADD: return type_is_number(arg) || arg->kind == TY_STRING || arg->kind == TY_LIST;
    case BI_SUB: case BI_MUL: case BI_DIV: case BI_REM: return type_is_number(arg);
    case BI_NEG: return type_is_float(arg) || (type_is_int(arg) && type_is_signed(arg));
    case BI_INDEXED: return arg->kind == TY_LIST || arg->kind == TY_MAP || arg->kind == TY_STRING;
    case BI_ITERABLE: return arg->kind == TY_LIST || arg->kind == TY_MAP || arg->kind == TY_SET || arg->kind == TY_STRING || arg->kind == TY_STREAM;
    case BI_SIZED: case BI_CONTAINER: return arg->kind == TY_LIST || arg->kind == TY_MAP || arg->kind == TY_SET || arg->kind == TY_STRING;
    default: return false;
    }
}

bool class_is_subclass(Type *sub, Type *sup) {
    for (Type *c = sub; c; c = type_info(c)->parent) if (c == sup) return true;
    return false;
}

bool type_implements(Type *t, Type *iface) {
    if (t->kind != TY_STRUCT && t->kind != TY_CLASS && t->kind != TY_ENUM) return false;
    TypeInfo *ti = type_info(t);
    for (int i = 0; i < ti->nifaces; i++) if (ti->ifaces[i] == iface) return true;
    return false;
}

bool check_constraint(Type *arg, const char *constraint, Module *m, Loc loc, const char *what) {
    if (!constraint || arg->kind == TY_ERROR || type_has_param(arg)) return true;
    bool ok;
    const char *why = "";
    Sym *s = mod_lookup(m, constraint);
    bool own = s && s->kind == SYM_TYPE;            // a type of the program with this name comes before the built-in one
    if (!own && builtin_iface(constraint) >= 0) ok = bound_holds(arg, builtin_iface(constraint), &why);
    else if (!own && strcmp(constraint, "Hashable") == 0) ok = type_is_hashable(arg);
    else if (!own && strcmp(constraint, "Equal") == 0) ok = true;
    else {
        if (!s || s->kind != SYM_TYPE || s->type->kind != D_INTERFACE) {
            error_at(loc, "`%s` is not an interface", constraint);
            return false;
        }
        if (s->type->ntparams) { error_at(loc, "a generic interface cannot be used as a requirement here"); return false; }
        ok = type_implements(arg, type_nominal(s->type, NULL, 0));
    }
    if (!ok) error_at(loc, "%s must provide `%s`, but `%s` does not%s", what, constraint, type_str(arg), why);
    return ok;
}

// Whether a type argument provides all that its placeholder must; an error names each bound it does not.
bool check_bounds(Type *arg, TParam *tp, Module *m, Loc loc, const char *what) {
    bool ok = true;
    for (int i = 0; i < tp->nbounds; i++) if (!check_constraint(arg, tp->bounds[i], m, loc, what)) ok = false;
    return ok;
}

// The value of a whole number that is known when compiling: a literal, a `fixed` global whose
// starting value is one, or `+ - * / %` of those. (This is what the length of an array may be.)
bool const_int_expr(Module *m, Expr *e, int64_t *out, int depth) {
    if (!e || depth > 32) return false;
    switch (e->kind) {
    case E_INT:
        if (e->ival > (uint64_t)INT64_MAX) return false;
        *out = (int64_t)e->ival;
        return true;
    case E_UNARY: {
        int64_t a;
        if (e->op != T_MINUS || !const_int_expr(m, e->a, &a, depth + 1)) return false;
        return !__builtin_sub_overflow((int64_t)0, a, out);
    }
    case E_BINARY: {
        int64_t a, b;
        if (!const_int_expr(m, e->a, &a, depth + 1) || !const_int_expr(m, e->b, &b, depth + 1)) return false;
        switch (e->op) {
        case T_PLUS: return !__builtin_add_overflow(a, b, out);
        case T_MINUS: return !__builtin_sub_overflow(a, b, out);
        case T_STAR: return !__builtin_mul_overflow(a, b, out);
        case T_SLASH: if (b == 0 || (a == INT64_MIN && b == -1)) return false; *out = a / b; return true;
        case T_PERCENT: if (b == 0 || (a == INT64_MIN && b == -1)) return false; *out = a % b; return true;
        default: return false;
        }
    }
    case E_IDENT: {
        Sym *s = mod_lookup(m, e->name);
        if (!s || s->kind != SYM_GLOBAL || !s->global->gdecl) return false;
        GlobalDecl *g = s->global->gdecl;
        if (!g->is_fixed) return false;
        if (g->type && !(g->type->kind == TE_NAME && (g->type->tok == K_INT || g->type->tok == K_BYTE || (g->type->tok >= K_I8 && g->type->tok <= K_U64)))) return false;
        return const_int_expr(g->module, g->init, out, depth + 1);
    }
    default: return false;
    }
}

// ---------------------------------------------------------------- `type Name = T;` (SPEC 5.6)

// The aliases being worked out, innermost last: a name met again here is a cycle.
static TypeDecl *alias_stack[64];
static int alias_depth;

// What `Name[args]` stands for: the type it names, or, with a condition, a type of its own
// shaped like that one (see type_cond).
static Type *alias_of_args(TypeDecl *d, Type **args, int n, Loc loc) {
    if (d->alias_bad) return t_error;
    if (n == 0 && d->alias_type) return d->alias_type;
    if (d->alias_state == 1) {
        SB b = {0};
        int from = 0;
        for (int i = 0; i < alias_depth; i++) if (alias_stack[i] == d) from = i;
        for (int i = from; i < alias_depth; i++) sb_printf(&b, i == from ? "`%s` uses " : "`%s`, which uses ", alias_stack[i]->name);
        sb_printf(&b, "`%s` again", d->name);
        error_at(d->loc, "the type `%s` is defined in terms of itself\nnote: %s\nhelp: a type can hold itself only inside a struct, class or datatype", d->name, sb_str(&b));
        for (int i = from; i < alias_depth; i++) alias_stack[i]->alias_bad = true;
        (void)loc;
        return t_error;
    }
    if (alias_depth >= 64) return t_error;
    d->alias_state = 1;
    alias_stack[alias_depth++] = d;
    TBind *tb = NULL;
    for (int i = d->ntparams - 1; i >= 0; i--) {
        TBind *b = xalloc(sizeof *b);
        b->name = d->tparams[i].name;
        b->type = args[i];
        b->next = tb;
        tb = b;
    }
    Type *base = resolve_type(d->module, tb, d->alias_of);
    alias_depth--;
    d->alias_state = 0;
    if (d->alias_bad || base->kind == TY_ERROR) { if (n == 0) d->alias_bad = true; return t_error; }
    if (base == t_void) {
        error_at(d->alias_of->loc, "`void` cannot be given another name");
        d->alias_bad = true;
        return t_error;
    }
    Type *r = d->cond ? type_cond(d, base, args, n) : base;
    if (n == 0) d->alias_type = r;
    return r;
}

static Type *resolve_alias(TypeDecl *d, Module *m, TBind *tb, TypeExpr *te) {
    if (te->nargs != d->ntparams) {
        if (d->ntparams == 0) error_at(te->loc, "`%s` does not take type arguments", d->name);
        else error_at(te->loc, "`%s` needs %d type argument%s, as in `%s[...]`", d->name, d->ntparams, d->ntparams == 1 ? "" : "s", d->name);
        return t_error;
    }
    Type *args[64];
    for (int i = 0; i < te->nargs && i < 64; i++) {
        args[i] = resolve_type(m, tb, te->args[i]);
        if (args[i]->kind == TY_ERROR) return t_error;
        if (args[i] == t_void) { error_at(te->args[i]->loc, "`void` cannot be a type argument"); return t_error; }
        check_bounds(args[i], &d->tparams[i], d->module, te->args[i]->loc, xfmt("the type for `%s`", d->tparams[i].name));
    }
    return alias_of_args(d, args, te->nargs, te->loc);
}

// A type with a condition has its condition as a function, made for each set of type arguments.
static void cond_type_made(Type *t) {
    TypeDecl *d = t->cdecl;
    if (!d->cond_fn || type_has_param(t)) return;
    Func *f = func_instance(d->cond_fn, t->cargs, t->ncargs);
    f->cond_of = t;
    f->cname = xfmt("cond_%s_%s_%d", d->module->name, d->name, f->id);
    t->cond_fn = f;
}

// `type Index = int where value >= 0` gives the function `bool "type Index"(int value)`, whose
// body check_func makes from the condition.
static void prepare_aliases(Module *m) {
    for (int i = 0; i < m->ntypes; i++) {
        TypeDecl *d = m->types[i];
        if (d->kind != D_ALIAS || !d->cond) continue;
        d->cond_text = source_between(d->cond_start, d->cond_end);
        FuncDecl *f = xalloc(sizeof *f);
        f->name = intern(xfmt("type %s", d->name));
        f->loc = d->loc;
        f->tparams = d->tparams;
        f->ntparams = d->ntparams;
        f->listed = true;
        f->params = xalloc(sizeof(Param));
        f->params[0].name = intern("value");
        f->params[0].type = d->alias_of;
        f->params[0].loc = d->loc;
        f->nparams = 1;
        TypeExpr *r = xalloc(sizeof *r);
        r->kind = TE_NAME;
        r->tok = K_BOOL;
        r->loc = d->loc;
        f->ret = r;
        f->end_loc = d->cond_end;
        f->is_private = true;
        f->module = m;
        f->is_lib = m->is_lib;
        f->cond_of = d;
        f->start = d->start;
        f->sig_end = d->sig_end;
        d->cond_fn = f;
    }
}

// What a type with a condition must not hold: anything that can change while the value is
// not looking, since the condition is known to hold from the moment the value is made.
static const char *cond_base_bad(Type *t, int depth) {
    if (depth > 40) return NULL;
    switch (t->kind) {
    case TY_CLASS: return "a class";
    case TY_INTERFACE: return "an interface";
    case TY_FUNC: return "a function";
    case TY_STREAM: return "a stream";
    case TY_MUTEX: return "a `Mutex`";
    case TY_ATOMIC: return "an `Atomic`";
    case TY_TASK: return "a `Task`";
    case TY_CHANNEL: return "a `Channel`";
    case TY_PY: return "a Python value";
    case TY_FOREIGN: return "a foreign value";
    case TY_WEAK: return "a `weak` reference";
    case TY_LIST: case TY_SET: case TY_OPT: return cond_base_bad(t->elem, depth + 1);
    case TY_MAP: {
        const char *w = cond_base_bad(t->elem, depth + 1);
        return w ? w : cond_base_bad(t->val, depth + 1);
    }
    case TY_TUPLE:
        for (int i = 0; i < t->nargs; i++) { const char *w = cond_base_bad(t->args[i], depth + 1); if (w) return w; }
        return NULL;
    case TY_STRUCT: {
        TypeInfo *ti = type_info(t);
        for (int i = 0; i < ti->nfields; i++) { const char *w = cond_base_bad(ti->fields[i].type, depth + 1); if (w) return w; }
        return NULL;
    }
    case TY_ENUM: {
        TypeInfo *ti = type_info(t);
        for (int c = 0; c < ti->ncases; c++)
            for (int k = 0; k < ti->cases[c].nfields; k++) {
                if (ti->cases[c].fields[k].type == t) continue;
                const char *w = cond_base_bad(ti->cases[c].fields[k].type, depth + 1);
                if (w) return w;
            }
        return NULL;
    }
    default: return NULL;
    }
}

// A `type` declaration the programmer wrote is looked at even if nothing uses it.
static void alias_check(TypeDecl *d) {
    if (d->ntparams) {
        Type **ps = xalloc(sizeof(Type *) * (size_t)(d->ntparams + 1));
        for (int i = 0; i < d->ntparams; i++) ps[i] = type_param(d->tparams[i].name, d, i);
        alias_of_args(d, ps, d->ntparams, d->loc);
    } else alias_of_args(d, NULL, 0, d->loc);
}

// What the condition of a type reads must not change while a value of the type exists, and
// the condition must not need itself to be worked out. Each function it calls is looked at.
static VEC(Func *) cc_seen;
static Func *cc_root;
static bool cc_bad;
static void cc_stmts(CStmt **ss, int n);
static void cc_func(Func *f, Loc loc);
static void cc_expr(CExpr *e) {
    if (!e || cc_bad) return;
    switch (e->kind) {
    case CE_VAR:
        if (e->var->is_global) {
            CVar *g = e->var;
            const char *bad = !g->is_fixed ? "can be changed" : cond_base_bad(g->type, 0) ? "holds something that can be changed" : NULL;
            if (bad) {
                error_at(e->loc, "the condition of `%s` cannot read the global `%s`, which %s\nnote: a value keeps its type for as long as it exists, so what its condition says must not change",
                         cc_root->cond_of->cdecl->name, g->name, bad);
                cc_bad = true;
            }
        }
        break;
    case CE_CALL: case CE_CALL_VIRT:
        cc_func(e->fn, e->loc);
        if (e->kind == CE_CALL_VIRT)
            for (int i = 0; i < all_funcs.len; i++)
                if (all_funcs.data[i]->overridden == e->fn) cc_func(all_funcs.data[i], e->loc);
        break;
    case CE_CLOSURE: case CE_FUNCREF:
        cc_func(e->fn, e->loc);
        break;
    case CE_BLOCK:
        cc_stmts(e->stmts, e->nstmts);
        break;
    default: break;
    }
    cc_expr(e->a);
    cc_expr(e->b);
    cc_expr(e->c);
    for (int i = 0; i < e->nargs; i++) cc_expr(e->args[i]);
}
static void cc_stmts(CStmt **ss, int n) {
    for (int i = 0; i < n && !cc_bad; i++) {
        CStmt *s = ss[i];
        cc_expr(s->e);
        cc_expr(s->target);
        cc_expr(s->msg);
        cc_stmts(s->body, s->nbody);
        cc_stmts(s->els, s->nels);
        cc_stmts(s->step, s->nstep);
    }
}
static void cc_func(Func *f, Loc loc) {
    if (!f || cc_bad) return;
    if (f == cc_root) {
        error_at(loc, "the condition of `%s` needs itself to be worked out\nnote: every new `%s` is tested against this condition, so the condition cannot make one, or call a function that does",
                 cc_root->cond_of->cdecl->name, type_str(cc_root->cond_of));
        cc_bad = true;
        return;
    }
    for (int i = 0; i < cc_seen.len; i++) if (cc_seen.data[i] == f) return;
    vec_push(cc_seen, f);
    cc_stmts(f->body, f->nbody);
    cc_stmts(f->req, f->nreq);
}

static void check_conditions(void) {
    for (int i = 0; i < all_types.len; i++) {
        Type *t = all_types.data[i];
        if (!t->cdecl || type_has_param(t) || t->cdecl->alias_bad) continue;
        const char *bad = cond_base_bad(t->base, 0);
        if (bad) {
            TypeDecl *d = t->cdecl;
            error_at(d->alias_of->loc, "a type with a condition cannot hold %s, but `%s` is `%s`\nnote: a condition is known to hold for as long as the value exists, and %s can be changed from elsewhere\nhelp: put the condition in an `invariant` of a class, or in a `requires` where the value is used",
                     bad, type_str(t), type_str(t->base), bad);
            d->alias_bad = true;
        }
    }
    for (int i = 0; i < all_funcs.len; i++) {
        Func *f = all_funcs.data[i];
        if (!f->cond_of || f->state != 2 || f->cond_of->cdecl->alias_bad) continue;
        cc_root = f;
        cc_bad = false;
        cc_seen.len = 0;
        vec_push(cc_seen, f);
        cc_stmts(f->body, f->nbody);
    }
}

// An `or` type written where it needs parentheses (marked by the parser): said once, and
// the type is taken as meant.
static Type *misplaced_or(Module *m, TBind *tb, TypeExpr *te) {
    char how = te->or_misplaced;
    te->or_misplaced = 0;
    Type *t = resolve_type(m, tb, te);
    if (t->kind == TY_ERROR) return t;
    if (how == 'a')
        error_at(te->loc, "an `or` type that is a type argument is written in parentheses\nhelp: write `(%s)`", type_str(t));
    else if (how == 'p')
        error_at(te->args[0]->loc, "an `or` type that is the parameter of a function type is written in parentheses\nhelp: write `(%s)`", type_str(t));
    else {
        Type *a = t->args[0];
        error_at(te->loc, "`%s or %s or %s` would read as a choice of three, but `or` joins two types: a value and an error\n"
                 "help: write `%s`, whose error is a `%s`, or declare a datatype with a case for each",
                 type_str_side(a->args[0]), type_str_side(a->args[1]), type_str_side(t->args[1]), type_str(t), type_str(t->args[1]));
    }
    return t;
}

Type *resolve_type(Module *m, TBind *tb, TypeExpr *te) {
    if (te->or_misplaced) return misplaced_or(m, tb, te);
    switch (te->kind) {
    case TE_ARRAY: {
        Type *e = resolve_type(m, tb, te->elem);
        if (e == t_void) { error_at(te->loc, "an array cannot hold `void`"); return t_error; }
        int64_t n = te->size;
        if (te->size_name) {
            Expr name = { 0 };
            name.kind = E_IDENT;
            name.name = te->size_name;
            name.loc = te->size_loc;
            if (!const_int_expr(m, &name, &n, 0)) {
                Sym *s = mod_lookup(m, te->size_name);
                const char *why = !s || s->kind != SYM_GLOBAL ? "is not a global"
                                : !s->global->gdecl || !s->global->gdecl->is_fixed ? "is a global that can change"
                                : "does not have a whole number known when compiling as its value";
                error_at(te->size_loc, "the length of an array must be known when compiling, but `%s` %s\nhelp: write a whole number, or the name of a `fixed` global such as `fixed int size = 16;`", te->size_name, why);
                return t_error;
            }
        }
        if (e->kind == TY_ERROR) return e;
        if (n < 1) {
            error_at(te->size_loc, "an array has at least one element, but this length is %lld\nhelp: a list, `%s[]`, can be empty", (long long)n, type_str(e));
            return t_error;
        }
        Type *a = type_array(e, n);
        if (type_bytes(a) > ((int64_t)1 << 30)) {
            error_at(te->size_loc, "`%s` is too big for an array: it would take more than a gigabyte\nhelp: hold that many values in a list, `%s`", type_str(a), type_str(type_list(e)));
            return t_error;
        }
        return a;
    }
    case TE_LIST: {
        Type *e = resolve_type(m, tb, te->elem);
        if (e == t_void) { error_at(te->loc, "a list cannot hold `void`"); return t_error; }
        return e->kind == TY_ERROR ? e : type_list(e);
    }
    case TE_OPT: {
        Type *e = resolve_type(m, tb, te->elem);
        if (e == t_void) { error_at(te->loc, "`void?` is not a type"); return t_error; }
        return type_opt(e);
    }
    case TE_TUPLE: {
        Type *parts[64];
        int n = te->nargs < 64 ? te->nargs : 64;
        for (int i = 0; i < n; i++) {
            parts[i] = resolve_type(m, tb, te->args[i]);
            if (parts[i] == t_void) { error_at(te->args[i]->loc, "a tuple cannot hold `void`"); return t_error; }
            if (parts[i]->kind == TY_ERROR) return t_error;
        }
        if (type_bytes(type_tuple(parts, n)) > ((int64_t)1 << 30)) {
            error_at(te->loc, "this tuple is too big: it would take more than a gigabyte");
            return t_error;
        }
        return type_tuple(parts, n);
    }
    case TE_FUNC: {
        Type *parts[64];
        int n = te->nargs < 64 ? te->nargs : 64;
        for (int i = 0; i < n; i++) {
            parts[i] = resolve_type(m, tb, te->args[i]);
            if (parts[i] == t_void) { error_at(te->args[i]->loc, "a parameter cannot be `void`"); return t_error; }
            if (parts[i]->kind == TY_ERROR) return t_error;
        }
        Type *r = resolve_type(m, tb, te->ret);
        if (r->kind == TY_ERROR) return r;
        return type_func(parts, n, r);
    }
    case TE_NAME:
        break;
    }
    switch (te->tok) {
    case 0: break;
    case K_INT: case K_I64: return t_int;
    case K_FLOAT: case K_F64: return t_float;
    case K_BOOL: return t_bool;
    case K_BYTE: case K_U8: return t_byte;
    case K_CHAR: return t_char;
    case K_STRING: return t_string;
    case K_VOID: return t_void;
    case K_I8: return t_i8;
    case K_I16: return t_i16;
    case K_I32: return t_i32;
    case K_U16: return t_u16;
    case K_U32: return t_u32;
    case K_U64: return t_u64;
    case K_F32: return t_f32;
    case K_MAP: case K_SET: {
        Type *k = resolve_type(m, tb, te->args[0]);
        if (k->kind == TY_ERROR) return k;
        if (!type_is_hashable(k)) {
            error_at(te->args[0]->loc, "`%s` cannot be a %s\nnote: only numbers, bool, char, string and tuples, structs or datatypes made of those can",
                     type_str(k), te->tok == K_MAP ? "map key" : "set element");
            return t_error;
        }
        if (te->tok == K_SET) return type_set(k);
        Type *v = resolve_type(m, tb, te->args[1]);
        if (v == t_void) { error_at(te->args[1]->loc, "a map cannot hold `void`"); return t_error; }
        return v->kind == TY_ERROR ? v : type_map(k, v);
    }
    case K_STREAM: {
        Type *e = resolve_type(m, tb, te->args[0]);
        return e->kind == TY_ERROR ? e : type_stream(e);
    }
    default:
        error_at(te->loc, "`%s` is not available yet in this version of the compiler", tok_name((Tok)te->tok));
        return t_error;
    }
    if (!te->qual && !te->is_or) {
        for (TBind *b = tb; b; b = b->next) {
            if (b->name == te->name) {
                if (te->nargs) error_at(te->loc, "the type placeholder `%s` does not take type arguments", te->name);
                return b->type;
            }
        }
    }
    Sym *s;
    if (te->is_or) {
        s = prelude ? mod_lookup_own(prelude, te->name) : NULL;
    } else if (te->qual) {
        Sym *ms = mod_lookup(m, te->qual);
        if (!ms || ms->kind != SYM_MODULE) { error_at(te->loc, "`%s` is not an imported module", te->qual); return t_error; }
        s = mod_lookup_own(ms->module, te->name);
        if (s && (s->imported || s->kind == SYM_MODULE)) s = NULL;
        if (s && s->is_private) { error_at(te->loc, "`%s` is private to the module `%s`", te->name, te->qual); return t_error; }
    } else {
        s = mod_lookup(m, te->name);
        if (s && s->kind == SYM_TYPE && s->type == result_decl) s = NULL;
    }
    if (!s && !te->qual && te->name == intern("Result") && result_decl) {
        // the earlier spelling, `Result[int, string]`: said, and taken as meant
        Type *meant = t_error;
        if (te->nargs == 2) {
            Type *a = resolve_type(m, tb, te->args[0]);
            Type *b = a->kind == TY_ERROR ? a : resolve_type(m, tb, te->args[1]);
            if (b->kind == TY_ERROR) return t_error;
            Type *ab[2] = { a, b };
            if (a != t_void && b != t_void) meant = type_nominal(result_decl, ab, 2);
        }
        error_at(te->loc, "there is no type named `Result`: a value or an error is written `T or E`\nhelp: write `%s`",
                 meant->kind == TY_ERROR ? "int or string" : type_str(meant));
        return meant;
    }
    if (!s && !te->qual && strcmp(te->name, "Py") == 0) {
        if (te->nargs) { error_at(te->loc, "`Py` does not take type arguments"); return t_error; }
        program_uses_python = true;
        return t_py;
    }
    if (!s && !te->qual && (strcmp(te->name, "Mutex") == 0 || strcmp(te->name, "Atomic") == 0)) {
        bool is_mutex = te->name[0] == 'M';
        if (te->nargs != 1) { error_at(te->loc, "`%s` needs one type argument, as in `%s`", te->name, is_mutex ? "Mutex[int[]]" : "Atomic[int]"); return t_error; }
        Type *e = resolve_type(m, tb, te->args[0]);
        if (e->kind == TY_ERROR) return e;
        if (e == t_void) { error_at(te->args[0]->loc, "`void` cannot be a type argument"); return t_error; }
        if (!is_mutex && e != t_int) { error_at(te->args[0]->loc, "an `Atomic` holds an `int`"); return t_error; }
        program_uses_threads = true;
        return is_mutex ? type_mutex(e) : type_atomic(e);
    }
    if (!s && !te->qual && (strcmp(te->name, "Task") == 0 || strcmp(te->name, "Channel") == 0)) {
        bool is_task = te->name[0] == 'T';
        if (te->nargs != 1) { error_at(te->loc, "`%s` needs one type argument, as in `%s`", te->name, is_task ? "Task[int]" : "Channel[string]"); return t_error; }
        Type *e = resolve_type(m, tb, te->args[0]);
        if (e->kind == TY_ERROR) return e;
        if (e == t_void && !is_task) { error_at(te->args[0]->loc, "`void` cannot be a type argument"); return t_error; }
        if (!type_sendable(e, te->args[0]->loc, is_task ? "a `Task` cannot bring back" : "a `Channel` cannot carry")) return t_error;
        program_uses_threads = true;
        return is_task ? type_task(e) : type_channel(e);
    }
    if (!s || s->kind != SYM_TYPE) {
        TypeDecl *ed;
        int idx;
        if (!te->qual && find_case(m, te->name, NULL, NULL, &ed, &idx, te->loc, true)) {
            error_at(te->loc, "`%s` is a case of the datatype `%s`, not a type", te->name, ed->name);
            return t_error;
        }
        near_start(te->name);
        near_syms(m, 2, false);
        for (TBind *b = tb; b; b = b->next) near_try(b->name);
        error_at(te->loc, "there is no type named `%s`%s", te->name, near_help());
        return t_error;
    }
    TypeDecl *d = s->type;
    if (d->kind == D_ALIAS) return resolve_alias(d, m, tb, te);
    if (d->kind == D_FOREIGN) {
        if (te->nargs) { error_at(te->loc, "`%s` does not take type arguments", d->name); return t_error; }
        return type_foreign(d);
    }
    if (te->nargs != d->ntparams) {
        if (d->ntparams == 0) error_at(te->loc, "`%s` does not take type arguments", d->name);
        else error_at(te->loc, "`%s` needs %d type argument%s, as in `%s[...]`", d->name, d->ntparams, d->ntparams == 1 ? "" : "s", d->name);
        return t_error;
    }
    Type *args[64];
    for (int i = 0; i < te->nargs && i < 64; i++) {
        args[i] = resolve_type(m, tb, te->args[i]);
        if (args[i]->kind == TY_ERROR) return t_error;
        if (args[i] == t_void) { error_at(te->args[i]->loc, te->is_or ? "`void` cannot be a side of `or`" : "`void` cannot be a type argument"); return t_error; }
        check_bounds(args[i], &d->tparams[i], d->module, te->args[i]->loc, xfmt("the type for `%s`", d->tparams[i].name));
    }
    return type_nominal(d, args, te->nargs);
}

TBind *type_tbinds(Type *t, TBind *next) {
    if (!t || !t->decl) return next;
    for (int i = t->decl->ntparams - 1; i >= 0; i--) {
        TBind *b = xalloc(sizeof *b);
        b->name = t->decl->tparams[i].name;
        b->type = t->args[i];
        b->next = next;
        next = b;
    }
    return next;
}

TBind *func_tbinds(Func *f) {
    TBind *tb = NULL;
    if (f->is_lambda && f->outer) return func_tbinds(f->outer);
    if (f->owner) tb = type_tbinds(f->from_iface ? f->from_iface : f->owner, NULL);
    if (f->decl) {
        for (int i = f->decl->ntparams - 1; i >= 0; i--) {
            TBind *b = xalloc(sizeof *b);
            b->name = f->decl->tparams[i].name;
            b->type = f->targs[i];
            b->next = tb;
            tb = b;
        }
    }
    return tb;
}

Type *nominal_template(TypeDecl *d, Type ***params) {
    Type **ps = xalloc(sizeof(Type *) * (size_t)(d->ntparams + 1));
    for (int i = 0; i < d->ntparams; i++) ps[i] = type_param(d->tparams[i].name, d, i);
    if (params) *params = ps;
    return type_nominal(d, ps, d->ntparams);
}

void func_template(FuncDecl *d, Type *owner, Type ***tparams, Type ***params, Type **ret) {
    Type **tps = xalloc(sizeof(Type *) * (size_t)(d->ntparams + 1));
    TBind *tb = type_tbinds(owner, NULL);
    for (int i = d->ntparams - 1; i >= 0; i--) {
        tps[i] = type_param(d->tparams[i].name, d, i);
        TBind *b = xalloc(sizeof *b);
        b->name = d->tparams[i].name;
        b->type = tps[i];
        b->next = tb;
        tb = b;
    }
    Type **ps = xalloc(sizeof(Type *) * (size_t)(d->nparams + 1));
    for (int i = 0; i < d->nparams; i++) ps[i] = resolve_type(d->module, tb, d->params[i].type);
    *tparams = tps;
    *params = ps;
    *ret = d->is_ctor ? owner : resolve_type(d->module, tb, d->ret);
}

// ---------------------------------------------------------------- functions

static CVar *make_param(Func *f, Param *p, Type *type) {
    CVar *v = xalloc(sizeof *v);
    v->name = p->name;
    v->type = type;
    v->id = next_id();
    v->loc = p->loc;
    v->fn = f;
    v->is_param = true;
    v->is_ref = p->is_ref;
    v->is_fixed = !p->is_ref;
    v->has_init = true;
    v->used = true;
    v->da = -1;
    v->cname = xfmt("v_%s", p->name);
    if (type == t_void) error_at(p->loc, "a parameter cannot be `void`");
    return v;
}

static void fill_signature(Func *f) {
    FuncDecl *d = f->decl;
    TBind *tb = func_tbinds(f);
    f->nparams = d->nparams;
    f->params = xalloc(sizeof(CVar *) * (size_t)(d->nparams + 1));
    Type **pts = xalloc(sizeof(Type *) * (size_t)(d->nparams + 1));
    for (int i = 0; i < d->nparams; i++) {
        pts[i] = resolve_type(d->module, tb, d->params[i].type);
        f->params[i] = make_param(f, &d->params[i], pts[i]);
        for (int k = 0; k < i; k++)
            if (d->params[k].name == d->params[i].name)
                error_at(d->params[i].loc, "two parameters are both named `%s`", d->params[i].name);
        if (d->params[i].def && i + 1 < d->nparams && !d->params[i + 1].def)
            error_at(d->params[i].loc, "parameters with default values must come last");
    }
    f->ret = d->is_ctor ? f->owner : resolve_type(d->module, tb, d->ret);
    f->ftype = type_func(pts, d->nparams, f->ret);
}

static bool same_targs(Func *f, Type **targs, int n) {
    if (f->ntargs != n) return false;
    for (int i = 0; i < n; i++) if (f->targs[i] != targs[i]) return false;
    return true;
}

static Func *new_func_obj(FuncDecl *d, Type *owner, Type **targs, int n) {
    Func *f = xalloc(sizeof *f);
    f->decl = d;
    f->name = d->name;
    f->owner = owner;
    f->module = d->module;
    f->id = next_id();
    f->slot = -1;
    f->ntargs = n;
    f->targs = xalloc(sizeof(Type *) * (size_t)(n + 1));
    for (int i = 0; i < n; i++) f->targs[i] = targs[i];
    f->next_inst = d->insts;
    d->insts = f;
    return f;
}

Func *func_instance(FuncDecl *d, Type **targs, int n) {
    for (Func *f = d->insts; f; f = f->next_inst)
        if (!f->owner && same_targs(f, targs, n)) return f;
    Func *f = new_func_obj(d, NULL, targs, n);
    f->cname = n ? xfmt("f_%s_%s_%d", d->module->name, d->name, f->id) : xfmt("f_%s_%s", d->module->name, d->name);
    if (d->foreign) f->cname = xfmt("x_%s_%s%s%s", d->module->name, d->recv_type ? d->recv_type : "", d->recv_type ? "_" : "", d->name);
    if (d->is_test) f->cname = xfmt("t_%s_%d", d->module->name, f->id);
    fill_signature(f);
    vec_push(all_funcs, f);
    vec_push(worklist, f);
    return f;
}

Func *method_instance(Type *owner, FuncDecl *d, Type **targs, int n) {
    for (Func *f = d->insts; f; f = f->next_inst)
        if (f->owner == owner && same_targs(f, targs, n)) return f;
    Func *f = new_func_obj(d, owner, targs, n);
    f->is_method = true;
    f->is_ctor = d->is_ctor;
    f->cname = xfmt("m_%s_%s_%d", owner->decl->name, d->is_ctor ? "new" : d->name, f->id);
    CVar *tv = xalloc(sizeof *tv);
    tv->name = intern("this");
    tv->type = owner;
    tv->id = next_id();
    tv->loc = d->loc;
    tv->fn = f;
    tv->is_this = true;
    tv->is_param = !d->is_ctor;
    tv->is_ref = owner->kind == TY_STRUCT;
    tv->has_init = true;
    tv->used = true;
    tv->da = -1;
    tv->cname = "v_this";
    f->this_var = tv;
    if (d->owner && d->owner->kind == D_INTERFACE && owner->decl != d->owner) {
        TypeInfo *ti = type_info(owner);
        for (int i = 0; i < ti->nifaces; i++) if (ti->ifaces[i]->decl == d->owner) f->from_iface = ti->ifaces[i];
    }
    fill_signature(f);
    vec_push(all_funcs, f);
    vec_push(worklist, f);
    return f;
}

Func *new_lambda_func(FnCtx *ctx, Expr *lam) {
    Func *f = xalloc(sizeof *f);
    f->lambda = lam;
    f->name = "lambda";
    f->module = ctx->mod;
    f->id = next_id();
    f->slot = -1;
    f->is_lambda = true;
    f->outer = ctx->fn;
    f->owner = NULL;
    f->cname = xfmt("lam_%d", f->id);
    f->state = 2;
    return f;
}

// A function declared in a block. It is a lambda with a name: it gets copies of the
// variables it uses from around it, and is called through its value.
Func *new_nested_func(FnCtx *ctx, FuncDecl *d) {
    Func *f = xalloc(sizeof *f);
    f->decl = d;
    f->name = d->name;
    f->module = ctx->mod;
    f->id = next_id();
    f->slot = -1;
    f->is_lambda = true;
    f->outer = ctx->fn;
    f->cname = xfmt("nest_%s_%d", d->name, f->id);
    f->unknown_callers = true;      // it is called through its value, where the prover does not follow
    fill_signature(f);
    return f;
}

void ensure_checked(Func *f) {
    if (f->state == 0) check_func(f);
}

// ---------------------------------------------------------------- declared types

Method *find_method(Type *t, const char *name) {
    if (t->kind != TY_STRUCT && t->kind != TY_CLASS && t->kind != TY_INTERFACE && t->kind != TY_ENUM) return NULL;
    TypeInfo *ti = type_info(t);
    for (int i = 0; i < ti->nmethods; i++) if (ti->methods[i].name == name) return &ti->methods[i];
    return NULL;
}

Field *find_field(Type *t, const char *name, int *index) {
    if (t->kind != TY_STRUCT && t->kind != TY_CLASS) return NULL;
    TypeInfo *ti = type_info(t);
    for (int i = 0; i < ti->nfields; i++) {
        if (ti->fields[i].name == name) {
            if (index) *index = i;
            return &ti->fields[i];
        }
    }
    return NULL;
}

static void resolve_fields(Type *t, TypeInfo *ti, Field *inherited, int ninherited) {
    TypeDecl *d = t->decl;
    TBind *tb = type_tbinds(t, NULL);
    ti->fields = xalloc(sizeof(Field) * (size_t)(ninherited + d->nfields + 1));
    for (int i = 0; i < ninherited; i++) ti->fields[i] = inherited[i];
    ti->nfields = ninherited;
    for (int i = 0; i < d->nfields; i++) {
        FieldDecl *fd = &d->fields[i];
        for (int k = 0; k < ti->nfields; k++)
            if (ti->fields[k].name == fd->name)
                error_at(fd->loc, "`%s` already has a field named `%s`", d->name, fd->name);
        Field f = { fd->name, resolve_type(d->module, tb, fd->type), fd, t, fd->is_fixed, fd->is_private, fd->is_weak };
        if (f.type == t_void) { error_at(fd->loc, "a field cannot be `void`"); f.type = t_error; }
        if (fd->is_weak && f.type->kind != TY_ERROR) {
            if (d->kind != D_CLASS) error_at(fd->loc, "only a class can have `weak` fields");
            else if (f.type->kind != TY_OPT || f.type->elem->kind != TY_CLASS)
                error_at(fd->loc, "the type of a `weak` field must be `SomeClass?`, not `%s`\nnote: a `weak` field refers to a class instance that may be gone, and reads as `none` once it is", type_str(f.type));
            else {
                // stored as a cell that is emptied when the object is released; reading it gives the declared C?
                f.type = type_weak(f.type->elem);
                program_uses_weak = true;
            }
        }
        ti->fields[ti->nfields++] = f;
    }
}

static void check_method_names(Type *t, TypeInfo *ti) {
    TypeDecl *d = t->decl;
    for (int i = 0; i < d->nmethods; i++) {
        FuncDecl *m = d->methods[i];
        for (int k = 0; k < i; k++)
            if (d->methods[k]->name == m->name) error_at(m->loc, "`%s` already has a method named `%s`", d->name, m->name);
        for (int k = 0; k < ti->nfields; k++)
            if (ti->fields[k].name == m->name) error_at(m->loc, "`%s` has both a field and a method named `%s`", d->name, m->name);
    }
}

static bool sig_matches(Func *a, Func *b) {
    if (a->nparams != b->nparams || a->ret != b->ret) return false;
    for (int i = 0; i < a->nparams; i++)
        if (a->params[i]->type != b->params[i]->type || a->params[i]->is_ref != b->params[i]->is_ref) return false;
    return true;
}

static void check_value_cycle(Type *root, Type *t, int depth) {
    if (depth > 40) return;
    t = type_strip(t);
    if (t->kind == TY_STRUCT) {
        TypeInfo *ti = type_info(t);
        for (int i = 0; i < ti->nfields; i++) {
            Type *ft = type_strip(ti->fields[i].type);
            if (ft == root) {
                error_at(root->decl->loc, "the struct `%s` contains itself directly, which would need endless space\nhelp: hold it in a list, or make it a class", root->decl->name);
                ti->fields[i].type = t_error;
                return;
            }
            check_value_cycle(root, ft, depth + 1);
        }
    } else if (t->kind == TY_TUPLE) {
        for (int i = 0; i < t->nargs; i++) {
            if (type_strip(t->args[i]) == root) {
                error_at(root->decl->loc, "the struct `%s` contains itself directly, which would need endless space", root->decl->name);
                return;
            }
            check_value_cycle(root, t->args[i], depth + 1);
        }
    } else if (t->kind == TY_ARRAY) {
        if (t->elem == root) {
            error_at(root->decl->loc, "the struct `%s` contains an array of itself, which would need endless space\nhelp: hold it in a list, or make it a class", root->decl->name);
            return;
        }
        check_value_cycle(root, t->elem, depth + 1);
    } else if (t->kind == TY_OPT && !type_opt_is_pointer(t)) {
        if (type_strip(t->elem) == root) {
            error_at(root->decl->loc, "the struct `%s` contains `%s?` directly, which would need endless space\nhelp: hold it in a list, or make it a class", root->decl->name, root->decl->name);
            return;
        }
        check_value_cycle(root, t->elem, depth + 1);
    }
}

static void check_iface_conformance(Type *t, TypeInfo *ti) {
    for (int i = 0; i < ti->nifaces; i++) {
        Type *it = ti->ifaces[i];
        TypeInfo *ii = type_info(it);
        TBind *tb = type_tbinds(it, NULL);
        for (int k = 0; k < ii->nmethods; k++) {
            FuncDecl *sig = ii->methods[k].decl;
            Method *m = find_method(t, sig->name);
            if (!m || !m->impl) {
                error_at(t->decl->loc, "`%s` says it provides `%s` but has no method `%s`", t->decl->name, type_str(it), sig->name);
                note_at(sig->loc, "the interface lists `%s` here", sig->name);
                continue;
            }
            bool ok = m->impl->nparams == sig->nparams && m->impl->ret == resolve_type(sig->module, tb, sig->ret);
            for (int a = 0; ok && a < sig->nparams; a++)
                if (m->impl->params[a]->type != resolve_type(sig->module, tb, sig->params[a].type) ||
                    m->impl->params[a]->is_ref != sig->params[a].is_ref) ok = false;
            if (!ok) {
                error_at(m->decl->loc, "the method `%s` does not match the one listed in the interface `%s`\nhelp: it must take the same parameters and return the same type", sig->name, type_str(it));
                note_at(sig->loc, "the interface lists it here");
            }
        }
    }
}

// Room for the methods of a type: its own, the ones it inherits and the ones its interfaces may give it.
static Method *method_room(TypeInfo *ti, int n) {
    for (int i = 0; i < ti->nifaces; i++) n += type_info(ti->ifaces[i])->nmethods;
    return xalloc(sizeof(Method) * (size_t)(n + 1));
}

// A method with a body in an interface is given to each type that lists the interface and
// does not have a method of that name (of its own or inherited). In a class it takes a place
// in the method table, so that a subclass can override it.
static void add_given_methods(Type *t, TypeInfo *ti, bool in_table) {
    for (int i = 0; i < ti->nifaces; i++) {
        TypeInfo *ii = type_info(ti->ifaces[i]);
        for (int k = 0; k < ii->nmethods; k++) {
            FuncDecl *g = ii->methods[k].decl;
            if (g->is_sig) continue;
            Method *have = NULL;
            for (int j = 0; j < ti->nmethods; j++) if (ti->methods[j].name == g->name) have = &ti->methods[j];
            if (have && have->decl != g && have->decl->owner && have->decl->owner->kind == D_INTERFACE && !have->decl->is_sig) {
                error_at(t->decl->loc, "`%s` is given a method `%s` by both `%s` and `%s`\nhelp: write `%s` in `%s`",
                         t->decl->name, g->name, have->decl->owner->name, g->owner->name, g->name, t->decl->name);
                note_at(g->loc, "`%s` gives it here", g->owner->name);
            }
            if (have || find_field(t, g->name, NULL)) continue;
            ti->methods[ti->nmethods++] = (Method){ g->name, g, t, in_table ? ti->nvtable++ : -1, NULL };
        }
    }
}

TypeInfo *type_info(Type *t) {
    if (t->cdecl) return t->info = type_info(t->base);     // a condition changes nothing about the members
    if (!t->info) t->info = xalloc(sizeof(TypeInfo));
    TypeInfo *ti = t->info;
    if (ti->state != 0 || !t->decl) return ti;
    ti->state = 1;
    TypeDecl *d = t->decl;
    TBind *tb = type_tbinds(t, NULL);
    bool concrete = !type_has_param(t);
    if (type_is_user(t)) list_builtins(d, ti);
    switch (t->kind) {
    case TY_ENUM: {
        ti->ncases = d->ncases;
        ti->cases = xalloc(sizeof(Case) * (size_t)(d->ncases + 1));
        for (int i = 0; i < d->ncases; i++) {
            CaseDecl *cd = &d->cases[i];
            for (int k = 0; k < i; k++)
                if (d->cases[k].name == cd->name) error_at(cd->loc, "the datatype `%s` already has a case named `%s`", d->name, cd->name);
            Case c = { cd->name, i, xalloc(sizeof(Field) * (size_t)(cd->nfields + 1)), cd->nfields, cd };
            for (int k = 0; k < cd->nfields; k++) {
                Type *ft = resolve_type(d->module, tb, cd->fields[k].type);
                if (ft == t_void) { error_at(cd->fields[k].loc, "a case cannot carry `void`"); ft = t_error; }
                c.fields[k] = (Field){ cd->fields[k].name, ft, &cd->fields[k], t, true, false, false };
            }
            if (cd->nfields) ti->has_payload = true;
            ti->cases[i] = c;
        }
        // interfaces and methods, as for a struct
        VEC(Type *) ifs = {0};
        for (int i = 0; i < d->nsupers; i++) {
            if (builtin_super(d, d->supers[i]) >= 0) continue;
            Type *s = resolve_type(d->module, tb, d->supers[i]);
            if (s->kind == TY_ERROR) continue;
            if (s->kind != TY_INTERFACE) { error_at(d->supers[i]->loc, "a datatype can only list interfaces after `:`; `%s` is not one", type_str(s)); continue; }
            vec_push(ifs, s);
        }
        ti->ifaces = ifs.data;
        ti->nifaces = ifs.len;
        ti->nmethods = d->nmethods;
        ti->methods = method_room(ti, d->nmethods);
        for (int i = 0; i < d->nmethods; i++) ti->methods[i] = (Method){ d->methods[i]->name, d->methods[i], t, -1, NULL };
        check_method_names(t, ti);
        add_given_methods(t, ti, false);
        ti->state = 2;
        if (concrete) {
            for (int i = 0; i < ti->nmethods; i++)
                if (ti->methods[i].decl->ntparams == 0) ti->methods[i].impl = method_instance(t, ti->methods[i].decl, NULL, 0);
            check_iface_conformance(t, ti);
            check_builtin_conformance(t, ti);
        }
        break;
    }
    case TY_INTERFACE: {
        ti->nmethods = d->nmethods;
        ti->methods = xalloc(sizeof(Method) * (size_t)(d->nmethods + 1));
        for (int i = 0; i < d->nmethods; i++) {
            ti->methods[i] = (Method){ d->methods[i]->name, d->methods[i], t, i, NULL };
            if (d->methods[i]->ntparams) error_at(d->methods[i]->loc, "a method listed in an interface cannot have its own type placeholders");
        }
        check_method_names(t, ti);
        for (int i = 0; i < d->nsupers; i++)
            if (builtin_super(d, d->supers[i]) >= 0)
                error_at(d->supers[i]->loc, "an interface cannot list `%s`\nnote: a built-in interface is listed by the struct, class or datatype that has its method", d->supers[i]->name);
        ti->state = 2;
        break;
    }
    case TY_STRUCT: {
        resolve_fields(t, ti, NULL, 0);
        VEC(Type *) ifs = {0};
        for (int i = 0; i < d->nsupers; i++) {
            if (builtin_super(d, d->supers[i]) >= 0) continue;
            Type *s = resolve_type(d->module, tb, d->supers[i]);
            if (s->kind == TY_ERROR) continue;
            if (s->kind != TY_INTERFACE) { error_at(d->supers[i]->loc, "a struct can only list interfaces after `:`; `%s` is not one", type_str(s)); continue; }
            vec_push(ifs, s);
        }
        ti->ifaces = ifs.data;
        ti->nifaces = ifs.len;
        ti->nmethods = d->nmethods;
        ti->methods = method_room(ti, d->nmethods);
        for (int i = 0; i < d->nmethods; i++) ti->methods[i] = (Method){ d->methods[i]->name, d->methods[i], t, -1, NULL };
        check_method_names(t, ti);
        add_given_methods(t, ti, false);
        ti->state = 2;
        if (concrete) {
            check_value_cycle(t, t, 0);
            for (int i = 0; i < ti->nmethods; i++)
                if (ti->methods[i].decl->ntparams == 0) ti->methods[i].impl = method_instance(t, ti->methods[i].decl, NULL, 0);
            check_iface_conformance(t, ti);
            check_builtin_conformance(t, ti);
        }
        break;
    }
    case TY_CLASS: {
        Type *parent = NULL;
        VEC(Type *) ifs = {0};
        for (int i = 0; i < d->nsupers; i++) {
            if (builtin_super(d, d->supers[i]) >= 0) continue;
            Type *s = resolve_type(d->module, tb, d->supers[i]);
            if (s->kind == TY_ERROR) continue;
            if (s->kind == TY_CLASS) {
                if (i != 0) { error_at(d->supers[i]->loc, "a class has at most one parent class, and it is listed first"); continue; }
                if (s == t) { error_at(d->supers[i]->loc, "a class cannot be its own parent"); continue; }
                parent = s;
            } else if (s->kind == TY_INTERFACE) vec_push(ifs, s);
            else error_at(d->supers[i]->loc, "`%s` is neither a class nor an interface", type_str(s));
        }
        TypeInfo *pi = NULL;
        if (parent) {
            pi = type_info(parent);
            if (pi->state == 1) {
                error_at(d->loc, "the class `%s` is its own ancestor", d->name);
                parent = NULL;
                pi = NULL;
            }
        }
        ti->parent = parent;
        if (pi) ti->builtins |= pi->builtins;
        resolve_fields(t, ti, pi ? pi->fields : NULL, pi ? pi->nfields : 0);
        VEC(Type *) all_ifs = {0};
        if (pi) for (int i = 0; i < pi->nifaces; i++) vec_push(all_ifs, pi->ifaces[i]);
        for (int i = 0; i < ifs.len; i++) vec_push(all_ifs, ifs.data[i]);
        ti->ifaces = all_ifs.data;
        ti->nifaces = all_ifs.len;
        int ninh = pi ? pi->nmethods : 0;
        ti->methods = method_room(ti, ninh + d->nmethods);
        for (int i = 0; i < ninh; i++) ti->methods[i] = pi->methods[i];
        ti->nmethods = ninh;
        ti->nvtable = pi ? pi->nvtable : 0;
        check_method_names(t, ti);
        for (int i = 0; i < d->nmethods; i++) {
            FuncDecl *m = d->methods[i];
            int found = -1;
            for (int k = 0; k < ninh; k++) if (ti->methods[k].name == m->name) found = k;
            if (found >= 0) {
                if (!m->is_override) {
                    error_at(m->loc, "`%s` replaces a method inherited from `%s`\nhelp: if that is meant, mark it `override`; if not, give it another name", m->name, type_str(ti->methods[found].owner));
                    note_at(ti->methods[found].decl->loc, "the inherited method is declared here");
                }
                if (ti->methods[found].slot < 0)
                    error_at(m->loc, "the inherited method `%s` is private or generic and cannot be replaced", m->name);
                ti->methods[found].decl = m;
                ti->methods[found].owner = t;
                ti->methods[found].impl = NULL;
            } else {
                if (m->is_override) {
                    near_start(m->name);
                    for (int k = 0; k < ninh; k++) near_try(ti->methods[k].name);
                    error_at(m->loc, "`%s` is marked `override` but no parent class has a method with that name%s", m->name, near_help());
                }
                int slot = (m->ntparams == 0 && !m->is_private) ? ti->nvtable++ : -1;
                ti->methods[ti->nmethods++] = (Method){ m->name, m, t, slot, NULL };
            }
        }
        add_given_methods(t, ti, true);
        ti->state = 2;
        if (parent) {
            VEC(Type *) subs = {0};
            for (int i = 0; i < pi->nsubclasses; i++) vec_push(subs, pi->subclasses[i]);
            vec_push(subs, t);
            pi->subclasses = subs.data;
            pi->nsubclasses = subs.len;
        }
        if (concrete) {
            ti->vtable = xalloc(sizeof(Func *) * (size_t)(ti->nvtable + 1));
            if (pi) for (int i = 0; i < pi->nvtable; i++) ti->vtable[i] = pi->vtable[i];
            for (int i = 0; i < ti->nmethods; i++) {
                Method *m = &ti->methods[i];
                if (m->owner != t || m->decl->ntparams) continue;
                m->impl = method_instance(t, m->decl, NULL, 0);
                if (m->slot >= 0) {
                    Func *base = (pi && m->slot < pi->nvtable) ? pi->vtable[m->slot] : NULL;
                    if (base) {
                        m->impl->overridden = base;
                        for (Func *b = base; b; b = b->overridden) b->has_overrides = true;
                        if (!sig_matches(m->impl, base)) {
                            error_at(m->decl->loc, "`%s` must take the same parameters and return the same type as the method it overrides", m->name);
                            if (base->decl) note_at(base->decl->loc, "the method it overrides is declared here");
                        }
                    }
                    ti->vtable[m->slot] = m->impl;
                    m->impl->slot = m->slot;
                    m->impl->is_virtual = true;
                }
            }
            ti->nctors = d->nctors;
            ti->ctors = xalloc(sizeof(Func *) * (size_t)(d->nctors + 1));
            for (int i = 0; i < d->nctors; i++) ti->ctors[i] = method_instance(t, d->ctors[i], NULL, 0);
            if (d->nctors > 1) error_at(d->ctors[1]->loc, "a class can have only one constructor (there is no overloading)");
            check_iface_conformance(t, ti);
            check_builtin_conformance(t, ti);
        }
        break;
    }
    default:
        ti->state = 2;
        break;
    }
    if ((t->kind == TY_STRUCT || t->kind == TY_CLASS) && concrete) {
        // (the code generators count places inside a value in 32 bits)
        int64_t total = 0;
        for (int i = 0; i < ti->nfields; i++) if (__builtin_add_overflow(total, type_bytes(ti->fields[i].type), &total)) total = INT64_MAX;
        if (total > ((int64_t)1 << 30))
            error_at(d->loc, "`%s` is too big: its fields would take more than a gigabyte\nhelp: hold the big part in a list", type_str(t));
    }
    return ti;
}

bool type_is_boxed_enum(Type *t) {
    return t->kind == TY_ENUM && type_info(t)->has_payload;
}

bool type_opt_is_pointer(Type *t) {
    if (t->kind != TY_OPT) return false;
    Type *e = t->elem;
    switch (e->kind) {
    case TY_STRING: case TY_LIST: case TY_MAP: case TY_SET: case TY_FUNC: case TY_STREAM: case TY_CLASS:
    case TY_MUTEX: case TY_ATOMIC: case TY_PY: case TY_TASK: case TY_CHANNEL:
        return true;
    case TY_ENUM:
        return type_is_boxed_enum(e);
    default:
        return false;
    }
}

// The public enums of a module that have a case `name`: how many, and the first.
static int module_cases(Module *mod, const char *name, TypeDecl **found, int *fidx) {
    int count = 0;
    ModScope *sc = mod->scope;
    for (int k = 0; k < sc->syms.len; k++) {
        Sym *e = &sc->syms.data[k];
        if (e->kind != SYM_TYPE || e->type->kind != D_ENUM || e->is_private || e->imported) continue;
        for (int i = 0; i < e->type->ncases; i++)
            if (e->type->cases[i].name == name && count++ == 0) { *found = e->type; *fidx = i; }
    }
    return count;
}

// How a case of `d` is written in the module `m`: `Enum.Case` when the enum is known there by its
// name, else `module.Enum.Case` through an import of its module.
static const char *case_written(Module *m, TypeDecl *d, const char *name) {
    if (d == result_decl) return xfmt("`%s`", name);       // `Ok` and `Err` have no name before them
    Sym *s = mod_lookup(m, d->name);
    if (s && s->kind == SYM_TYPE && s->type == d) return xfmt("`%s.%s`", d->name, name);
    ModScope *sc = m->scope;
    for (int k = 0; k < sc->syms.len; k++) {
        Sym *e = &sc->syms.data[k];
        if (e->kind == SYM_MODULE && e->module == d->module) return xfmt("`%s.%s.%s`", e->name, d->name, name);
    }
    return xfmt("`%s.%s`", d->name, name);
}

// Find the enum case called `name`. With `qual`, look only in that enum, in that module, or in
// that enum of that module (`json.Json`).
bool find_case(Module *m, const char *name, const char *qual, Type *expected, TypeDecl **decl, int *idx, Loc loc, bool quiet) {
    if (expected && expected->kind == TY_OPT) expected = expected->elem;
    if (qual) {
        const char *dot = strrchr(qual, '.');
        Sym *s;
        if (dot) {
            const char *mname = intern_n(qual, (size_t)(dot - qual));
            Sym *ms = mod_lookup(m, mname);
            if (!ms || ms->kind != SYM_MODULE) {
                if (!quiet) error_at(loc, "`%s` is not an imported module", mname);
                return false;
            }
            s = mod_lookup_own(ms->module, intern(dot + 1));
            if (!s || s->kind != SYM_TYPE || s->type->kind != D_ENUM || s->is_private || s->imported) {
                if (!quiet) error_at(loc, "the module `%s` has no datatype named `%s`", mname, dot + 1);
                return false;
            }
        } else {
            s = mod_lookup(m, qual);
            // `Json.Null` where a `Json` is wanted: the enum need not be known here by its name
            if (!(s && s->kind == SYM_TYPE) && expected && expected->kind == TY_ENUM && expected->decl->name == qual && expected->decl != result_decl)
                for (int i = 0; i < expected->decl->ncases; i++)
                    if (expected->decl->cases[i].name == name) { *decl = expected->decl; *idx = i; return true; }
        }
        if (s && s->kind == SYM_TYPE && s->type->kind == D_ENUM) {
            for (int i = 0; i < s->type->ncases; i++)
                if (s->type->cases[i].name == name) { *decl = s->type; *idx = i; return true; }
            if (!quiet) {
                near_start(name);
                for (int i = 0; i < s->type->ncases; i++) near_try(s->type->cases[i].name);
                error_at(loc, "the datatype `%s` has no case `%s`%s", s->type->name, name, near_help());
                note_at(s->type->loc, "`%s` is declared here", s->type->name);
            }
            return false;
        }
        if (s && s->kind == SYM_MODULE) {
            int n = module_cases(s->module, name, decl, idx);
            if (n == 1) return true;
            if (!quiet) {
                if (n > 1) error_at(loc, "more than one datatype of the module `%s` has a case `%s`\nhelp: say which datatype is meant, as in `%s.%s.%s`", qual, name, qual, (*decl)->name, name);
                else error_at(loc, "the module `%s` has no datatype case `%s`", qual, name);
            }
            return false;
        }
        if (!quiet) {
            // an enum of that name in a module imported here
            const char *help = "";
            ModScope *sc = m->scope;
            for (int k = 0; k < sc->syms.len && !help[0]; k++) {
                Sym *ms = &sc->syms.data[k];
                if (ms->kind != SYM_MODULE) continue;
                Sym *e = mod_lookup_own(ms->module, qual);
                if (e && e->kind == SYM_TYPE && e->type->kind == D_ENUM && !e->is_private && !e->imported)
                    help = xfmt("\nhelp: `%s` is a datatype of the module `%s`: write `%s.%s.%s`, or bring the datatype in with `import %s from %s;`",
                                qual, ms->name, ms->name, qual, name, qual, ms->name);
            }
            if (!help[0] && qual == intern("Result") && result_decl)
                help = xfmt("\nhelp: a value or an error is written `T or E`, and its cases need no name before them: write `%s`", name);
            error_at(loc, "`%s` is neither a datatype nor an imported module%s", qual, help);
        }
        return false;
    }
    if (expected && expected->kind == TY_ENUM) {
        for (int i = 0; i < expected->decl->ncases; i++)
            if (expected->decl->cases[i].name == name) { *decl = expected->decl; *idx = i; return true; }
    }
    // the enums known here by their names: this module's, those imported by name, and the prelude's
    TypeDecl *found[8];
    int fidx = -1, count = 0;
    for (int pass = 0; pass < 2; pass++) {
        Module *mm = pass == 0 ? m : prelude;
        if (!mm || (pass == 1 && (m == prelude || count))) continue;
        ModScope *sc = mm->scope;
        for (int k = 0; k < sc->syms.len; k++) {
            Sym *e = &sc->syms.data[k];
            if (e->kind != SYM_TYPE || e->type->kind != D_ENUM) continue;
            if (pass == 1 && e->is_private) continue;
            for (int i = 0; i < e->type->ncases; i++) {
                if (e->type->cases[i].name != name) continue;
                bool seen = false;
                for (int j = 0; j < count && j < 8; j++) if (found[j] == e->type) seen = true;
                if (seen) continue;
                if (count < 8) found[count] = e->type;
                count++;
                fidx = i;
            }
        }
    }
    if (count == 1) { *decl = found[0]; *idx = fidx; return true; }
    if (quiet) return false;
    if (count > 1) {
        int n = count < 8 ? count : 8;
        SB names = {0}, forms = {0};
        for (int j = 0; j < n; j++) {
            const char *sep = j == 0 ? "" : j + 1 < n ? ", " : " and ";
            sb_printf(&names, "%s`%s`", sep, found[j]->name);
            sb_printf(&forms, "%s%s", j == 0 ? "" : j + 1 < n ? ", " : " or ", case_written(m, found[j], name));
        }
        error_at(loc, "more than one datatype has a case `%s`: %s\nhelp: say which datatype is meant: %s", name, sb_str(&names), sb_str(&forms));
        return false;
    }
    // a case of an enum in a module imported here: it is written with the module's name
    const char *help = "";
    ModScope *sc = m->scope;
    for (int k = 0; k < sc->syms.len && !help[0]; k++) {
        Sym *ms = &sc->syms.data[k];
        TypeDecl *d = NULL;
        int i = 0;
        if (ms->kind != SYM_MODULE) continue;
        int n = module_cases(ms->module, name, &d, &i);
        if (n == 1) help = xfmt("\nhelp: `%s` is a case of `%s` in the module `%s`: write `%s.%s`", name, d->name, ms->name, ms->name, name);
        else if (n > 1) help = xfmt("\nhelp: more than one datatype of the module `%s` has a case `%s`: write it with the datatype's name, as in `%s.%s.%s`", ms->name, name, ms->name, d->name, name);
    }
    if (help[0]) {
        error_at(loc, "there is no datatype case named `%s` here%s", name, help);
        return false;
    }
    near_start(name);
    near_cases(m);
    near_syms(m, 2, false);
    near_word("none"); near_word("true"); near_word("false");
    error_at(loc, "there is no datatype case or type named `%s`%s", name, near_help());
    return false;
}

// ---------------------------------------------------------------- type placeholders of functions

typedef VEC(TParam) TParamVec;

static bool one_capital(const char *s) { return s[0] >= 'A' && s[0] <= 'Z' && !s[1]; }

// The placeholders a signature implies: each type named by one capital letter that is not a
// type in scope and not a placeholder of the type the function belongs to, in the order
// they are first written.
static void implied_placeholders(FuncDecl *f, TypeExpr *t, TParamVec *out) {
    if (!t) return;
    if (t->kind == TE_NAME && !t->tok && !t->qual && one_capital(t->name)) {
        bool known = false;
        for (int i = 0; i < out->len; i++) if (out->data[i].name == t->name) known = true;
        for (int i = 0; f->owner && i < f->owner->ntparams; i++) if (f->owner->tparams[i].name == t->name) known = true;
        if (!known) {
            Sym *s = mod_lookup(f->module, t->name);
            known = s && s->kind == SYM_TYPE;
        }
        if (!known) {
            TParam tp = { t->name, NULL, NULL, 0, t->loc };
            vec_push(*out, tp);
        }
    }
    if (t->kind == TE_LIST || t->kind == TE_OPT) implied_placeholders(f, t->elem, out);
    for (int i = 0; i < t->nargs; i++) implied_placeholders(f, t->args[i], out);
    if (t->kind == TE_FUNC) implied_placeholders(f, t->ret, out);
}

// A function declared in a block has no placeholders of its own. The first type of its
// signature that would be one in a function of the file: a type named by one capital letter
// that is neither a type in scope nor a placeholder of the functions around it. False when
// there is none.
bool nested_placeholder(FnCtx *ctx, FuncDecl *d, const char **name, Loc *loc) {
    TParamVec v = {0};
    implied_placeholders(d, d->ret, &v);
    for (int i = 0; i < d->nparams; i++) implied_placeholders(d, d->params[i].type, &v);
    for (int k = 0; k < v.len; k++) {
        bool known = false;
        for (Func *o = ctx->fn; o && !known; o = o->outer) {
            FuncDecl *od = o->decl;
            for (int i = 0; od && i < od->ntparams; i++) if (od->tparams[i].name == v.data[k].name) known = true;
            for (int i = 0; od && od->owner && i < od->owner->ntparams; i++) if (od->owner->tparams[i].name == v.data[k].name) known = true;
        }
        if (!known) { *name = v.data[k].name; *loc = v.data[k].loc; return true; }
    }
    return false;
}

// What a placeholder must provide is an interface, or one of the four built-in ones.
static bool bound_known(Module *m, TParam *tp, int i) {
    const char *c = tp->bounds[i];
    Loc loc = tp->bound_locs[i];
    for (int k = 0; k < i; k++)
        if (tp->bounds[k] == c) { error_at(loc, "`%s` is named twice in what `%s` must provide", c, tp->name); return false; }
    Sym *s = mod_lookup(m, c);
    if (s && s->kind == SYM_TYPE && s->type->kind == D_INTERFACE) return true;
    if (!(s && s->kind == SYM_TYPE) && (builtin_iface(c) >= 0 || strcmp(c, "Hashable") == 0 || strcmp(c, "Equal") == 0)) return true;
    if (s && s->kind == SYM_TYPE) {
        error_at(loc, "`%s` is not an interface\nnote: what `%s` must provide is named by an interface, or is `Ordered`, `Hashable`, `Equal` or `Printable`", c, tp->name);
    } else {
        near_start(c);
        near_try("Hashable"); near_try("Equal");
        for (int i = 0; i < BI_COUNT; i++) near_try(bi_tab[i].name);
        for (int i = 0; i < m->ntypes; i++) if (m->types[i]->kind == D_INTERFACE) near_try(m->types[i]->name);
        const char *h = near_help();
        error_at(loc, "there is no interface named `%s`%s", c,
                 h[0] ? h : xfmt("\nnote: what `%s` must provide is named by an interface, or is `Ordered`, `Hashable`, `Equal` or `Printable`", tp->name));
    }
    return false;
}

static void check_bound(Module *m, TParam *tp) {
    int n = 0;
    for (int i = 0; i < tp->nbounds; i++)
        if (bound_known(m, tp, i)) { tp->bounds[n] = tp->bounds[i]; tp->bound_locs[n] = tp->bound_locs[i]; n++; }
    tp->nbounds = n;        // a wrong one is said once, here; uses of the placeholder are not told again
}

// `Ordered + Printable`: the bounds of a placeholder as they are written.
static const char *bounds_text(TParam *tp) {
    SB b = {0};
    for (int i = 0; i < tp->nbounds; i++) sb_printf(&b, "%s%s", i ? " + " : "", tp->bounds[i]);
    return sb_str(&b);
}

// Settles the placeholders of a function: the ones it lists, or else the ones its signature
// implies, and what its `where` asks of them.
static void settle_placeholders(FuncDecl *f) {
    if (f->foreign) return;
    bool in_iface = f->owner && f->owner->kind == D_INTERFACE;
    if (!f->listed && !f->is_ctor && !in_iface) {
        TParamVec v = {0};
        implied_placeholders(f, f->ret, &v);
        for (int i = 0; i < f->nparams; i++) implied_placeholders(f, f->params[i].type, &v);
        f->tparams = v.data;
        f->ntparams = v.len;
    }
    for (int i = 0; i < f->nwheres; i++) {
        TParam *w = &f->wheres[i], *tp = NULL;
        for (int k = 0; k < f->ntparams; k++) if (f->tparams[k].name == w->name) tp = &f->tparams[k];
        if (!tp) {
            bool of_owner = false;
            for (int k = 0; f->owner && k < f->owner->ntparams; k++) if (f->owner->tparams[k].name == w->name) of_owner = true;
            Sym *s = mod_lookup(f->module, w->name);
            if (of_owner)
                error_at(w->loc, "`%s` is a type placeholder of `%s`, not of `%s`\nhelp: say what it must provide where `%s` lists it, as in `%s[%s: %s]`",
                         w->name, f->owner->name, f->name, f->owner->name, f->owner->name, w->name, bounds_text(w));
            else if (s && s->kind == SYM_TYPE)
                error_at(w->loc, "`%s` is a type, not a type placeholder of `%s`\nnote: `where` says what a placeholder of the function must provide", w->name, f->name);
            else if (f->ntparams == 0)
                error_at(w->loc, "`%s` is not a type placeholder of `%s`\nnote: `%s` has no type placeholders: a type named by one capital letter in its return type or its parameters is one", w->name, f->name, f->name);
            else {
                SB b = {0};
                for (int k = 0; k < f->ntparams; k++) sb_printf(&b, "%s`%s`", k == 0 ? "" : k + 1 < f->ntparams ? ", " : " and ", f->tparams[k].name);
                error_at(w->loc, "`%s` is not a type placeholder of `%s`\nnote: the type placeholder%s of `%s` %s %s", w->name, f->name,
                         f->ntparams == 1 ? "" : "s", f->name, f->ntparams == 1 ? "is" : "are", sb_str(&b));
            }
            continue;
        }
        if (tp->nbounds) {
            const char *both = xfmt("%s + %s", bounds_text(tp), bounds_text(w));
            error_at(w->loc, "what `%s` must provide is said twice\nhelp: say it once, joining what it must provide with `+`: `%s: %s`", w->name, w->name, both);
            continue;
        }
        tp->bounds = w->bounds;
        tp->bound_locs = w->bound_locs;
        tp->nbounds = w->nbounds;
    }
    for (int i = 0; i < f->ntparams; i++) check_bound(f->module, &f->tparams[i]);
}

static void settle_all_placeholders(Module *m) {
    for (int i = 0; i < m->nfuncs; i++) settle_placeholders(m->funcs[i]);
    for (int i = 0; i < m->ntypes; i++) {
        TypeDecl *d = m->types[i];
        for (int k = 0; k < d->ntparams; k++) check_bound(m, &d->tparams[k]);
        for (int k = 0; k < d->nmethods; k++) settle_placeholders(d->methods[k]);
        for (int k = 0; k < d->nctors; k++) settle_placeholders(d->ctors[k]);
    }
}

// ---------------------------------------------------------------- driver

int opt_tests;
FuncVec test_funcs;
Func *test_runner;

static Expr *mk_expr_at(EKind k, Loc loc) {
    Expr *e = xalloc(sizeof *e);
    e->kind = k;
    e->loc = loc;
    return e;
}

static Expr *mk_binary_at(int op, Expr *a, Expr *b, Loc loc) {
    Expr *e = mk_expr_at(E_BINARY, loc);
    e->op = op;
    e->a = a;
    e->b = b;
    return e;
}

static Expr *mk_ident_at(const char *name, Loc loc) {
    Expr *e = mk_expr_at(E_IDENT, loc);
    e->name = intern(name);
    return e;
}

// For `csafe test`: the program's `main` is replaced by one that runs the test its first
// argument numbers, `void main(string[] args) { if (len(args) > 0 && args[0] == "0") { <test 0> } ... }`.
// (A test that takes inputs reads the other arguments itself.)
static void make_test_runner(Module *mainm) {
    for (int i = 0; i < modules.len; i++) {
        Module *m = modules.data[i];
        if (m->is_lib || (opt_tests == 1 && m != mainm)) continue;
        for (int k = 0; k < m->ntests; k++) vec_push(test_funcs, func_instance(m->tests[k], NULL, 0));
    }
    Loc loc = { mainm->file, 0, 0 };
    FuncDecl *d = xalloc(sizeof *d);
    d->name = intern("main");
    d->loc = loc;
    d->module = mainm;
    TypeExpr *vt = xalloc(sizeof *vt), *st = xalloc(sizeof *st), *lt = xalloc(sizeof *lt);
    vt->kind = TE_NAME; vt->tok = K_VOID; vt->loc = loc;
    st->kind = TE_NAME; st->tok = K_STRING; st->loc = loc;
    lt->kind = TE_LIST; lt->elem = st; lt->loc = loc;
    d->ret = vt;
    d->nparams = 1;
    d->params = xalloc(sizeof(Param));
    d->params[0] = (Param){ intern("args"), lt, loc, false, NULL };
    Stmt *body = xalloc(sizeof *body);
    body->kind = S_BLOCK;
    body->loc = loc;
    body->stmts = xalloc(sizeof(Stmt *) * (size_t)(test_funcs.len + 1));
    for (int i = 0; i < test_funcs.len; i++) {
        Func *t = test_funcs.data[i];
        Expr *num = mk_expr_at(E_STR, loc);
        num->nparts = 1;
        num->parts = xalloc(sizeof(StrPart));
        const char *txt = xfmt("%d", i);
        num->parts[0] = (StrPart){ false, txt, (int)strlen(txt), NULL, NULL };
        Expr *len = mk_expr_at(E_CALL, loc);
        len->a = mk_ident_at("len", loc);
        len->nitems = 1;
        len->items = xalloc(sizeof(Expr *));
        len->items[0] = mk_ident_at("args", loc);
        Expr *zero = mk_expr_at(E_INT, loc);
        Expr *first = mk_expr_at(E_INDEX, loc);
        first->a = mk_ident_at("args", loc);
        first->b = mk_expr_at(E_INT, loc);
        Expr *cond = mk_binary_at(T_ANDAND, mk_binary_at(T_GT, len, zero, loc), mk_binary_at(T_EQ, first, num, loc), loc);
        CExpr *call = ce_new(CE_CALL, t_void, t->decl->loc);
        call->fn = t;
        call->args = xalloc(sizeof(CExpr *));
        call->refs = xalloc(sizeof(bool));
        Expr *core = mk_expr_at(E_CORE, loc);
        core->core = call;
        Stmt *cs = xalloc(sizeof *cs);
        cs->kind = S_EXPR;
        cs->loc = loc;
        cs->expr = core;
        Stmt *then = xalloc(sizeof *then);
        then->kind = S_BLOCK;
        then->loc = loc;
        then->stmts = xalloc(sizeof(Stmt *));
        then->stmts[0] = cs;
        then->nstmts = 1;
        Stmt *is = xalloc(sizeof *is);
        is->kind = S_IF;
        is->loc = loc;
        is->cond = cond;
        is->then_s = then;
        body->stmts[body->nstmts++] = is;
    }
    d->body = body;
    test_runner = func_instance(d, NULL, 0);
    test_runner->cname = "t_main";
    main_func = test_runner;
}

void check_global_inits(Func *init, void *order);   // check_stmt.c

void check_program(const char *main_path) {
    types_init();
    char *pre = xfmt("%s/prelude.csafe", lib_dir);
    if (!file_exists(pre)) fatal("cannot find the standard library at `%s` (set CSAFE_LIB)", lib_dir);
    prelude = load_module(pre, "prelude", true);
    for (int i = 0; i < prelude->ntypes; i++)
        if (strcmp(prelude->types[i]->name, "Result") == 0) result_decl = prelude->types[i];
    const char *base = strrchr(main_path, '/');
    base = base ? base + 1 : main_path;
    const char *dot = strrchr(base, '.');
    char *mname = xstrndup(base, dot ? (size_t)(dot - base) : strlen(base));
    for (char *c = mname; *c; c++)
        if (!((*c >= 'a' && *c <= 'z') || (*c >= 'A' && *c <= 'Z') || (*c >= '0' && *c <= '9') || *c == '_')) *c = '_';
    Module *mainm = load_module(main_path, mname, false);
    if (error_count) exit(1);       // syntax errors: what was read is not complete, so nothing is checked

    for (int i = 0; i < modules.len; i++) build_scope(modules.data[i]);
    for (int i = 0; i < modules.len; i++) resolve_imports(modules.data[i]);
    if (error_count) exit(1);
    for (int i = 0; i < modules.len; i++) settle_all_placeholders(modules.data[i]);
    type_cond_made = cond_type_made;
    for (int i = 0; i < modules.len; i++) prepare_aliases(modules.data[i]);

    // global variables: types first, then their starting values in dependency order
    for (int i = 0; i < modules.len; i++) {
        Module *m = modules.data[i];
        for (int k = 0; k < m->nglobals; k++) {
            CVar *v = m->globals[k]->var;
            v->type = resolve_type(m, NULL, m->globals[k]->type);
            if (v->type == t_void) { error_at(v->loc, "a variable cannot be `void`"); v->type = t_error; }
        }
    }
    init_func = xalloc(sizeof(Func));
    init_func->name = "<globals>";
    init_func->cname = "cs_init_globals";
    init_func->id = next_id();
    init_func->module = mainm;
    init_func->ret = t_void;
    init_func->slot = -1;
    init_func->state = 2;
    {
        VEC(Module *) order = {0};
        for (int i = 0; i < init_order.len; i++) vec_push(order, init_order.data[i]);
        check_global_inits(init_func, (void *)&order);
    }

    // every declaration the programmer wrote is checked, used or not (and the library's, when asked)
    for (int i = 0; i < modules.len; i++) {
        Module *m = modules.data[i];
        if (m->is_lib && !opt_whole_library) continue;
        for (int k = 0; k < m->ntypes; k++) {
            TypeDecl *d = m->types[k];
            if (d->kind == D_ALIAS) alias_check(d);
            else if (d->ntparams == 0) type_info(type_nominal(d, NULL, 0));
        }
        for (int k = 0; k < m->nfuncs; k++)
            if (m->funcs[k]->ntparams == 0) func_instance(m->funcs[k], NULL, 0);
        for (int k = 0; k < m->ntests; k++) func_instance(m->tests[k], NULL, 0);    // tests too: they cannot rot
    }

    Sym *ms = mod_lookup_own(mainm, intern("main"));
    if (opt_tests) {
        make_test_runner(mainm);
    } else if (!ms || ms->kind != SYM_FUNC || ms->imported) {
        error_at((Loc){ mainm->file, 0, 0 }, "the program has no `main` function\nhelp: a program starts at `int main() { ... }`");
    } else if (ms->func->ntparams) {
        error_at(ms->func->loc, "`main` cannot have type placeholders");
    } else {
        main_func = func_instance(ms->func, NULL, 0);
        bool ok = (main_func->ret == t_int || main_func->ret == t_void) &&
                  (main_func->nparams == 0 || (main_func->nparams == 1 && main_func->params[0]->type == type_list(t_string) && !main_func->params[0]->is_ref));
        if (!ok) error_at(ms->func->loc, "`main` must be `int main()`, `void main()` or `int main(string[] args)`");
    }

    for (int i = 0; i < worklist.len; i++) ensure_checked(worklist.data[i]);
    check_conditions();
    if (error_count) exit(1);
    check_parallel_regions();
    if (error_count) exit(1);
}
