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
    case TY_STRUCT: case TY_CLASS: case TY_ENUM: return bi_func(t, BI_ORDERED, false) != NULL;
    default: return type_is_number(t);
    }
}

// ---------------------------------------------------------------- built-in abilities

// A struct, class or datatype takes part in an operator or a built-in use by having the
// method that goes with it (SPEC 5.8): `less` gives `<`, `add` gives `+`, `to_text` is its
// text. Nothing is listed. The name is what counts: a method with the name but not the form
// is an error where the operator is used, and not before (a method named `add` may be meant
// for something else).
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

// Has the type (or, for a class, a class it extends) a method with the name the ability goes by?
bool type_provides(Type *t, int bi) { return type_is_user(t) && find_method(t, intern(bi_tab[bi].method)) != NULL; }

const char *bi_form(Type *t, int bi) {
    const char *n = type_str(t);
    switch (bi) {
    case BI_ORDERED: return xfmt("bool less(%s other)", n);
    case BI_NEG: return xfmt("%s neg()", n);
    case BI_INDEXED: return "V get(K key)";
    case BI_ITERABLE: return "seq[T] items()";
    case BI_SIZED: return "int len()";
    case BI_CONTAINER: return "bool contains(T x)";
    case BI_PRINTABLE: return "string to_text()";
    default: return xfmt("%s %s(%s other)", n, bi_tab[bi].method, n);
    }
}

static const char *params_text(int n) {
    return n == 0 ? "it takes no parameter" : n == 1 ? "it takes one parameter" : xfmt("it takes %d parameters", n);
}

// The method a type has for an ability, when it has the form the ability needs. Otherwise
// NULL, and *why says what is wrong with it ("" when the type has no such method).
static Func *bi_check(Type *t, int bi, const char **why) {
    *why = "";
    if (!type_is_user(t)) return NULL;
    Method *m = find_method(t, intern(bi_tab[bi].method));
    if (!m) return NULL;
    if (m->decl->is_private) { *why = "it is `private`"; return NULL; }
    if (m->decl->ntparams) { *why = "it has type placeholders of its own"; return NULL; }
    Func *f = m->impl ? m->impl : method_instance(m->owner, m->decl, NULL, 0);
    for (int i = 0; i < f->nparams; i++) if (f->params[i]->is_ref) { *why = "it has a `ref` parameter"; return NULL; }
    int np = f->nparams;
    Type *p0 = np ? f->params[0]->type : NULL;
    switch (bi) {
    case BI_ORDERED:
        if (np != 1) *why = params_text(np);
        else if (f->ret != t_bool) *why = xfmt("it gives `%s`, not `bool`", type_str(f->ret));
        else if (!(p0 == t || (t->kind == TY_CLASS && p0->kind == TY_CLASS && class_is_subclass(t, p0))))
            *why = xfmt("it takes %s, not %s", a_type(p0), a_type(t));
        break;
    case BI_NEG:
        if (np != 0) *why = params_text(np);
        else if (f->ret != t) *why = xfmt("it gives %s, not %s", a_type(f->ret), a_type(t));
        break;
    case BI_INDEXED: case BI_CONTAINER: case BI_ADD: case BI_SUB: case BI_MUL: case BI_DIV: case BI_REM:
        if (np != 1) *why = params_text(np);
        else if (f->ret == t_void) *why = "it gives nothing (`void`)";
        else if (bi == BI_CONTAINER && f->ret != t_bool) *why = xfmt("it gives `%s`, not `bool`", type_str(f->ret));
        break;
    case BI_ITERABLE:
        if (np != 0) *why = params_text(np);
        else if (f->ret->kind != TY_STREAM) *why = xfmt("it gives `%s`, not a `seq`", type_str(f->ret));
        break;
    case BI_SIZED:
        if (np != 0) *why = params_text(np);
        else if (f->ret != t_int) *why = xfmt("it gives `%s`, not `int`", type_str(f->ret));
        break;
    case BI_PRINTABLE:
        if (np != 0) *why = params_text(np);
        else if (f->ret != t_string) *why = xfmt("it gives `%s`, not `string`", type_str(f->ret));
        break;
    }
    return **why ? NULL : f;
}

// `set`, which `x[key] = value` calls, fits the `get` of the type.
static Func *bi_check_set(Type *t, Func *get, const char **why) {
    *why = "";
    Method *sm = find_method(t, intern("set"));
    if (!sm) return NULL;
    Func *sf = sm->decl->ntparams ? NULL : sm->impl ? sm->impl : method_instance(sm->owner, sm->decl, NULL, 0);
    if (!sf || sm->decl->is_private) *why = sf ? "it is `private`" : "it has type placeholders of its own";
    else if (sf->nparams != 2) *why = params_text(sf->nparams);
    else if (sf->ret != t_void) *why = xfmt("it gives `%s`, not nothing (`void`)", type_str(sf->ret));
    else if (sf->params[0]->is_ref || sf->params[1]->is_ref) *why = "it has a `ref` parameter";
    else if (sf->params[0]->type != get->params[0]->type) *why = xfmt("its key is %s where `get` takes %s", a_type(sf->params[0]->type), a_type(get->params[0]->type));
    else if (sf->params[1]->type != get->ret) *why = xfmt("its value is %s where `get` gives %s", a_type(sf->params[1]->type), a_type(get->ret));
    return **why ? NULL : sf;
}

Func *bi_func(Type *t, int bi, bool setter) {
    const char *why;
    Func *f = bi_check(t, bi, &why);
    if (!f || !setter) return f;
    return bi_check_set(t, f, &why);
}

// What an ability gives, as said in a message.
const char *bi_use_text(int bi) {
    switch (bi) {
    case BI_ORDERED: return "`<`";
    case BI_NEG: return "`-` in front of a value";
    case BI_INDEXED: return "`x[key]`";
    case BI_ITERABLE: return "`for ... in`";
    case BI_SIZED: return "`len(...)`";
    case BI_CONTAINER: return "`in`";
    case BI_PRINTABLE: return "the text";
    case BI_ADD: return "`+`";
    case BI_SUB: return "`-`";
    case BI_MUL: return "`*`";
    case BI_DIV: return "`/`";
    default: return "`%`";
    }
}

// The method of `t` for the ability, used at `loc`. A method with the name but not the form
// is an error here, which shows the form needed; NULL then.
Func *bi_use(Type *t, int bi, Loc loc) {
    const char *why;
    Func *f = bi_check(t, bi, &why);
    if (f || !*why) return f;
    Method *m = find_method(t, intern(bi_tab[bi].method));
    error_at(loc, "%s of %s is its method `%s`, but %s\nhelp: write it as `%s`%s", bi_use_text(bi), a_type(t), bi_tab[bi].method, why, bi_form(t, bi),
             bi >= BI_ADD && bi <= BI_REM ? xfmt(" (the parameter and the result may have other types than `%s`)", type_str(t)) : "");
    if (m) note_at(m->decl->loc, "`%s` is declared here", bi_tab[bi].method);
    return NULL;
}

// The same for `set`, which `x[key] = value` calls: NULL with an error when the type has a
// `set` that does not fit its `get`, and NULL without one when it has none.
Func *bi_use_set(Type *t, Func *get, Loc loc) {
    const char *why;
    Func *f = bi_check_set(t, get, &why);
    if (f || !*why) return f;
    error_at(loc, "`x[key] = value` on %s is its method `set`, but %s\nnote: `x[key] = value` is `x.set(key, value)`, with the key and the value that `get` has\nhelp: write it as `void set(%s key, %s value)`",
             a_type(t), why, type_str(get->params[0]->type), type_str(get->ret));
    note_at(find_method(t, intern("set"))->decl->loc, "`set` is declared here");
    return NULL;
}

// What to say to someone who used `gives` (an operator, `for`, `len`) on a type of the
// program that does not have the method behind it.
const char *bi_hint(Type *t, int bi, const char *gives) {
    if (!type_is_user(t) || type_is_or(t)) return "";
    return xfmt("\nhelp: a type has %s by having the method `%s`", gives, bi_form(t, bi));
}

// `struct Point : Add, Printable`: what to write instead of a name after `:` that is not a
// parent class. (Abilities are not listed, and there are no interfaces.)
static const char *listed_help(TypeDecl *d, const char *name) {
    const char *t = d->name;
    int bi = builtin_iface(name);
    if (bi >= 0) {
        const char *form = bi == BI_INDEXED ? "V get(K key)" : bi == BI_ITERABLE ? "seq[T] items()" : bi == BI_CONTAINER ? "bool contains(T x)" :
                           bi == BI_ORDERED ? xfmt("bool less(%s other)", t) : bi == BI_NEG ? xfmt("%s neg()", t) : bi == BI_SIZED ? "int len()" :
                           bi == BI_PRINTABLE ? "string to_text()" : xfmt("%s %s(%s other)", t, bi_tab[bi].method, t);
        if (bi == BI_PRINTABLE) return xfmt("`%s` is printed by its method `%s` when it has one", t, form);
        return xfmt("`%s` has %s by having the method `%s`", t, bi_use_text(bi), form);
    }
    if (strcmp(name, "Closable") == 0) return xfmt("`using` takes a `%s` when it has the method `void close()`", t);
    if (strcmp(name, "Equal") == 0 || strcmp(name, "Hashable") == 0) return "`==` and use as a map key come by themselves";
    return NULL;
}

// The names after the `:` of a type from `from` on. Only a class has one there: the class it
// extends. A name of a built-in interface of before is an error that says what to write now.
static void check_listed(TypeDecl *d, int from) {
    if (d->nsupers <= from) return;
    const char *kind = d->kind == D_STRUCT ? "a struct" : d->kind == D_CLASS ? "a class" : "a datatype";
    SB names = {0}, helps = {0};
    for (int i = from; i < d->nsupers; i++) {
        TypeExpr *te = d->supers[i];
        const char *n = te->kind == TE_NAME && te->name ? te->name : "...";
        sb_printf(&names, "%s%s", i > from ? ", " : "", n);
        const char *h = listed_help(d, n);
        if (h) sb_printf(&helps, "\nhelp: %s", h);
    }
    TypeExpr *first = d->supers[from];
    if (from > 0)
        error_at(first->loc, "a class extends at most one class, and lists nothing else after it%s\nhelp: remove `, %s`", sb_str(&helps), sb_str(&names));
    else
        error_at(first->loc, "%s lists nothing after its name%s\nhelp: remove `: %s`%s", kind, sb_str(&helps), sb_str(&names),
                 d->kind == D_CLASS ? "" : "\nnote: a class has the class it extends after `:`; a struct and a datatype have nothing there");
}

bool class_is_subclass(Type *sub, Type *sup) {
    for (Type *c = sub; c; c = type_info(c)->parent) if (c == sup) return true;
    return false;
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
    case TY_FUNC: return "a function";
    case TY_STREAM: return "a `seq`";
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
    case K_SEQ: {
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
    if (f->owner) tb = type_tbinds(f->owner, NULL);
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
    *ret = d->is_ctor ? owner : d->ret ? resolve_type(d->module, tb, d->ret) : NULL;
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
    f->ret = d->is_ctor ? f->owner : d->ret ? resolve_type(d->module, tb, d->ret) : NULL;
    f->ftype = f->ret ? type_func(pts, d->nparams, f->ret) : NULL;      // (a left-out return type: once the body says)
}

// The return type of a function that left it out, once its body says what it is.
void set_func_ret(Func *f, Type *t) {
    if (f->ret) return;
    Type **pts = xalloc(sizeof(Type *) * (size_t)(f->nparams + 1));
    for (int i = 0; i < f->nparams; i++) pts[i] = f->params[i]->type;
    f->ret = t;
    f->ftype = type_func(pts, f->nparams, t);
}

// A function that left out its return type, used by `by` at `loc`: its body is checked now, to
// work the type out. False, with an error, when that cannot be done yet: the function is in the
// middle of being checked, and no `return` of it has said what it gives.
bool func_ret_known(Func *f, Func *by, Loc loc) {
    if (f->ret) return true;
    if (f->state == 0) check_func(f);
    if (f->ret) return true;
    while (by && by->outer) by = by->outer;
    if (by == f)
        error_at(loc, "`%s` calls itself here before any `return` says what it gives\nhelp: write its return type before its name, or put a `return` that gives a value without calling `%s` before this call", f->name, f->name);
    else
        error_at(loc, "`%s` is used here while its own body is being checked, before any `return` says what it gives\nhelp: write its return type before its name", f->name);
    set_func_ret(f, t_error);      // said once
    return false;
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
    if (t->kind != TY_STRUCT && t->kind != TY_CLASS && t->kind != TY_ENUM) return NULL;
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

// The library's `__order` and `__text` for a type whose `less` or `to_text` has the form
// of the ability: the run-time library reaches them through these, when it orders or prints
// a value of the type inside another value (a list of them, a tuple).
static void ability_fns(Type *t, TypeInfo *ti) {
    FuncDecl *of = prelude_func("__order"), *tf = prelude_func("__text");
    if (type_has_param(t)) return;
    if (of && bi_func(t, BI_ORDERED, false)) ti->order_fn = func_instance(of, &t, 1);
    if (tf && bi_func(t, BI_PRINTABLE, false)) ti->text_fn = func_instance(tf, &t, 1);
}

// A method of a class declared with `;` instead of a body: each class that extends it and can
// be made writes it. The first such method a class does not write, if any.
static void note_abstract(TypeInfo *ti) {
    ti->abstract = NULL;
    for (int i = 0; i < ti->nmethods; i++)
        if (ti->methods[i].decl->is_abstract) { ti->abstract = &ti->methods[i]; return; }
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
    switch (t->kind) {
    case TY_ENUM: {
        if (concrete || d->ntparams == 0) check_listed(d, 0);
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
        ti->nmethods = d->nmethods;
        ti->methods = xalloc(sizeof(Method) * (size_t)(d->nmethods + 1));
        for (int i = 0; i < d->nmethods; i++) ti->methods[i] = (Method){ d->methods[i]->name, d->methods[i], t, -1, NULL };
        check_method_names(t, ti);
        ti->state = 2;
        if (concrete) {
            for (int i = 0; i < ti->nmethods; i++)
                if (ti->methods[i].decl->ntparams == 0) ti->methods[i].impl = method_instance(t, ti->methods[i].decl, NULL, 0);
            ability_fns(t, ti);
        }
        break;
    }
    case TY_STRUCT: {
        if (concrete || d->ntparams == 0) check_listed(d, 0);
        resolve_fields(t, ti, NULL, 0);
        ti->nmethods = d->nmethods;
        ti->methods = xalloc(sizeof(Method) * (size_t)(d->nmethods + 1));
        for (int i = 0; i < d->nmethods; i++) ti->methods[i] = (Method){ d->methods[i]->name, d->methods[i], t, -1, NULL };
        check_method_names(t, ti);
        ti->state = 2;
        if (concrete) {
            check_value_cycle(t, t, 0);
            for (int i = 0; i < ti->nmethods; i++)
                if (ti->methods[i].decl->ntparams == 0) ti->methods[i].impl = method_instance(t, ti->methods[i].decl, NULL, 0);
            ability_fns(t, ti);
        }
        break;
    }
    case TY_CLASS: {
        Type *parent = NULL;
        if (d->nsupers) {
            TypeExpr *pe = d->supers[0];
            bool listed = pe->kind == TE_NAME && !pe->tok && !pe->qual && pe->name && !pe->nargs && listed_help(d, pe->name) &&
                          !(mod_lookup(d->module, pe->name) && mod_lookup(d->module, pe->name)->kind == SYM_TYPE);
            Type *s = listed ? NULL : resolve_type(d->module, tb, pe);
            if (listed) check_listed(d, 0);
            else if (s->kind == TY_ERROR) {}
            else if (s->kind != TY_CLASS) error_at(pe->loc, "a class extends a class, and `%s` is not one", type_str(s));
            else if (s == t) error_at(pe->loc, "a class cannot be its own parent");
            else parent = s;
            if (!listed) check_listed(d, 1);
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
        resolve_fields(t, ti, pi ? pi->fields : NULL, pi ? pi->nfields : 0);
        int ninh = pi ? pi->nmethods : 0;
        ti->methods = xalloc(sizeof(Method) * (size_t)(ninh + d->nmethods + 1));
        for (int i = 0; i < ninh; i++) ti->methods[i] = pi->methods[i];
        ti->nmethods = ninh;
        ti->nvtable = pi ? pi->nvtable : 0;
        check_method_names(t, ti);
        for (int i = 0; i < d->nmethods; i++) {
            FuncDecl *m = d->methods[i];
            int found = -1;
            for (int k = 0; k < ninh; k++) if (ti->methods[k].name == m->name) found = k;
            if (found >= 0) {
                bool abstract = ti->methods[found].decl->is_abstract;
                if (!m->is_override) {
                    if (abstract)
                        error_at(m->loc, "`%s` writes the method `%s` that `%s` declares without a body\nhelp: mark it `override`, as every method that replaces one of a parent class is", d->name, m->name, type_str(ti->methods[found].owner));
                    else
                        error_at(m->loc, "`%s` replaces a method inherited from `%s`\nhelp: if that is meant, mark it `override`; if not, give it another name", m->name, type_str(ti->methods[found].owner));
                    note_at(ti->methods[found].decl->loc, "the inherited method is declared here");
                }
                if (ti->methods[found].slot < 0)
                    error_at(m->loc, "the inherited method `%s` is private or generic and cannot be replaced", m->name);
                if (m->is_abstract && !abstract)
                    error_at(m->loc, "`%s` cannot take away the body of the method `%s` it inherits from `%s`", d->name, m->name, type_str(ti->methods[found].owner));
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
        note_abstract(ti);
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
            ability_fns(t, ti);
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

// The placeholders a signature of the library implies: each type named by one capital letter
// that is not a type in scope and not a placeholder of the type the function belongs to, in
// the order they are first written.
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
            TParam tp = { t->name, NULL, t->loc };
            vec_push(*out, tp);
        }
    }
    if (t->kind == TE_LIST || t->kind == TE_OPT) implied_placeholders(f, t->elem, out);
    for (int i = 0; i < t->nargs; i++) implied_placeholders(f, t->args[i], out);
    if (t->kind == TE_FUNC) implied_placeholders(f, t->ret, out);
}

// A function declared in a block has no placeholders of its own. The first type of its
// signature that would be one in a function of the library: a type named by one capital letter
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

// Settles the placeholders of a function. In the library: the ones it lists, or else the ones
// its signature implies. In a program there are none to write; a parameter written without
// its type gets one of its own, which each call works out like a placeholder of the library.
static void settle_placeholders(FuncDecl *f) {
    if (f->foreign) return;
    bool prog = !f->is_lib;
    TParamVec v = {0};
    if (f->listed) for (int i = 0; i < f->ntparams; i++) vec_push(v, f->tparams[i]);
    else if (!f->is_ctor) {
        implied_placeholders(f, f->ret, &v);
        for (int i = 0; i < f->nparams; i++) implied_placeholders(f, f->params[i].type, &v);
        if (prog && v.len)
            error_at(v.data[0].loc, "there is no type named `%s`\nnote: a function of a program has no type placeholders: each call works out the types, and the body is checked with them\nhelp: leave out the types written with `%s`, as in `%s(xs) { ... }`",
                     v.data[0].name, v.data[0].name, f->name);
    }
    for (int i = 0; i < f->nparams; i++) {
        Param *p = &f->params[i];
        if (p->type) continue;
        if (f->owner || f->is_ctor)
            error_at(p->loc, "a method writes the type of each parameter, as in `int %s`\nnote: it may be called through a parent class, where no call says what the types are", p->name);
        else if (p->def)
            error_at(p->loc, "a parameter with a default value writes its type, as in `string %s = ...`\nnote: a call that leaves it out gives nothing to work its type out from", p->name);
        TParam tp = { intern(xfmt("the type of `%s`", p->name)), p->name, p->loc, p->def != NULL };
        vec_push(v, tp);
        TypeExpr *te = xalloc(sizeof *te);
        te->kind = TE_NAME;
        te->loc = p->loc;
        te->name = tp.name;
        p->type = te;
    }
    if (!f->ret && !f->is_ctor && f->owner)
        error_at(f->loc, "a method writes its return type, as in `int %s(...)`", f->name);
    f->tparams = v.data;
    f->ntparams = v.len;
}

static void settle_all_placeholders(Module *m) {
    for (int i = 0; i < m->nfuncs; i++) settle_placeholders(m->funcs[i]);
    for (int i = 0; i < m->ntypes; i++) {
        TypeDecl *d = m->types[i];
        if (d->ntparams && !m->is_lib)
            error_at(d->tparams[0].loc, "a type of a program has no type placeholders\nnote: the library's types, such as `Channel[T]`, have them, and are used with the types written in: `Channel[int]`\nhelp: %s",
                     d->kind == D_ALIAS ? "name the type with its types written in, as in `type Grid = map[(int, int), string];`" :
                     d->kind == D_ENUM ? "write the types of what the cases carry, as in `Node(int value)`" : "write the types of the fields, as in `int value`");
        for (int k = 0; k < d->nmethods; k++) settle_placeholders(d->methods[k]);
        for (int k = 0; k < d->nctors; k++) settle_placeholders(d->ctors[k]);
    }
}

// ---------------------------------------------------------------- the calls that chose the types

Func *checking_fn;
bool probing;

static Func *outermost(Func *f) {
    while (f && f->outer) f = f->outer;
    return f;
}

// `Dog[]`, `int` and `string`: the types a call chose for a copy of a function.
static const char *chosen_text(Func *f) {
    SB b = {0};
    for (int i = 0; i < f->ntargs; i++)
        sb_printf(&b, "%s`%s`", i == 0 ? "" : i + 1 < f->ntargs ? ", " : " and ", type_str(f->targs[i]));
    return sb_str(&b);
}

// Called for each error. An error in the body of a copy of a function, checked with the types
// one of its calls worked out, gets a note at that call, and one at each call before it that
// chose types in the same way, up to three. An error in the library's code, which the program
// did not write, is put at the program's call that led there, with a note at the library's line.
static Loc place_error(Loc loc) {
    Func *f = outermost(checking_fn);
    if (!f || !f->ntargs || !f->inst_at.line) return loc;
    if (f->module->is_lib) {
        Func *lib = f;
        while (f && f->module->is_lib && f->ntargs && f->inst_at.line && f->inst_by && outermost(f->inst_by)->module->is_lib)
            f = outermost(f->inst_by);
        if (!f || !f->module->is_lib || !f->inst_at.line || !f->inst_by) return loc;
        if (f == lib) later_note(loc, xfmt("this is in `%s` of the library, called with %s", lib->name, chosen_text(lib)));
        else later_note(loc, xfmt("this is in `%s` of the library, which `%s` calls; `%s` is called with %s", lib->name, f->name, f->name, chosen_text(f)));
        loc = f->inst_at;
        f = outermost(f->inst_by);
    }
    for (int n = 0; f && f->ntargs && f->inst_at.line && !f->module->is_lib; n++, f = outermost(f->inst_by)) {
        if (n == 3) { later_note(f->inst_at, xfmt("(and more calls before this one)")); break; }
        later_note(f->inst_at, xfmt("`%s` is called here with %s", f->name, chosen_text(f)));
    }
    return loc;
}

// A function of the program with parameters written without their types that nothing calls is
// checked once with those types unknown: what does not depend on them is still checked. The
// copy is then dropped.
static void probe_uncalled(void) {
    int first = all_funcs.len;
    for (int i = 0; i < modules.len; i++) {
        Module *m = modules.data[i];
        if (m->is_lib) continue;
        for (int k = 0; k < m->nfuncs; k++) {
            FuncDecl *d = m->funcs[k];
            if (!d->ntparams || d->insts || d->foreign) continue;
            Type *targs[64];
            for (int j = 0; j < d->ntparams && j < 64; j++) targs[j] = t_error;
            Func *f = func_instance(d, targs, d->ntparams);
            f->is_probe = true;
            probing = true;
            ensure_checked(f);
            probing = false;
            d->insts = NULL;
        }
    }
    // the probes, and the lambdas and functions in blocks inside them, are not kept
    int n = first;
    for (int i = first; i < all_funcs.len; i++) {
        Func *f = all_funcs.data[i];
        if (!outermost(f)->is_probe) all_funcs.data[n++] = f;
    }
    all_funcs.len = n;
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
    error_place = place_error;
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
        if (!main_func->ret) ensure_checked(main_func);
        bool ok = (main_func->ret == t_int || main_func->ret == t_void) &&
                  (main_func->nparams == 0 || (main_func->nparams == 1 && main_func->params[0]->type == type_list(t_string) && !main_func->params[0]->is_ref));
        if (!ok) error_at(ms->func->loc, "`main` must be `int main()`, `void main()` or `int main(string[] args)`");
    }

    for (int i = 0; i < worklist.len; i++) ensure_checked(worklist.data[i]);
    probe_uncalled();
    for (int i = 0; i < worklist.len; i++) ensure_checked(worklist.data[i]);
    check_conditions();
    if (error_count) exit(1);
    check_parallel_regions();
    if (error_count) exit(1);
}
