// Names to offer when one is not found. A search starts with near_start(name) and ends
// with near_help() (see util.h); the functions here offer it the names that the missing
// one could have been.
#include "check.h"

// Every name visible in module `m` of the kinds wanted (bit 0 functions, bit 1 types,
// bit 2 globals, bit 3 modules), and the built-in ones. With `own`, only what the module
// offers to the files that import it.
void near_syms(Module *m, int kinds, bool own) {
    static const char *const funcs[] = { "print", "write", "len", "abs", "parse_int", "parse_float", "read_line", "read_all", "eprint", NULL };
    static const char *const types[] = {
        "int", "float", "bool", "string", "char", "byte", "void", "map", "set", "stream",
        "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", NULL };
    for (int pass = 0; pass < 2; pass++) {
        Module *mm = pass == 0 ? m : prelude;
        if (!mm || (pass == 1 && (own || m == prelude))) continue;
        ModScope *sc = mm->scope;
        for (int i = 0; i < sc->syms.len; i++) {
            Sym *s = &sc->syms.data[i];
            if (!((kinds >> s->kind) & 1)) continue;
            if ((own || pass == 1) && (s->is_private || s->imported)) continue;
            if (s->kind == SYM_TYPE && s->type == result_decl) continue;     // written `T or E`
            near_try(s->name);
        }
    }
    if (own) return;
    if (kinds & 1) for (int i = 0; funcs[i]; i++) near_try(funcs[i]);
    if (kinds & 2) for (int i = 0; types[i]; i++) near_try(types[i]);
}

// The cases of every enum visible in module `m`.
void near_cases(Module *m) {
    for (int pass = 0; pass < 2; pass++) {
        Module *mm = pass == 0 ? m : prelude;
        if (!mm || (pass == 1 && m == prelude)) continue;
        ModScope *sc = mm->scope;
        for (int i = 0; i < sc->syms.len; i++) {
            Sym *s = &sc->syms.data[i];
            if (s->kind != SYM_TYPE || s->type->kind != D_ENUM || (pass == 1 && s->is_private)) continue;
            for (int k = 0; k < s->type->ncases; k++) near_try(s->type->cases[k].name);
        }
    }
}

// The fields (`what` & 1) and methods (`what` & 2) of a struct, class or interface.
void near_members(Type *t, int what) {
    if (t->kind != TY_STRUCT && t->kind != TY_CLASS && t->kind != TY_INTERFACE && t->kind != TY_ENUM) return;
    TypeInfo *ti = type_info(t);
    if (what & 1) for (int i = 0; i < ti->nfields; i++) near_try(ti->fields[i].name);
    if (what & 2) for (int i = 0; i < ti->nmethods; i++) near_try(ti->methods[i].name);
}

// The methods of a built-in kind of value ("list", "string", "map", "set", ...): the ones
// the compiler knows itself, and the prelude's functions named `kind_...`.
void near_builtin_methods(const char *kind) {
    static const char *const known[][8] = {
        { "list", "push", "pop", "insert", "remove_at", "clear", "contains", NULL },
        { "string", "contains", NULL },
        { "map", "get", "remove", "clear", "contains", NULL },
        { "set", "add", "remove", "clear", "contains", NULL },
        { "stream", "next", NULL },
        { "Atomic", "get", "add", "set", NULL },
        { "Task", "join", NULL },
        { "Channel", "send", "receive", "try_receive", "close", NULL },
    };
    for (size_t r = 0; r < sizeof known / sizeof known[0]; r++)
        if (strcmp(known[r][0], kind) == 0)
            for (int k = 1; known[r][k]; k++) near_try(known[r][k]);
    if (!prelude) return;
    size_t n = strlen(kind);
    ModScope *sc = prelude->scope;
    for (int i = 0; i < sc->syms.len; i++) {
        Sym *s = &sc->syms.data[i];
        if (s->kind == SYM_FUNC && !s->is_private && strncmp(s->name, kind, n) == 0 && s->name[n] == '_') near_try(s->name + n + 1);
    }
}

// Every variable visible here, the fields and methods of the type being written, and the
// values that are reserved words: what a name in an expression could have been.
void near_locals(FnCtx *ctx) {
    bool in_type = false;
    for (FnCtx *c = ctx; c; c = c->outer) {
        for (Scope *s = c->scope; s; s = s->parent)
            for (int i = 0; i < s->vars.len; i++) near_try(s->vars.data[i]->name);
        if (c->this_type) { near_members(c->this_type, 3); in_type = true; }
    }
    near_word("none");
    near_word("true");
    near_word("false");
    if (in_type) near_word("this");
}

// The extra line for a field or method that does not exist: `len(...)` when the name is
// another language's word for the length of a list, string, map or set, and otherwise the
// closest of the names offered since near_start.
const char *member_help(Type *t, const char *name) {
    const char *near = near_help();
    if ((t->kind == TY_LIST || t->kind == TY_EMPTY_LIST || t->kind == TY_STRING || t->kind == TY_MAP || t->kind == TY_SET) &&
        (strcmp(name, "length") == 0 || strcmp(name, "size") == 0 || strcmp(name, "count") == 0 || strcmp(name, "len") == 0))
        return "\nhelp: the number of elements is `len(...)`, as in `len(xs)`";
    if (type_is_or(t)) return "\nhelp: what a case carries is taken out with `case`, as in `case (r) { | Ok(v) => ... | Err(e) => ... }`, or with a method such as `value_or`";
    if (t->kind == TY_ENUM) return "\nhelp: what a case carries is taken out with `case`, as in `case (shape) { | Circle(r) => ... }`";
    return near;
}
