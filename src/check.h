// Internal interfaces of the checker (shared by the check_*.c files).
#ifndef CSAFE_CHECK_H
#define CSAFE_CHECK_H
#include "core.h"

typedef struct TBind { const char *name; Type *type; struct TBind *next; } TBind;

typedef enum { SYM_FUNC, SYM_TYPE, SYM_GLOBAL, SYM_MODULE } SymKind;
typedef struct {
    const char *name;
    SymKind kind;
    FuncDecl *func;
    TypeDecl *type;
    CVar *global;
    Module *module;
    bool imported;
    bool is_private;
} Sym;
typedef struct { VEC(Sym) syms; } ModScope;

typedef struct Scope {
    struct Scope *parent;
    VEC(CVar *) vars;
    int narrow_mark;
} Scope;

typedef struct { uint64_t assigned[4]; uint64_t maybe[4]; bool dead; } Flow;
typedef struct { CVar *var; Type *prev; bool unhide; } Narrow;   // unhide: a name from `is` made visible
typedef VEC(CStmt *) StmtVec;
typedef struct { CVar *var; int loop_depth; Loc loc; } UsingRes;   // a resource a `using` block closes

typedef struct FnCtx {
    struct FnCtx *outer;       // enclosing function, for a lambda
    Func *fn;
    Module *mod;
    Scope *scope;
    TBind *tbinds;
    Type *this_type;
    CVar *this_var;
    Type *ret_type;            // NULL while a lambda's result type is still unknown
    bool ret_unknown;
    StmtVec *out;
    Flow flow;
    int nda;
    VEC(Narrow) narrows;
    int loop_depth;
    bool break_seen;
    bool in_ctor;
    bool in_contract;
    bool in_global_init;
    CVar *result_var;          // `result` inside ensures
    VEC(CVar *) cap_outer;     // lambda: variables captured from outside
    VEC(CVar *) cap_inner;     // and its private copies of them
    VEC(CExpr *) cap_init;     // how each copy is filled in when the lambda is created
    CVar **field_proxy;        // constructor: tracks which fields have a value
    int nfield_proxy;
    bool is_task;              // the body of a parallel loop or block: outer variables are reached in place
    int task_loop_depth;       // loop depth of the task's own body
    int lock_depth;            // how many `lock` bodies enclose this point
    VEC(UsingRes) usings;      // what the `using` blocks around this point close, innermost last
    bool allow_quant;          // inside a contract, `assert` or `check`: `forall` and `exists` may be used
    Expr **old_exprs;          // `old(e)` calls in the function's `ensures` ...
    CVar **old_vars;           // ... and the variables holding what e was on entry
    int nold;
    CVar *dec0;                // the `decreases` measure as it was on entry
    CVar *self_fn;             // a nested function: the name it calls itself by
    Expr **class_inv;          // method of a class: the class's invariants, tested on the way in and out
    int nclass_inv;
    int case_loops;            // in an arm of a `case` that gives a value: 1 + the loop depth outside it, else 0
} FnCtx;

extern Module *prelude;

// ---- check_decl.c
// Names to offer when one is not found (between near_start and near_help, see util.h).
void near_syms(Module *m, int kinds, bool own);     // kinds: bit 0 functions, 1 types, 2 globals, 3 modules
void near_cases(Module *m);
void near_members(Type *t, int what);               // what: bit 0 fields, bit 1 methods
void near_builtin_methods(const char *kind);
void near_locals(FnCtx *ctx);
const char *member_help(Type *t, const char *name);     // ends the search: the closest name, or `len(...)`
Sym *mod_lookup(Module *m, const char *name);
Sym *mod_lookup_own(Module *m, const char *name);
Type *resolve_type(Module *m, TBind *tb, TypeExpr *te);
bool core_const_int(CExpr *e, int64_t *out);                // a whole number known when compiling
CExpr *array_to_list(FnCtx *ctx, CExpr *a, Loc loc);
CExpr *list_to_array(FnCtx *ctx, CExpr *l, Type *arr, Loc loc);
bool const_int_expr(Module *m, Expr *e, int64_t *out, int depth);
TBind *type_tbinds(Type *t, TBind *next);
TBind *func_tbinds(Func *f);
Func *func_instance(FuncDecl *d, Type **targs, int n);
Func *method_instance(Type *owner, FuncDecl *d, Type **targs, int n);
Func *new_lambda_func(FnCtx *ctx, Expr *lam);
Func *new_nested_func(FnCtx *ctx, FuncDecl *d);
bool nested_placeholder(FnCtx *ctx, FuncDecl *d, const char **name, Loc *loc);
void check_nested_func(FnCtx *ctx, Stmt *s);
void note_nested_elsewhere(FnCtx *ctx, const char *name);
void ensure_checked(Func *f);
Method *find_method(Type *t, const char *name);
Field *find_field(Type *t, const char *name, int *index);
FuncDecl *prelude_func(const char *name);
CExpr *text_repeat(FnCtx *ctx, CExpr *s, CExpr *n, Loc loc);
bool find_case(Module *m, const char *name, const char *qual, Type *expected, TypeDecl **decl, int *idx, Loc loc, bool quiet);
Type *nominal_template(TypeDecl *d, Type ***params);
void func_template(FuncDecl *d, Type *owner, Type ***tparams, Type ***params, Type **ret);
bool type_is_ordered(Type *t);
bool type_is_hashable(Type *t);
int builtin_iface(const char *name);                 // BI_* for the old names `Ordered`, `Add`, ..., or -1
const char *bi_name(int bi);
const char *bi_method(int bi);                       // `less`, `add`, ..., `get`, `items`, `len`, `contains`, `to_text`
const char *bi_form(Type *t, int bi);                // how the method is written, as in `bool less(Money other)`
bool type_is_user(Type *t);                          // a struct, class or enum of the program
bool type_provides(Type *t, int bi);                 // has a method of the name the ability goes by
Func *bi_func(Type *t, int bi, bool setter);         // that method when it has the form (`set` of `get` with setter), or NULL
Func *bi_use(Type *t, int bi, Loc loc);              // the same, with an error at loc for a method of the name but not the form
Func *bi_use_set(Type *t, Func *get, Loc loc);       // `set`, with an error at loc when it does not fit `get`
const char *bi_use_text(int bi);                     // what the ability gives, as `+` or `len(...)`
const char *bi_hint(Type *t, int bi, const char *gives);   // a help line for a use the type does not provide, or ""
int bi_of_operator(int tok);                         // BI_ADD for `+`, ..., or -1
bool func_ret_known(Func *f, Func *by, Loc loc);   // works out a return type that was left out; false with an error
void set_func_ret(Func *f, Type *t);
extern Func *checking_fn;
extern bool probing;                      // checking a function nothing calls, without its types                 // the function whose body is being checked
int next_id(void);

// ---- check_stmt.c
CExpr *wrap_decreases(FnCtx *ctx, CExpr *call, Loc loc);
void check_func(Func *f);
void ctx_init(FnCtx *ctx, Func *f, Module *m, FnCtx *outer);
void push_scope(FnCtx *ctx);
void pop_scope(FnCtx *ctx);
CVar *declare_local(FnCtx *ctx, const char *name, Type *type, Loc loc, bool is_fixed, bool has_init);
CVar *new_tmp(FnCtx *ctx, Type *type);
CVar *lookup_local(FnCtx *ctx, const char *name, FnCtx **owner);
void check_name_free(FnCtx *ctx, const char *name, Loc loc);
void emit(FnCtx *ctx, CStmt *s);
void emit_exit_checks(FnCtx *ctx, CVar *result);
CStmt *cs_new(CSKind k, Loc loc);
CStmt *cs_let(CVar *v, CExpr *e, Loc loc);
CStmt *cs_expr(CExpr *e);
CStmt *cs_assign(CExpr *target, CExpr *e, Loc loc);
CStmt *cs_check(CExpr *cond, int stop, CExpr *msg, Loc loc);
void check_body_stmts(FnCtx *ctx, Stmt *s, StmtVec *out);   // a statement in its own scope
void check_stmt(FnCtx *ctx, Stmt *s);
Flow flow_merge(Flow a, Flow b);
void da_assign(FnCtx *ctx, CVar *v, Loc loc);
void push_narrow(FnCtx *ctx, CVar *v, Type *t);
bool type_is_closable(Type *t);            // provides the prelude's `Closable`
// Emit the `close()` calls of the `using` resources a way out leaves: those declared at
// loop depth `min_depth` or deeper (0 for a `return`), innermost first.
void emit_using_closes(FnCtx *ctx, int min_depth);
void warn_unclosed(Func *f);               // locals of a `Closable` type that nothing closes
void pop_narrows(FnCtx *ctx, int mark);
void narrow_from_cond(FnCtx *ctx, Expr *cond, bool truth);
bool stmts_diverge(CStmt **s, int n);

// ---- check_expr.c
CExpr *ce_new(CEKind k, Type *t, Loc loc);
CExpr *ce_var(CVar *v, Loc loc);
CExpr *ce_int(int64_t v, Type *t, Loc loc);
CExpr *ce_bool(bool v, Loc loc);
CExpr *ce_str(const char *s, int len, Loc loc);
CExpr *ce_intr(int op, Type *t, Loc loc, int nargs, ...);
CExpr *ce_bin(int op, CExpr *a, CExpr *b, Type *t, Loc loc);
CExpr *ce_cmp(int op, CExpr *a, CExpr *b, Loc loc);
CExpr *ce_not(CExpr *a);
CExpr *ce_and(CExpr *a, CExpr *b);
CExpr *ce_field(CExpr *a, int index, Type *t, Loc loc);
CExpr *field_read(CExpr *a, int index, Type *t, Loc loc);
CExpr *ce_index(CExpr *a, CExpr *i, Type *t, bool checked, Loc loc);
CExpr *ce_block(StmtVec stmts, CExpr *value, Type *t, Loc loc);
CExpr *ce_copy(CExpr *e);
CExpr *check_expr(FnCtx *ctx, Expr *e, Type *expected);
CExpr *check_expr_to(FnCtx *ctx, Expr *e, Type *to, const char *what);
CExpr *coerce(FnCtx *ctx, CExpr *e, Type *to, Loc loc, const char *what);
CExpr *check_cond(FnCtx *ctx, Expr *e, const char *what);
CExpr *check_place(FnCtx *ctx, Expr *e, bool for_write, const char *what);
CExpr *read_var(FnCtx *ctx, CVar *v, FnCtx *owner, Loc loc);
CExpr *stabilize_place(FnCtx *ctx, CExpr *place);
CExpr *to_tmp(FnCtx *ctx, CExpr *e);                       // evaluate once into a temporary
CVar *place_root(CExpr *place);
bool place_through_object(CExpr *place);
Type *unify_types(Type *a, Type *b);
bool is_pure(CExpr *e);
CExpr *show_expr(FnCtx *ctx, CExpr *e, Loc loc);            // text form of a value

CExpr *binary_values(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc);
Type *user_operand_type(Type *lt, int tok);                // the type the right side of `lt tok ...` must have, when `lt` is a user's type that provides the operator
bool user_index_target(FnCtx *ctx, Expr *target, CExpr **recv, CExpr **key, Expr **rest);
CExpr *try_coerce(FnCtx *ctx, CExpr *e, Type *to);
bool cond_free(Type *from, Type *to);
const char *a_type(Type *t);                // "a `Pos`", "an `Index`"       // a `from` is a `to` as it is (SPEC 5.6)
CExpr *strip_cond(CExpr *e);                // looked at as the type its condition is on
bool require_writable(FnCtx *ctx, CExpr *place, Loc loc, const char *what, bool direct);
bool map_change(FnCtx *ctx, CExpr *place);       // `m[k]` about to be changed: a missing key gets the empty value first
CExpr *place_expr(FnCtx *ctx, Expr *e, bool final);
CExpr *field_access(FnCtx *ctx, CExpr *base, const char *name, Loc loc);
CExpr *resolve_this(FnCtx *ctx, Loc loc, FnCtx **method_ctx);
bool expr_mentions(Expr *e, const char *name);

// ---- check_call.c
CExpr *call_method_values(FnCtx *ctx, CExpr *recv, const char *name, CExpr **args, int nargs, Loc loc);
CExpr *check_call(FnCtx *ctx, Expr *e, Type *expected);
CExpr *check_typename(FnCtx *ctx, Expr *e, Type *expected);
CExpr *check_struct_lit(FnCtx *ctx, Expr *e, Type *expected);
CExpr *check_lambda(FnCtx *ctx, Expr *e, Type *expected);
CExpr *check_comp(FnCtx *ctx, Expr *e, Type *expected);
CExpr *check_try(FnCtx *ctx, Expr *e);
CExpr *check_conv(FnCtx *ctx, Expr *e);
CExpr *range_step(FnCtx *ctx, Expr *step_ast, int *sign);   // the step of `a..b by s`, worked out once
void lower_forin(FnCtx *ctx, ForVars *fv, Expr *iter, bool is_ref, Loc loc, void (*body)(FnCtx *, void *), void *arg);
void ctor_after_super(FnCtx *ctx, Loc loc);

// ---- check_par.c
void check_parallel_for(FnCtx *ctx, Stmt *s);
void check_parallel_block(FnCtx *ctx, Stmt *s);
CExpr *check_parallel_comp(FnCtx *ctx, Expr *e, Type *expected);
void check_lock(FnCtx *ctx, Stmt *s);
CExpr *check_spawn(FnCtx *ctx, Expr *e);                 // `spawn call`
// Whether a value of type t may be given to another thread. If not, says why at `loc`: `what` names the value.
bool type_sendable(Type *t, Loc loc, const char *what);
CExpr *py_attempt(FnCtx *ctx, Expr *call);
void note_contract_cond(CExpr *c, const char *what);     // to be tested later: a contract must not change anything
void note_ctor_this_use(Type *cls, Loc loc);
void ctor_this_used(FnCtx *ctx, Loc loc);                // `this` used as a whole value: in a constructor the object must be complete
void check_parallel_regions(void);       // after the whole program is checked: do tasks collide?
CVar *capture_by_ref(FnCtx *ctx, CVar *v, FnCtx *owner, Loc loc);
typedef struct { Expr *e; int k; CVar *out, *pos; CExpr *init; Type *want_elem, *want_val; bool failed; } CompState;
extern int64_t forin_count;       // set by lower_forin: how many times its loop runs when that is known when compiling, else -1
void comp_body(FnCtx *ctx, void *arg);

// ---- check_foreign.c
void register_foreign(Module *m, void (*declare)(Module *, Sym, Loc));
void check_foreign_signature(Func *f);
bool py_convertible(Type *t);
CExpr *py_from(FnCtx *ctx, CExpr *e, Loc loc);
CExpr *py_coerce(FnCtx *ctx, CExpr *e, Type *to);
CExpr *py_attr(CExpr *base, const char *name, Loc loc);
CExpr *py_call(FnCtx *ctx, CExpr *callee, Expr *call);
CExpr *py_binary(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc);
bool py_assign(FnCtx *ctx, Stmt *s);
bool py_starts_in(FnCtx *ctx, Expr *e);

// ---- check_pat.c
// Match `subject` (already evaluated; a variable) against the arms. `cv` is NULL for a
// `case` statement, and describes where the value goes for a `case` that gives one.
typedef struct CaseValue CaseValue;
void check_arms(FnCtx *ctx, CExpr *subject, Arm *arms, int narms, Loc loc, const char *what, CaseValue *cv);
CExpr *check_case_expr(FnCtx *ctx, Expr *e, Type *expected);      // `case (x) { | P => value; ... }`
CExpr *check_is(FnCtx *ctx, Expr *e);                              // `x is P`
void narrow_is(FnCtx *ctx, Expr *e, bool truth);                   // what `x is P` being `truth` makes known
CVar *lookup_hidden(FnCtx *ctx, const char *name);                 // a name from `is` that is not known here
// A pattern that must always match, used in declarations and `for`.
void bind_pattern(FnCtx *ctx, Pat *p, CExpr *value, bool fixed);
#endif
