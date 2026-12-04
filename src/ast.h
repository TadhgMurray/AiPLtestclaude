// The syntax tree the parser produces.
#ifndef CSAFE_AST_H
#define CSAFE_AST_H
#include "lexer.h"

typedef struct TypeExpr TypeExpr;
typedef struct Expr Expr;
typedef struct Stmt Stmt;
typedef struct Pat Pat;
typedef struct Arm Arm;
typedef struct Module Module;
typedef struct TypeDecl TypeDecl;
typedef struct FuncDecl FuncDecl;

typedef enum { TE_NAME, TE_LIST, TE_OPT, TE_TUPLE, TE_FUNC, TE_ARRAY } TEKind;
struct TypeExpr {
    TEKind kind;
    Loc loc;
    int tok;              // TE_NAME: built-in keyword token, or 0 for a user type
    const char *name;     // TE_NAME: user type name
    const char *qual;     // TE_NAME: module it is qualified with, or NULL
    TypeExpr **args;      // generic arguments, tuple parts, function parameters
    int nargs;
    TypeExpr *elem;       // TE_LIST, TE_OPT, TE_ARRAY
    int64_t size;         // TE_ARRAY: the length as written, when `size_name` is NULL
    const char *size_name; // TE_ARRAY: the `fixed` global that gives the length
    Loc size_loc;
    TypeExpr *ret;        // TE_FUNC
    bool is_or;           // TE_NAME: `T or E`, the library's `Result` with the arguments T and E
    bool in_parens;       // written in parentheses of its own: `(int or string)`
    char or_misplaced;    // an `or` type written where it needs parentheses: 'a' a type argument,
                          // 'p' the parameter of a function type, 'o' a side of another `or`
};

typedef enum {
    E_INT, E_FLOAT, E_BOOL, E_CHAR, E_STR, E_NONE, E_THIS, E_SUPER, E_IDENT, E_TYPENAME,
    E_UNARY, E_BINARY, E_CMPCHAIN, E_COND, E_CALL, E_INDEX, E_SLICE, E_FIELD, E_TUPLE_FIELD,
    E_LIST, E_BRACES, E_TUPLE, E_STRUCT_LIT, E_LAMBDA, E_COMP, E_RANGE, E_TRY, E_CONVCALL,
    E_QUANT,
    E_CASE,                         // `case (a) { arms }` giving a value
    E_IS,                           // `a is pat`
    E_SPAWN,                        // `spawn call`: `a` is the call
    E_CORE                          // checker only: an expression that is already checked (in `core`)
} EKind;

typedef struct { bool is_expr; const char *text; int len; Expr *e; const char *fmt; } StrPart;
typedef struct { const char *name; TypeExpr *type; Loc loc; bool is_ref; Expr *def; } Param;
typedef struct { const char *v1, *v2; Pat *pat; Loc loc; } ForVars;
typedef struct { ForVars vars; Expr *iter; Expr *cond; } CompClause;

struct Expr {
    EKind kind;
    Loc loc;
    int op;                         // operator token
    uint64_t ival;
    double fval;
    const char *name;               // name, field name
    Expr *a, *b, *c;
    Expr **items; int nitems;       // arguments, elements, map keys, chain operands
    Expr **vals;                    // map values, struct literal values
    const char **names;             // struct literal field names
    bool *refs;                     // per-argument `ref`
    int *ops;                       // comparison chain operators
    TypeExpr **targs; int ntargs;   // explicit generic arguments
    Expr *alt;                      // name[X](...): `[X]` read as an index, where it can be one (see call_targs)
    TypeExpr *texpr;                // conversion target, struct literal type
    StrPart *parts; int nparts;     // text literal
    Param *params; int nparams;     // lambda
    Expr *body_expr; Stmt *body_block;
    CompClause *comps; int ncomps;
    int brace_kind;                 // E_BRACES / E_COMP: 0 list or empty, 1 map, 2 set
    bool open_lo, open_hi;          // slice
    bool is_parallel;               // E_COMP written `parallel [...]`
    void *core;                     // E_CORE
    Pat *pat;                       // E_IS: the pattern, or the first of its alternatives
    Pat **alts; int nalts;          // E_IS: every alternative, `x is 1 | 2`
    Arm *arms; int narms;           // E_CASE
    void *info;                     // E_IS: checker, what the test names (see check_pat.c)
};

typedef enum {
    P_WILD, P_BIND, P_INT, P_CHAR, P_STR, P_BOOL, P_NONE, P_RANGE, P_CASE, P_STRUCT,
    P_CLASS, P_TUPLE, P_LIST, P_AS
} PKind;
struct Pat {
    PKind kind;
    Loc loc;
    const char *name;        // binding, case name, type name
    const char *qual;        // enum or module qualifier for a case
    int64_t lo, hi;          // literal value / range bounds
    bool is_char;
    const char *str; int slen;
    bool bval;
    Pat **subs; int nsubs;
    const char **fields;     // P_STRUCT field names
    int rest;                // P_LIST: position of `..`, or -1
    const char *rest_name;
    Pat *inner;              // P_AS
};

typedef enum {
    S_VARDECL, S_ASSIGN, S_INCDEC, S_IF, S_WHILE, S_FORIN, S_FORC, S_CASE, S_RETURN, S_BREAK,
    S_CONTINUE, S_ASSERT, S_CHECK, S_YIELD, S_BLOCK, S_EXPR, S_PARALLEL, S_LOCK, S_FUNC,
    S_USING                         // `using (decl, ...) body`: the declarations are in `stmts`
} SKind;
// `reduce (name: op)`: op is T_PLUS, T_STAR, T_ANDAND, T_OROR, RD_MIN or RD_MAX
enum { RD_MIN = -1, RD_MAX = -2 };
typedef struct { const char *name; int op; Loc loc; } ReduceVar;
// An arm of a `case`. In a `case` that gives a value, `value` is what the arm gives, or NULL
// when the arm is a statement that leaves (`body`).
struct Arm { Pat **pats; int npats; Expr *guard; Stmt *body; Loc loc; Expr *value; bool must_leave; };
struct Stmt {
    SKind kind;
    Loc loc;
    TypeExpr *texpr; bool is_fixed, is_var; const char *name; Pat *pat; Expr *init;   // S_VARDECL
    Expr **targets; int ntargets; Expr **values; int nvalues; int op;                // S_ASSIGN, S_INCDEC
    Expr *cond; Stmt *then_s, *else_s; Stmt *body;
    Expr **invariants; int ninvariants; Expr *decreases;
    ForVars fv; bool is_ref; Expr *iter;                                             // S_FORIN
    Stmt *init_s, *step_s;                                                           // S_FORC
    Expr *scrut; Arm *arms; int narms;                                               // S_CASE
    Expr *expr; bool is_tail;                                                        // S_RETURN, S_EXPR, S_YIELD
    bool tail_if_call;                                                               // S_RETURN made from an arm of `tail return case`
    Expr *msg;                                                                       // S_CHECK
    Stmt **stmts; int nstmts;                                                        // S_BLOCK
    Loc end_loc;                                                                     // S_BLOCK closing brace
    bool is_parallel; ReduceVar *reduces; int nreduces;                              // S_FORIN written `parallel for`
    FuncDecl *fn;                                                                    // S_FUNC: a function declared in a block
};

// A type placeholder of the library, `T`, or (checker) the type of a parameter written without
// one, worked out at each call: then `param` is the parameter's name.
typedef struct { const char *name; const char *param; Loc loc; bool said; } TParam;   // `said`: an error about it was given

struct FuncDecl {
    const char *name;
    Loc loc;
    TParam *tparams; int ntparams;     // listed in `[ ]`, or (checker) implied by the signature
    bool listed;                       // the placeholders were written as a list
    Param *params; int nparams;
    TypeExpr *ret;                     // NULL: left out, worked out from the body's `return`s
    Expr **requires; int nrequires;
    Expr **ensures; int nensures;
    Expr *decreases;
    Stmt *body;                 // block body, or NULL
    Arm *arms; int narms;       // body written by cases
    Loc end_loc;
    bool is_strict, is_private, is_override, is_ctor, is_sig;
    bool is_abstract;           // a method of a class declared with `;` instead of a body
    TypeDecl *owner;
    Module *module;
    void *insts;                // checker: instantiations
    bool is_lib;                // declared in the standard library
    int foreign;                // 0, or FOREIGN_C / FOREIGN_CPP for a declaration in a foreign import
    const char *recv_type;      // foreign method: the type it belongs to
    const char *tmpl;           // foreign: the expression to write instead of a plain call, or NULL
    void *import;               // foreign: the ImportDecl it came from
    // a test block, `test "name" [stops ["text"]] { ... }`: a function the program does not call
    bool is_test, test_stops;
    const char *test_name;      // the name as written, without the quotes
    const char *test_stop_text; // `stops "text"`: the stop's message must contain it, or NULL
    struct TypeDecl *cond_of;   // the condition of a type, `type Name = T where c;`, as a function of `value`
    Param *inputs; int ninputs; // `test "name" for (int[] xs, int x)`: made up for each run, at the start of the body
    // for `csafe doc`
    const char *doc;            // the `///` lines before it, or NULL
    Loc start, sig_end;         // its first token, and the `{` or `;` after its signature
};

typedef struct {
    const char *name; TypeExpr *type; Expr *def; Loc loc;
    bool is_private, is_fixed, is_weak;
    const char *doc; Loc start, sig_end;
} FieldDecl;
typedef struct { const char *name; Loc loc; FieldDecl *fields; int nfields; } CaseDecl;

typedef enum { D_STRUCT, D_CLASS, D_ENUM, D_FOREIGN, D_ALIAS } TDKind;
struct TypeDecl {
    TDKind kind;
    const char *name;
    Loc loc;
    bool is_private;
    TParam *tparams; int ntparams;
    TypeExpr **supers; int nsupers;
    FieldDecl *fields; int nfields;
    FuncDecl **methods; int nmethods;
    FuncDecl **ctors; int nctors;
    Expr **invariants; int ninvariants;
    CaseDecl *cases; int ncases;
    Module *module;
    void *insts;                // checker: instantiated types
    int foreign;                // D_FOREIGN: FOREIGN_C or FOREIGN_CPP
    const char *foreign_raw;    // D_FOREIGN: the type as the foreign language writes it
    void *import;               // D_FOREIGN: the ImportDecl it came from
    // D_ALIAS, `type Name = T;` or `type Name = T where cond;`
    TypeExpr *alias_of;         // the type it names
    Expr *cond;                 // the condition on `value`, or NULL
    const char *cond_text;      // checker: the condition as written
    Loc cond_start, cond_end;   // where it is: its first token, and the `;` after it
    FuncDecl *cond_fn;          // checker: the condition as a function `bool (T value)`
    int alias_state;            // checker: 1 while it is being resolved, 2 once it is known to be sound
    bool alias_bad;             // checker: an error was reported about it
    void *alias_type;           // checker: what it resolves to, when it has no placeholders
    const char *doc; Loc start, sig_end;    // for `csafe doc`: as in FuncDecl
};

typedef struct {
    const char *name; Loc loc; TypeExpr *type; Expr *init;
    bool is_fixed, is_private;
    Module *module;
    void *var;                  // checker
    const char *doc; Loc start, sig_end;    // for `csafe doc`: as in FuncDecl
} GlobalDecl;

enum { FOREIGN_NONE, FOREIGN_PYTHON, FOREIGN_C, FOREIGN_CPP };
typedef struct { const char *name; const char *raw; Loc loc; void *type; } ForeignType;
typedef struct {
    Loc loc;
    const char **path; int npath;
    const char *alias;
    const char **names; int nnames;   // `import a, B from m;`
    Module *target;                    // checker
    int foreign;                       // FOREIGN_*
    const char **headers; int nheaders;
    const char **links; int nlinks;
    ForeignType *ftypes; int nftypes;
    FuncDecl **ffuncs; int nffuncs;
    bool lib_only;                     // looked for only in the standard library (the inputs of tests)
} ImportDecl;

struct Module {
    const char *name;
    const char *path;
    int file;
    ImportDecl *imports; int nimports;
    FuncDecl **funcs; int nfuncs;
    TypeDecl **types; int ntypes;
    GlobalDecl **globals; int nglobals;
    FuncDecl **tests; int ntests;   // the test blocks, in the order written
    bool is_lib;
    void *scope;                // checker
};

Module *parse_file(int file, const char *name, bool is_lib);
#endif
