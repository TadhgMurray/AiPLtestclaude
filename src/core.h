// Types and the typed, desugared program ("core") that the checker produces
// and the code generators consume.
#ifndef CSAFE_CORE_H
#define CSAFE_CORE_H
#include "ast.h"

typedef struct Type Type;
typedef struct TypeInfo TypeInfo;
typedef struct Func Func;
typedef struct CVar CVar;
typedef struct CExpr CExpr;
typedef struct CStmt CStmt;

typedef enum {
    TY_ERROR, TY_VOID, TY_BOOL,
    TY_INT, TY_I8, TY_I16, TY_I32, TY_U8, TY_U16, TY_U32, TY_U64,   // TY_INT is i64, TY_U8 is byte
    TY_FLOAT, TY_F32, TY_CHAR, TY_STRING,
    TY_LIST, TY_MAP, TY_SET, TY_TUPLE, TY_OPT, TY_FUNC, TY_STREAM, TY_RANGE,
    TY_STRUCT, TY_CLASS, TY_ENUM,
    TY_PARAM,          // a type placeholder that is not bound yet
    TY_NONE,           // `none` before it meets a T?
    TY_EMPTY_LIST,     // `[]` before its element type is known
    TY_EMPTY_BRACES,   // `{}` before it is known to be a map or a set
    TY_MUTEX,          // Mutex[T]: a value only one task at a time can reach
    TY_ATOMIC,         // Atomic[int]: a counter safe to use from any task
    TY_FOREIGN,        // a type from a C or C++ import; `decl` says which
    TY_PY,             // a value that lives in Python
    TY_WEAK,           // how a `weak C?` field is stored: a cell that forgets the object when it is gone
    TY_ARRAY,          // T[N]: exactly `alen` elements of `elem`, stored inline
    TY_TASK,           // Task[T]: the result of a spawned call, to wait for (`elem` is void for a call that gives nothing)
    TY_CHANNEL,        // Channel[T]: a queue of values between threads
} TyKind;

struct Type {
    TyKind kind;
    int id;
    Type *elem;               // list, array, set, optional, stream; key of a map
    int64_t alen;             // TY_ARRAY: how many elements
    Type *val;                // value of a map
    Type **args; int nargs;   // tuple parts, function parameters, generic arguments
    Type *ret;                // function result
    TypeDecl *decl;           // struct, class, enum
    const char *name;         // TY_PARAM
    TypeInfo *info;
    Type *next;               // intern chain
    int managed;              // 0 unknown, 1 no, 2 yes: holds counted storage
    int emit_state;           // code generator
    const char *text;         // cached display form
    // A type with a condition, `type Index = int where value >= 0`: the same shape as `base`
    // (the fields above are copied from it), with `cdecl` saying which condition holds.
    TypeDecl *cdecl;          // the `type` declaration, or NULL for every other type
    Type *base;               // the type the condition is on
    Type **cargs; int ncargs; // the declaration's type arguments
    Func *cond_fn;            // `bool (base value)`: the condition, as a function
    Type *erased;             // cached type_erase
};

typedef struct {
    const char *name;
    Type *type;
    FieldDecl *decl;
    Type *owner;              // class that declares it (for inherited fields)
    bool is_fixed, is_private, is_weak;
} Field;

typedef struct { const char *name; int tag; Field *fields; int nfields; CaseDecl *decl; } Case;

typedef struct {
    const char *name;
    FuncDecl *decl;
    Type *owner;              // type whose declaration holds the method
    int slot;                 // position in the class's method table, or -1
    Func *impl;               // the method as instantiated for `owner` (non-generic methods)
} Method;

struct TypeInfo {
    int state;                // 0 not resolved, 1 being resolved, 2 resolved
    Field *fields; int nfields;
    Case *cases; int ncases;
    Type *parent;
    Method *methods; int nmethods;
    Func **vtable; int nvtable;
    Func **ctors; int nctors;
    bool has_payload;         // enum: some case carries data
    bool is_ordered;          // has a usable `compare`
    Func *compare;
    Type **subclasses; int nsubclasses;
    bool body_checked;
    Func *order_fn;           // has `bool less(T other)`: the library's `__order` for this type, giving -1, 0 or 1
    Func *text_fn;            // has `string to_text()`: the library's `__text` for this type, giving its `to_text()`
    Method *abstract;         // class: the first of its methods that has no body (declared with `;`), or NULL
};

// The built-in abilities: a struct, class or enum takes part in the operators, `for`, `len`,
// `in` and printing by having the method of the name that goes with each (bi_method).
enum { BI_ORDERED, BI_ADD, BI_SUB, BI_MUL, BI_DIV, BI_REM, BI_NEG, BI_INDEXED, BI_ITERABLE, BI_SIZED, BI_CONTAINER, BI_PRINTABLE, BI_COUNT };

struct CVar {
    const char *name;
    const char *cname;
    Type *type;
    int id;
    Loc loc;
    Func *fn;                 // function that declares it
    bool is_ref;              // `ref` parameter, or a struct method's `this`: held as a pointer
    bool is_param, is_global, is_this, is_tmp;
    bool is_fixed;
    bool mutated;             // changed after it got its first value
    bool has_init;
    bool locked;              // being looped over: cannot be changed
    bool used;
    bool is_field_proxy;      // constructor: stands for a field of `this`
    bool is_snapshot;         // a `for` loop's private view of what it goes through
    bool unique;              // code generator: its storage is never shared, so changing it needs no copy test
    bool par_written;         // parallel task: its copy of an outer variable that the task changes
    bool fresh_stream;        // holds a stream made right here, which nothing else can reach
    bool hidden;              // named by `x is P`, where that test is not known to be true: cannot be used
    int pat_group;            // declared by the same `var` pattern as the others with this number, or 0
    int da;                   // assigned-before-use slot, or -1
    int loop_depth;           // how many loops enclose its declaration
    Type *narrowed;           // T when a T? is known not to be none
    CExpr *alias;             // `for ref x in xs`: the element x stands for
    GlobalDecl *gdecl;
    CExpr *ginit;
    Module *module;
    const char *stop_name;    // a temporary a stop may show: how its note names it (`result`, `old(n)`)
    bool is_measure;          // the `decreases` measure as it was before: a stop's note says "the measure was ..."
    bool is_using;            // declared by `using`, which closes it on every way out of its block
    Func *nested_fn;          // the name of a function declared in a block: that function
};

typedef enum {
    CE_INT, CE_FLOAT, CE_BOOL, CE_STR, CE_NONE,
    CE_VAR, CE_FIELD, CE_TUPLE_GET, CE_INDEX, CE_MAP_GET, CE_OPT_GET, CE_ENUM_GET,
    CE_UNOP, CE_BINOP, CE_CMP, CE_AND, CE_OR, CE_NOT, CE_COND,
    CE_CALL, CE_CALL_VIRT, CE_CALL_CLOSURE, CE_INTR,
    CE_LIST, CE_MAP, CE_SET, CE_TUPLE, CE_STRUCT, CE_ENUM, CE_NEW,
    CE_CLOSURE, CE_FUNCREF,
    CE_CONV, CE_OPT_WRAP, CE_OPT_HAS, CE_ENUM_TAG, CE_IS, CE_DOWNCAST, CE_UPCAST,
    CE_BLOCK, CE_STRBUILD, CE_RANGE, CE_SLICE,
    CE_ARRAY               // an array made from its elements (`args`); with `index` 1, from `args` repeated to fill it
} CEKind;

typedef enum { OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_MOD, OP_SHL, OP_SHR, OP_BAND, OP_BOR, OP_BXOR,
               OP_NEG, OP_BITNOT, OP_EQ, OP_NE, OP_LT, OP_LE, OP_GT, OP_GE } COp;

typedef enum {
    I_LEN, I_LIST_PUSH, I_LIST_POP, I_LIST_INSERT, I_LIST_REMOVE_AT, I_LIST_CLEAR, I_LIST_CONCAT,
    I_LIST_REPEAT, I_LIST_CONTAINS, I_LIST_LAST,
    I_STR_CONCAT, I_STR_CONTAINS, I_STR_DECODE, I_STR_CHARLEN, I_STR_FROM_BYTES, I_STR_BYTES,
    I_STR_FROM_CHAR, I_STR_CMP,
    I_MAP_HAS, I_MAP_GETOPT, I_MAP_SET, I_MAP_REMOVE, I_MAP_CLEAR, I_MAP_CAP, I_MAP_LIVE,
    I_MAP_KEY_AT, I_MAP_VAL_AT,
    I_SET_ADD,
    I_RANGE_HAS,
    I_PRINT, I_WRITE, I_READ_LINE, I_PARSE_INT, I_PARSE_FLOAT, I_ABS,
    I_EPRINT,              // (text): print it and a line end to standard error
    I_READ_ALL,            // (): the rest of standard input, as text
    I_CMATH,               // sval names a C function taking and giving doubles
    I_EXIT, I_ARGS, I_CLOCK, I_ENV, I_READ_FILE, I_WRITE_FILE, I_RANDOM,
    I_STREAM_NEXT,         // the next value of a stream as a T?, none when it is finished
    I_PAR_FOR,             // (n, task): run task(lo, hi, chunk) over 0..n on the worker threads
    I_PAR_RUN,             // (list of tasks): run each once, at the same time
    I_PAR_CHUNKS,          // (n): how many chunks I_PAR_FOR splits n passes into
    I_LIST_UNIQUE,         // (place): make the list's storage private before tasks write its elements
    I_LIST_EXTEND,         // (place, list): add all of the list's elements at the end
    I_MUTEX_NEW, I_ATOMIC_NEW, I_ATOMIC_ADD, I_ATOMIC_GET, I_ATOMIC_SET,
    I_SPAWN,               // (task function): run it on a thread of its own, and go on
    I_TASK_NEW,            // (): a Task of the expression's type, with no result yet
    I_TASK_PUT,            // (task [, value]): the result is in; whoever waits for it may go on
    I_TASK_JOIN,           // (task): wait for the result, and give a copy of it
    I_CHAN_NEW,            // (room): a Channel of the expression's type
    I_CHAN_SEND,           // (channel, value): waits while the channel is full
    I_CHAN_RECEIVE,        // (channel): the next value as a T?, waiting for one; none when it is closed and empty
    I_CHAN_TRY,            // (channel): the same without waiting; none when nothing is there
    I_CHAN_CLOSE,          // (channel)
    I_SLEEP, I_NOW, I_SEED, I_LIST_DIR, I_APPEND_FILE, I_FILE_EXISTS, I_REMOVE_FILE,
    // files and programs, through the system's numbers for them (lib/fs.csafe, lib/process.csafe)
    I_FD_OPEN, I_FD_READ, I_FD_WRITE, I_FD_WRITE_TEXT, I_FD_SEEK, I_FD_TELL, I_FD_SYNC, I_FD_CLOSE,
    I_OS_ERROR,            // why the last of those failed, in the system's words
    I_MAKE_DIR, I_PROC_RUN, I_PROC_START, I_PROC_WAIT,
    I_WEAK_NEW,            // (C?): the weak cell for that object
    I_WEAK_GET,            // (cell): the object as a C?, none once it is gone
    I_FOREIGN,             // inside a foreign function's wrapper: the call itself, with the wrapper's parameters
    I_CPP_NEW,             // a C++ object of the expression's type, built with no arguments
    I_PY_IMPORT,           // sval names the module
    I_PY_GETATTR, I_PY_SETATTR,    // (obj [, value]); sval names the attribute
    I_PY_CALL,             // (callable, args...)
    I_PY_GETITEM, I_PY_SETITEM,    // (obj, key [, value])
    I_PY_TO,               // (py): converted, with a test, to the expression's type
    I_PY_FROM,             // (value): a Python copy of a CSafe value
    I_PY_BINOP,            // (a, b); ival is the COp
    I_PY_CMP,              // (a, b); ival is the COp; gives bool
    I_PY_LEN, I_PY_ITER, I_PY_NEXT,
    I_PY_ATTEMPT,          // (task): run it; none, or the text of the Python error that stopped it
    I_COUNT
} Intr;

typedef enum {
    STOP_CHECK, STOP_ASSERT, STOP_REQUIRES, STOP_ENSURES, STOP_INVARIANT, STOP_UNREACHABLE, STOP_DECREASES,
    STOP_STEP,             // the step of `a..b by s` is 0
    STOP_REPEAT,           // `s * n`, `s.repeat(n)` with n negative
    STOP_CHAR_START,       // `s.char_at(i)` with i inside a character
    STOP_TYPE              // a value becoming a type with a condition: `e` calls the condition, `msg` names the type
} StopKind;
// A CE_BLOCK that works out `forall (var in args[0]..args[1]) args[2]` (QUANT_ALL) or `exists` (QUANT_ANY)
// carries the parts in `index`, `var` and `args`, for the prover; the statements run the loop.
enum { QUANT_ALL = 1, QUANT_ANY = 2 };
// A CE_BLOCK with this in `index` wraps a recursive call: its statements test `decreases`, its value is the call.
enum { DEC_WRAP = 3 };
// A CE_BLOCK with this in `index` gives the names of `x is P` their values; its statements only
// read parts of the value matched, so the prover may take them as known wherever the test holds.
enum { PAT_BIND = 4 };

struct CExpr {
    CEKind kind;
    Type *type;
    Type *full;               // the type with its condition, where `type` is only what the condition is on (see check_expr)
    Loc loc;
    int op;                   // COp or Intr
    int64_t ival;
    double fval;
    const char *sval; int slen;
    CVar *var;
    CExpr *a, *b, *c;
    CExpr **args; int nargs;
    bool *refs;
    Func *fn;
    Type *type2;              // CE_IS: class tested for
    int index, index2;        // field / case / slot numbers
    CStmt **stmts; int nstmts;   // CE_BLOCK
    const char **fmts;        // CE_STRBUILD
    bool checked;             // carries an obligation that must be tested at run time unless proved
    bool proved;              // the prover showed the obligation always holds
    bool wrapping;            // +% -% *%
    bool by_copy;             // CE_CALL: receiver or ref argument is copied in and out
    bool place_read;          // the read of the target inside `target op= value`
    bool no_cow;              // CE_INDEX in a parallel task: the list was made private before the tasks started
    bool use_note;            // a call that an operator on a user's type stands for
    unsigned char req_shown;  // a call: 1 when the prover showed the callee's `requires` here, 2 when it could not
    bool par_check;           // CE_INDEX in a parallel task: must lie in the task's own stripe, var * c <= index < var * c + c
    bool par_proved;
    // CE_MAP_GET through which the entry is changed: the value a missing key gets first
    // (SPEC 4.5). It changes nothing and calls nothing; it is worked out only when the key is
    // missing. NULL for a read, which stops on a missing key.
    CExpr *empty;
};

typedef enum {
    CS_EXPR, CS_LET, CS_ASSIGN, CS_IF, CS_LOOP, CS_BREAK, CS_CONTINUE, CS_RETURN, CS_TAILCALL,
    CS_BLOCK, CS_CHECK, CS_UNREACHABLE,
    CS_YIELD,              // generator: hand back `e` and pause here
    CS_LOCK                // lock (e) as var { body }
} CSKind;

struct CStmt {
    CSKind kind;
    Loc loc;
    CVar *var;
    CExpr *e;
    CExpr *target;
    CStmt **body; int nbody;
    CStmt **els; int nels;
    CStmt **step; int nstep;
    int stop;                 // StopKind for CS_CHECK
    CExpr *msg;
    bool proved;              // CS_CHECK: shown to always hold
    bool compound;            // CS_ASSIGN made from `target op= value`
};

struct Func {
    const char *name;
    const char *cname;
    int id;
    FuncDecl *decl;           // NULL for a lambda; set for a nested function, which is a lambda with a name
    Expr *lambda;
    Module *module;
    Type *owner;              // type a method belongs to
    Type **targs; int ntargs;
    CVar **params; int nparams;
    CVar *this_var;
    Type *ret;
    Type *ftype;              // as a function value type
    CStmt **body; int nbody;
    int state;                // 0 declared, 1 being checked, 2 checked
    bool is_method, is_ctor, is_lambda;
    bool is_virtual;          // called through the class's method table
    int slot;
    bool mutates_this;        // struct method that changes its struct
    bool has_self_tail;
    CVar **captures; int ncaptures;   // lambda: its private copies of captured variables
    Func *outer;              // lambda: enclosing function
    Loc inst_at;              // a copy for worked-out types: the call that chose them
    Func *inst_by;            // ... and the function that call is in
    bool is_probe;            // checked with unknown types because nothing calls it; not kept
    Func *next_inst;
    Func *overridden;         // class method: what it overrides
    bool has_overrides;
    bool reachable;
    // contracts, for the prover
    CStmt **req; int nreq;    // the `requires` checks at the start of the body
    CExpr **ens; int nens;    // the `ensures` conditions, as written at the first return
    CVar *ens_result;         // the variable standing for `result` in them
    bool unknown_callers;     // may be called from places the prover cannot see
    bool caller_unproved;     // some call could not show the `requires`
    bool is_strict;
    // prover: what the body was found to need from callers (see prove.c)
    void *needs;
    void *gives;              // ... and what it was found to give them: facts about its result (see prove.c)
    void *this_mods;          // struct method: which parts of its struct it may change (see prove.c)
    int *entry_syms;
    bool prove_done, needs_blocked;
    bool is_task;             // the body of a parallel loop or block: runs on several threads at once
    int effects;              // EFF_* bits: what running it may change
    Loc eff_loc;              // where the first such change is
    // the fields of objects that running it may change: field heap_fidx[i] of class heap_cls[i];
    // or, with heap_any, anything reached through an object
    Type **heap_cls; int *heap_fidx; int nheap; bool heap_any;
    const char *eff_what;
    bool address_taken;       // used as a function value
    bool this_escapes;        // constructor: calls a method of the object it is building, or hands the object on
    bool is_generator;        // returns stream[T]: the body runs piece by piece, pausing at each `yield`
    const char *own_thread_bar;   // what in the body only the first thread may do (use a global that can change), or NULL
    Loc own_thread_loc;       // and where
    CVar *own_thread_var;     // the global, if it is one
    int reach_mark;           // spawn: the search for such a body from a spawned call has been here
    Func *reach_from;         // and came from this function
    Type *yield_type;
    int nyields;
    Type *cond_of;            // the condition of this type, as a function of its one parameter `value`
    CExpr *cond_expr;         // ... and that condition, as the body returns it
};

bool req_tested(Func *f);     // check_call.c
bool req_noted(CExpr *e);

// ---- types.c
extern Type *t_error, *t_void, *t_bool, *t_int, *t_float, *t_char, *t_string, *t_byte, *t_none,
            *t_empty_list, *t_empty_braces, *t_range, *t_i8, *t_i16, *t_i32, *t_u16, *t_u32, *t_u64, *t_f32;
void types_init(void);
Type *type_list(Type *elem);
Type *type_array(Type *elem, int64_t n);
bool core_const_int(CExpr *e, int64_t *out);      // (check_expr.c) a whole number known when compiling
int64_t type_bytes(Type *t);      // about how many bytes a value of the type takes where it is stored
Type *type_set(Type *elem);
Type *type_map(Type *key, Type *val);
Type *type_opt(Type *elem);
Type *type_stream(Type *elem);
Type *type_mutex(Type *elem);
Type *type_atomic(Type *elem);
Type *type_task(Type *result);
Type *type_channel(Type *elem);
Type *type_tuple(Type **parts, int n);
Type *type_func(Type **params, int n, Type *ret);
Type *type_nominal(TypeDecl *decl, Type **args, int n);
Type *type_param(const char *name, void *owner, int index);
const char *type_str(Type *t);
extern TypeDecl *result_decl;     // the library's datatype behind `T or E`, which a program never names
bool type_is_or(Type *t);         // a `T or E`
const char *type_str_side(Type *t); // `t` as a side of `or`: an `or` type or a function type in parentheses
bool type_is_int(Type *t);        // any whole-number type
bool type_is_float(Type *t);
bool type_is_number(Type *t);
bool type_is_signed(Type *t);
int type_bits(Type *t);
bool type_is_managed(Type *t);
bool type_has_param(Type *t);
Type *type_subst(Type *t, Type **from, Type **to, int n);
// Types with a condition (SPEC 5.6)
Type *type_cond(TypeDecl *alias, Type *base, Type **cargs, int n);
extern void (*type_cond_made)(Type *t);     // the checker gives each new one its condition function
Type *type_strip(Type *t);        // without the condition on the outside: `Index` gives `int`
Type *type_erase(Type *t);        // without any condition, also inside: `Index[]` gives `int[]` (type arguments are kept)
bool type_has_cond(Type *t);
void erase_conditions(void);      // before code is made: every type in the program without its conditions
typedef VEC(Type *) TypeVec;
typedef VEC(Func *) FuncVec;
typedef VEC(CVar *) VarVec;
typedef VEC(const char *) NameVec;
extern TypeVec all_types;

// ---- check.c
typedef struct { Module **data; int len; int cap; } ModuleList;
extern ModuleList modules;
extern FuncVec all_funcs;
extern VarVec all_globals;
extern Func *main_func;
extern const char *lib_dir;
// `csafe test`: 1 builds the tests of the main module, 2 also those of the modules it imports.
// The program's `main` is then `test_runner`, which runs the test of `test_funcs` that its first argument numbers.
extern int opt_tests;
extern FuncVec test_funcs;
extern Func *test_runner;
void check_program(const char *main_path);
TypeInfo *type_info(Type *t);     // resolved members of a struct, class or enum
bool type_is_boxed_enum(Type *t);
bool type_opt_is_pointer(Type *t);   // T? stored as a nullable pointer
bool class_is_subclass(Type *sub, Type *sup);
extern bool program_uses_threads;    // has parallel code, `spawn`, a Mutex, an Atomic or a Channel
extern bool program_uses_spawn;      // has a `spawn`: when `main` returns, the program waits for its tasks
extern bool program_uses_python;
extern bool program_uses_weak;       // some class has a `weak` field
extern bool opt_leak_check;
extern bool opt_trace;               // `--trace`: the program keeps the calls that are running, and a stop lists them
const char *func_shown(Func *f);     // how a stop names the function a place is in ("" outside every function)
Type *type_weak(Type *cls);
extern Type *t_py;
Type *type_foreign(TypeDecl *d);
typedef VEC(ImportDecl *) ImportList;
extern ImportList foreign_imports;   // every C, C++ and Python import of the program
extern char *foreign_cpp_source;     // code generator: the C++ wrapper file to build, or NULL
enum { EFF_GLOBAL = 1, EFF_HEAP = 2, EFF_IO = 4, EFF_LOCAL = 8 };   // changes a global; changes an object; reads or writes the outside world; changes a variable of the function it is in
int expr_effects(CExpr *e);          // EFF_* bits: what working this expression out may change
int str_append_parts(CStmt *s, CExpr **parts, int max);   // the pieces of `s = s + p1 + ... + pn` on text when they can be added in place, else 0
void cmp_calls(CExpr *e, FuncVec *out);   // the `compare` methods an ordering comparison runs (none for numbers, text and `==`)
extern bool effects_known;           // every function's `effects` has been worked out

// ---- prove.c
void prove_program(void);
void prove_report(bool library);
extern bool opt_strict, opt_checked, opt_no_prove;
extern bool opt_whole_library;    // `check --library`: check every declaration of the standard library modules imported, used or not

// ---- z3.c: the Z3 solver, asked about what the prover's own method cannot settle (when it is installed)
extern bool opt_no_z3;            // `--no-z3`
bool z3_ready(void);                 // Z3 is there to be asked (started the first time)
bool z3_unsat(const char *query);    // SMT-LIB 2 declarations and assertions: true only if Z3 answers that they cannot all hold
void z3_stop(void);                  // the Z3 process is not needed any more
const char *z3_not_used(void);       // for `--explain`: why Z3 was not used, or NULL
const char *z3_describe(void);       // for `--version`: which Z3 is used

// ---- tools.c
int run_tests(const char *exe, const char *filter, int timeout, bool times, int inputs, long long seed);     // the exit status of `csafe test`
int print_doc(const char *path);

// ---- stop_values.c: what a stop says about the values that made it fail
// The plain reads in a failed condition that its note shows ("`lo` is 9, `hi` is 4"): variables,
// fields, `len` of those, `result` and `old(e)`, of a type with a short text form. In order of
// appearance, without repeats, at most STOP_VALUES_MAX. Each gives its label: the note's text before the value.
enum { STOP_VALUES_MAX = 4 };
typedef struct { CExpr *e; const char *label; } StopValue;
int stop_values(CExpr *cond, StopValue *out);
// Arithmetic that stops passes these to cs_stop_arith (runtime/csafe_rt.h has the same numbers):
// the type in the low three bits, the operation shifted by three, and two flags.
enum { AR_K_INT, AR_K_I32, AR_K_I16, AR_K_I8, AR_K_U64, AR_K_U32, AR_K_U16, AR_K_BYTE };
enum { AR_ADD, AR_SUB, AR_MUL, AR_DIV, AR_NEG, AR_ABS, AR_DIV0, AR_MOD0 };
enum { AR_RESULT = 128, AR_SWAP = 256 };
int arith_code(Type *t, int op);      // the code for operation `op` (AR_*) on whole numbers of type t

// ---- emit_c.c
char *emit_c_program(void);
#endif
