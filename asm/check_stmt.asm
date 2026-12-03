; check_stmt.asm: the checker's second part (replaces src/check_stmt.c; declarations in
; src/check.h): scopes and variables, definite assignment ("flow"), narrowing of optional
; values, the statements, `for ... in` loops, returns, contracts and whole functions.
;
; Conventions of this file:
;   - System V calling convention between all functions, also the local ones. Local
;     helpers whose C counterpart takes a Loc by value take a pointer to it instead
;     (their names end in _p); they only load it into the two registers C would use.
;   - A function with more than a couple of values to keep declares its stack frame with
;     LOCALS_BEGIN / LOCAL / ENTER / LEAVE_RET (check_stmt_macros.inc). ENTER saves
;     rbx, r12-r15; the comment on each function says what the registers hold.
;   - VEC(T) is { T *data; int len; int cap; }: data at +0, len at +8, cap at +12.
;   - A Loc kept in memory is 12 bytes: the first 8 (file, line) and the last 4 (col).
;   - ctx = FnCtx *, s = Stmt *, e = CExpr *, v = CVar *, f = Func *.

%include "layouts.inc"
%include "macros.inc"
%include "check_stmt_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xfmt, error_at, warn_at, note_at, error_count, strcmp
extern tok_name, type_str, type_is_number, type_is_float
extern type_info, type_tuple, type_list, type_stream, type_opt
extern next_id, func_tbinds, find_field, find_method, mod_lookup_own, resolve_type
extern ce_new, ce_var, ce_int, ce_intr, ce_bin, ce_cmp, ce_not, ce_and, ce_field
extern ce_index, ce_block, ce_copy
extern check_expr, check_expr_to, coerce, check_cond, check_place, read_var
extern stabilize_place, place_root, binary_values
extern note_contract_cond, check_parallel_for, check_parallel_block, check_lock
extern check_arms, bind_pattern, py_assign, check_foreign_signature
extern t_void, t_int, t_bool, t_char, t_string, t_error, t_py
extern program_uses_python, all_globals

global ctx_init, push_scope, pop_scope, lookup_local, check_name_free, declare_local
global new_tmp, emit, cs_new, cs_let, cs_expr, cs_assign, cs_check
global flow_merge, da_assign, push_narrow, pop_narrows, narrow_from_cond
global check_body_stmts, check_stmt, lower_forin, wrap_decreases
global ctor_after_super, check_func, check_global_inits

section .rodata

str_underscore: db "_", 0
str_empty:      db 0
str_variable:   db "variable", 0
str_field:      db "field", 0
str_set:        db "set", 0
str_range:      db "range", 0
str_break:      db "break", 0
str_continue:   db "continue", 0
str_requires:   db "requires", 0
str_ensures:    db "ensures", 0
str_invariant:  db "invariant", 0
str_decreases:  db "decreases", 0
str_assert:     db "assert", 0
str_old:        db "old", 0
str_a_function: db "a function", 0
str_a_global:   db "a global variable", 0
str_a_module:   db "an imported module", 0
str_a_type:     db "a type", 0
str_inv_or:     db " or its class's `invariant` is", 0
str_is:         db " is", 0

str_a_contract: db "a contract", 0
str_what_assign: db "assign to", 0
str_what_asgn:  db "the assignment", 0
str_what_ref:   db "loop over with `for ref`", 0
str_what_loop:  db "the loop", 0
str_what_dec:   db "the `decreases` measure", 0
str_what_ret:   db "the returned value", 0
str_what_msg:   db "the message after `else`", 0
str_what_yield: db "the value handed back by `yield`", 0
str_what_field_def: db "the field's default value", 0
str_cond_if:    db "the condition of `if`", 0
str_cond_while: db "the condition of `while`", 0
str_cond_for:   db "the condition of `for`", 0
str_cond_assert: db "`assert`", 0
str_cond_check: db "`check`", 0
str_this_case:  db "this `case`", 0

fmt_u_id:       db "u_%d", 0
fmt_v_name:     db "v_%s", 0
fmt_t_id:       db "t%d", 0
fmt_d_id:       db "d_%d", 0
fmt_bq_name:    db "`%s`", 0
fmt_global:     db "the global `%s`", 0
fmt_cases_of:   db "the cases of `%s`", 0

fmt_never_changes:  db "`%s` never changes; declare it `fixed`", 0
fmt_already_declared: db "`%s` is already declared", 10, "note: a name that is visible cannot be declared again, not even in an inner block", 10, "help: give this one another name", 0
fmt_declared_here:  db "`%s` is declared here", 0
fmt_declared_ret:   db "`%s` is declared to return `%s`", 0
fmt_already_field:  db "`%s` is already the name of a field of `%s`", 0
fmt_already_method: db "`%s` is already the name of a method of `%s`", 0
fmt_already_name_of: db "`%s` is already the name of %s", 10, "note: a name that is visible cannot be declared again", 10, "help: give this one another name", 0
fmt_too_many_da:    db "too many variables declared without a value in one function", 0
fmt_fixed_field_again: db "the fixed field `%s` may already have a value here", 0
fmt_fixed_var_again: db "the fixed variable `%s` may already have a value here", 0
fmt_fixed_loop:     db "the fixed %s `%s` would be assigned on every pass of this loop", 0
fmt_ref_not_list:   db "`for ref` needs a list, but this is `%s`", 0
fmt_ref_one_name:   db "`for ref` takes one name: `for ref x in xs`", 0
fmt_cannot_loop:    db "cannot loop over a `%s`", 0
fmt_no_positions:   db "a %s has no positions or keys; use one name: `for x in ...`", 0
fmt_may_not_have:   db "`%s` may not have a value yet here", 0
fmt_works_on_numbers: db "`%s` works on numbers, but this is `%s`", 0
fmt_return_outside: db "`return` outside a function", 0
fmt_return_task:    db "`return` cannot leave a parallel body: the other tasks are already running", 0
fmt_ctor_no_value:  db "a constructor does not return a value", 0
fmt_gen_return:     db "a generator hands back values with `yield`; its `return` cannot have a value", 0
fmt_return_needs:   db "this function returns `%s`, so `return` needs a value", 0
fmt_return_void:    db "this function returns nothing (`void`), so `return` cannot have a value", 0
fmt_lambda_ret:     db "cannot work out what this lambda returns", 10, "help: write the types of its parameters, as in `(int x) => ...`", 0
fmt_tail_call:      db "`tail return` must return a call directly, such as `tail return f(x);`", 0
fmt_tail_conv:      db "this is not a tail call: the result of the call is converted from `%s` to `%s` afterwards", 0
fmt_tail_ens:       db "this is not a tail call: the function's `ensures`%s checked after the call returns", 0
fmt_tail_same:      db "this version of the compiler can only guarantee a tail call to the function itself, or to a function with the same parameter types", 0
fmt_var_void:       db "a variable cannot be `void`", 0
fmt_var_type_unknown: db "cannot work out the type of `%s` from this value", 10, "help: write the type instead of `%s`", 0
fmt_var_no_value:   db "this gives no value, so `%s` cannot be set from it", 0
str_fixed:          db "fixed", 0
str_var:            db "var", 0
fmt_outside_loop:   db "`%s` outside a loop", 0
fmt_break_parallel: db "`break` cannot leave a `parallel for`: the other passes are already running", 0
fmt_yield_where:    db "`yield` can only be used in a function whose return type is `stream<T>`", 0
fmt_yield_lock:     db "`yield` cannot be used inside `lock`", 10, "note: the lock would stay held while the generator is paused", 0
fmt_scrut_type:     db "cannot work out the type of the value being matched", 0
fmt_not_used:       db "the value of this expression is not used", 10, "help: a statement must do something: keep the value in a variable, pass it on, or remove the line", 0
fmt_super_args:     db "this constructor must start with `super(...);`", 10, "note: `%s` has a constructor that takes arguments", 0
fmt_super_noparent: db "`super(...)` is only for a class that has a parent class", 0
fmt_gen_ensures:    db "a generator has no single result, so it cannot have `ensures`", 0
fmt_gen_ref:        db "a generator cannot take a `ref` parameter", 10, "note: it keeps running after the call returns", 0
fmt_old_one:        db "`old(...)` takes one expression", 0
fmt_old_known:      db "`old(...)` needs an expression with a value of a known type", 0
fmt_no_param:       db "`%s` is written by cases but has no parameter to match", 0
fmt_ctor_field:     db "the constructor of `%s` does not give the field `%s` a value on every path", 0
fmt_gen_mutates:    db "a generator cannot change the struct it is called on: it works on its own copy", 0
fmt_no_return:      db "`%s` returns `%s`, but its end can be reached without returning a value", 10, "help: add a `return` here, or make sure every path before it returns", 0

; `x op= y` and `x++`: the binary operator of each compound assignment token, T_PLUSEQ on
align 4
assign_ops:
    dd T_PLUS, T_MINUS, T_STAR, T_SLASH, T_PERCENT, T_PLUSW, T_MINUSW, T_STARW
    dd T_AMP, T_PIPE, T_CARET, T_SHL, T_SHR

section .bss
narrow_blocked:  resq 1             ; NameVec * while narrow_from_cond works, else NULL

section .text

; ===========================================================================
; Small helpers
; ===========================================================================

; ---------------------------------------------------------------------------
; static void *vec_next(VEC *v, size_t elem)     rdi = v, rsi = elem size
;   Makes room for one more element (capacity 8, then doubling, as the C vec_push
;   macro does), counts it and returns its address in rax.
; ---------------------------------------------------------------------------
vec_next:
    push rbx
    push r12
    push r13
    mov rbx, rdi                      ; rbx = v
    mov r12, rsi                      ; r12 = element size
    mov eax, [rbx+Vec.len]
    cmp eax, [rbx+Vec.cap]
    jne .room
    mov r13d, [rbx+Vec.cap]           ; r13 = ncap = cap ? cap * 2 : 8
    add r13d, r13d
    jne .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx+Vec.data]
    mov eax, [rbx+Vec.cap]
    mov rsi, r12
    imul rsi, rax                     ; old size
    mov rdx, r12
    imul rdx, r13                     ; new size
    call xgrow
    mov [rbx+Vec.data], rax
    mov [rbx+Vec.cap], r13d
.room:
    movsxd rax, dword [rbx+Vec.len]
    inc dword [rbx+Vec.len]
    imul rax, r12
    add rax, [rbx+Vec.data]
    pop r13
    pop r12
    pop rbx
    ret

; static void vec_push8(VEC *v, void *x)        rdi = v, rsi = pointer-sized element
vec_push8:
    push rbx
    mov rbx, rsi
    mov esi, 8
    call vec_next
    mov [rax], rbx
    pop rbx
    ret

; Wrappers that take the Loc by address (rdx, rcx or r8 as noted) instead of in two
; registers.  The expression builders live in check_expr.c.

; CExpr *ce_var_p(CVar *v = rdi, Loc *loc = rsi)
ce_var_p:
    mov edx, [rsi+8]
    mov rsi, [rsi]
    jmp ce_var

; CExpr *ce_int_p(int64_t value = rdi, Type *t = rsi, Loc *loc = rdx)
ce_int_p:
    mov ecx, [rdx+8]
    mov rdx, [rdx]
    jmp ce_int

; CExpr *ce_new_p(CEKind k = edi, Type *t = rsi, Loc *loc = rdx)
ce_new_p:
    mov ecx, [rdx+8]
    mov rdx, [rdx]
    jmp ce_new

; CStmt *cs_new_p(CSKind k = edi, Loc *loc = rsi)
cs_new_p:
    mov edx, [rsi+8]
    mov rsi, [rsi]
    jmp cs_new

; CStmt *cs_let_p(CVar *v = rdi, CExpr *e = rsi, Loc *loc = rdx)
cs_let_p:
    mov ecx, [rdx+8]
    mov rdx, [rdx]
    jmp cs_let

; CStmt *cs_assign_p(CExpr *target = rdi, CExpr *e = rsi, Loc *loc = rdx)
cs_assign_p:
    mov ecx, [rdx+8]
    mov rdx, [rdx]
    jmp cs_assign

; CStmt *cs_check_p(CExpr *cond = rdi, int stop = esi, CExpr *msg = rdx, Loc *loc = rcx)
cs_check_p:
    mov r8d, [rcx+8]
    mov rcx, [rcx]
    jmp cs_check

; CExpr *ce_cmp_p(int op = edi, CExpr *a = rsi, CExpr *b = rdx, Loc *loc = rcx)
ce_cmp_p:
    mov r8d, [rcx+8]
    mov rcx, [rcx]
    jmp ce_cmp

; CExpr *ce_bin_p(int op = edi, CExpr *a = rsi, CExpr *b = rdx, Type *t = rcx, Loc *loc = r8)
ce_bin_p:
    mov r9d, [r8+8]
    mov r8, [r8]
    jmp ce_bin

; CExpr *ce_index_p(CExpr *a = rdi, CExpr *i = rsi, Type *t = rdx, bool checked = ecx, Loc *loc = r8)
ce_index_p:
    mov r9d, [r8+8]
    mov r8, [r8]
    jmp ce_index

; CExpr *ce_intr1_p(int op = edi, Type *t = rsi, Loc *loc = rdx, CExpr *a = rcx)
ce_intr1_p:
    mov r9, rcx
    mov ecx, [rdx+8]
    mov rdx, [rdx]
    mov r8d, 1
    xor eax, eax
    jmp ce_intr

; CExpr *ce_intr2_p(int op = edi, Type *t = rsi, Loc *loc = rdx, CExpr *a = rcx, CExpr *b = r8)
;   the second operand is the first one that does not fit in a register
ce_intr2_p:
    push r8
    mov r9, rcx
    mov ecx, [rdx+8]
    mov rdx, [rdx]
    mov r8d, 2
    xor eax, eax
    call ce_intr
    add rsp, 8
    ret

; ---------------------------------------------------------------------------
; static void flow_merge_into(Flow *dst = rdi, const Flow *a = rsi, const Flow *b = rdx)
;   What is known after two branches join: a branch that cannot be left contributes
;   nothing; otherwise assigned = both, maybe = either. Changes only rax, rcx, rsi, rdi.
; ---------------------------------------------------------------------------
flow_merge_into:
    cmp byte [rsi+Flow.dead], 0
    je .a_alive
    mov rsi, rdx                      ; a is dead: the result is b
    COPYFLOW
    ret
.a_alive:
    cmp byte [rdx+Flow.dead], 0
    je .both
    COPYFLOW                          ; b is dead: the result is a
    ret
.both:
%assign k 0
%rep 4
    mov rax, [rsi+Flow.assigned+k*8]
    and rax, [rdx+Flow.assigned+k*8]
    mov [rdi+Flow.assigned+k*8], rax
    mov rax, [rsi+Flow.maybe+k*8]
    or rax, [rdx+Flow.maybe+k*8]
    mov [rdi+Flow.maybe+k*8], rax
%assign k k+1
%endrep
    mov byte [rdi+Flow.dead], 0
    ret

; ===========================================================================
; Scopes and variables
; ===========================================================================

; ---------------------------------------------------------------------------
; void ctx_init(FnCtx *ctx, Func *f, Module *m, FnCtx *outer)
;   rbx = ctx, r12 = f, r13 = m, r14 = outer
; ---------------------------------------------------------------------------
ctx_init:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    xor eax, eax
    mov ecx, FnCtx_size / 8
    rep stosq                         ; memset(ctx, 0, sizeof *ctx); rdi is still ctx
    mov [rbx+FnCtx.fn], r12
    mov [rbx+FnCtx.mod], r13
    mov [rbx+FnCtx.outer], r14
    test r14, r14
    je .own
    mov rax, [r14+FnCtx.tbinds]       ; a lambda sees the type bindings of its function
    jmp .set
.own:
    mov rdi, r12
    call func_tbinds
.set:
    mov [rbx+FnCtx.tbinds], rax
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; void push_scope(FnCtx *ctx)          rbx = ctx
; ---------------------------------------------------------------------------
push_scope:
    push rbx
    mov rbx, rdi
    mov edi, Scope_size
    call xalloc
    mov rcx, [rbx+FnCtx.scope]
    mov [rax+Scope.parent], rcx
    mov ecx, [rbx+FnCtx.narrows+Vec.len]
    mov [rax+Scope.narrow_mark], ecx
    mov [rbx+FnCtx.scope], rax
    pop rbx
    ret

; ---------------------------------------------------------------------------
; void pop_scope(FnCtx *ctx)
;   Warns about each variable of the scope that was never changed (not in the
;   library), undoes the narrowings made inside it and returns to the parent scope.
;   rbx = ctx, r12 = the scope, r13d = index, r14 = the variable
; ---------------------------------------------------------------------------
pop_scope:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, [rbx+FnCtx.scope]
    mov rax, [rbx+FnCtx.mod]
    cmp byte [rax+Module.is_lib], 0
    jne .done
    xor r13d, r13d
.next:
    cmp r13d, [r12+Scope.vars+Vec.len]
    jge .done
    mov rax, [r12+Scope.vars+Vec.data]
    mov r14, [rax+r13*8]
    inc r13d
    cmp byte [r14+CVar.is_fixed], 0
    jne .next
    cmp byte [r14+CVar.mutated], 0
    jne .next
    cmp byte [r14+CVar.has_init], 0
    je .next
    cmp byte [r14+CVar.is_tmp], 0
    jne .next
    cmp byte [r14+CVar.is_param], 0
    jne .next
    cmp qword [r14+CVar.alias], 0
    jne .next
    mov rdi, [r14+CVar.name]
    lea rsi, [str_underscore]
    ccall strcmp
    test eax, eax
    je .next
    mov rcx, [r14+CVar.name]
    WARNAT r14+CVar.loc, fmt_never_changes
    jmp .next
.done:
    mov rdi, rbx
    mov esi, [r12+Scope.narrow_mark]
    call pop_narrows
    mov rax, [r12+Scope.parent]
    mov [rbx+FnCtx.scope], rax
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; CVar *lookup_local(FnCtx *ctx, const char *name, FnCtx **owner)
;   rdi = ctx, rsi = name (interned: names are compared by address), rdx = owner or NULL.
;   Looks through the scopes of ctx, innermost first and latest declaration first, then
;   those of the enclosing function contexts. A leaf: r8 = the context, r9 = the scope,
;   ecx = index, r10 = the scope's variables.
; ---------------------------------------------------------------------------
lookup_local:
    mov r8, rdi
.ctx:
    test r8, r8
    je .none
    mov r9, [r8+FnCtx.scope]
.scope:
    test r9, r9
    je .next_ctx
    mov ecx, [r9+Scope.vars+Vec.len]
    mov r10, [r9+Scope.vars+Vec.data]
.var:
    dec ecx
    js .next_scope
    mov rax, [r10+rcx*8]
    cmp [rax+CVar.name], rsi
    jne .var
    test rdx, rdx
    je .found
    mov [rdx], r8
.found:
    ret
.next_scope:
    mov r9, [r9+Scope.parent]
    jmp .scope
.next_ctx:
    mov r8, [r8+FnCtx.outer]
    jmp .ctx
.none:
    xor eax, eax
    ret

; ---------------------------------------------------------------------------
; void check_name_free(FnCtx *ctx, const char *name, Loc loc)
;   rdi = ctx, rsi = name, rdx:ecx = loc.  A name that is visible cannot be declared again:
;   not as a local, not as a field or method of the class being checked (or of the
;   class around a lambda), not as a name of the module.
;   rbx = ctx, r12 = name, r13 = the context being looked at, r14 = its `this` type
; ---------------------------------------------------------------------------
check_name_free:
    LOCALS_BEGIN
    LOCAL .v_loc, 16
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov [rbp+.v_loc], rdx
    mov [rbp+.v_loc+8], ecx
    mov rdi, r12
    lea rsi, [str_underscore]
    ccall strcmp
    test eax, eax
    je .out
    mov rdi, rbx
    mov rsi, r12
    xor edx, edx
    call lookup_local
    test rax, rax
    je .fields
    mov r13, rax                      ; r13 = the first declaration
    mov rcx, r12
    ERRAT rbp+.v_loc, fmt_already_declared
    mov rdi, [r13+CVar.loc]           ; note_at(v->loc, "`%s` is declared here", name)
    mov esi, [r13+CVar.loc+8]
    lea rdx, [fmt_declared_here]
    mov rcx, r12
    xor eax, eax
    call note_at
    jmp .out
.fields:
    mov r13, rbx
.ctx:
    test r13, r13
    je .module
    mov r14, [r13+FnCtx.this_type]
    test r14, r14
    je .next
    mov rdi, r14
    mov rsi, r12
    xor edx, edx
    call find_field
    test rax, rax
    je .method
    mov rdi, r14
    call type_str
    mov r8, rax
    mov rcx, r12
    ERRAT rbp+.v_loc, fmt_already_field
    jmp .out
.method:
    mov rdi, r14
    mov rsi, r12
    call find_method
    test rax, rax
    je .next
    mov rdi, r14
    call type_str
    mov r8, rax
    mov rcx, r12
    ERRAT rbp+.v_loc, fmt_already_method
    jmp .out
.next:
    mov r13, [r13+FnCtx.outer]
    jmp .ctx
.module:
    mov rdi, [rbx+FnCtx.mod]
    mov rsi, r12
    call mod_lookup_own
    test rax, rax
    je .out
    mov edx, [rax+Sym.kind]
    lea r8, [str_a_function]
    cmp edx, SYM_FUNC
    je .named
    lea r8, [str_a_global]
    cmp edx, SYM_GLOBAL
    je .named
    lea r8, [str_a_module]
    cmp edx, SYM_MODULE
    je .named
    lea r8, [str_a_type]
.named:
    mov rcx, r12
    ERRAT rbp+.v_loc, fmt_already_name_of
.out:
    LEAVE_RET

; ---------------------------------------------------------------------------
; CVar *declare_local(FnCtx *ctx, const char *name, Type *type, Loc loc,
;                     bool is_fixed, bool has_init)
;   rdi = ctx, rsi = name, rdx = type, rcx:r8d = loc, r9b = is_fixed, [rbp+16] = has_init.
;   rbx = ctx, r12 = name, r13 = type, r14d = is_fixed, r15 = the new variable.
;   A variable without a value takes a slot of the "assigned" bit sets (at most 256).
; ---------------------------------------------------------------------------
declare_local:
    LOCALS_BEGIN
    LOCAL .v_loc, 16
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov [rbp+.v_loc], rcx
    mov [rbp+.v_loc+8], r8d
    movzx r14d, r9b
    mov rdi, rbx                      ; check_name_free(ctx, name, loc)
    mov rsi, r12
    mov rdx, [rbp+.v_loc]
    mov ecx, [rbp+.v_loc+8]
    call check_name_free
    mov edi, CVar_size
    call xalloc
    mov r15, rax
    mov [r15+CVar.name], r12
    mov [r15+CVar.type], r13
    call next_id
    mov [r15+CVar.id], eax
    mov rax, [rbp+.v_loc]
    mov [r15+CVar.loc], rax
    mov eax, [rbp+.v_loc+8]
    mov [r15+CVar.loc+8], eax
    mov rax, [rbx+FnCtx.fn]
    mov [r15+CVar.fn], rax
    mov [r15+CVar.is_fixed], r14b
    mov al, [rbp+16]
    mov [r15+CVar.has_init], al
    mov dword [r15+CVar.da], -1
    mov eax, [rbx+FnCtx.loop_depth]
    mov [r15+CVar.loop_depth], eax
    mov rdi, r12                      ; cname: u_<id> for `_`, v_<name> otherwise
    lea rsi, [str_underscore]
    ccall strcmp
    test eax, eax
    jne .named
    lea rdi, [fmt_u_id]
    mov esi, [r15+CVar.id]
    xor eax, eax
    call xfmt
    jmp .have_cname
.named:
    lea rdi, [fmt_v_name]
    mov rsi, r12
    xor eax, eax
    call xfmt
.have_cname:
    mov [r15+CVar.cname], rax
    cmp byte [r15+CVar.has_init], 0
    jne .push
    cmp dword [rbx+FnCtx.nda], 256
    jl .take_slot
    xor ecx, ecx
    ERRAT rbp+.v_loc, fmt_too_many_da
    jmp .push
.take_slot:
    mov eax, [rbx+FnCtx.nda]          ; v->da = ctx->nda++, then clear both of its bits
    mov [r15+CVar.da], eax
    inc dword [rbx+FnCtx.nda]
    mov ecx, eax
    and ecx, 63
    mov rdx, 1
    shl rdx, cl
    not rdx
    mov esi, eax
    shr esi, 6
    and [rbx+rsi*8+FnCtx.flow+Flow.assigned], rdx
    and [rbx+rsi*8+FnCtx.flow+Flow.maybe], rdx
.push:
    mov rdi, [rbx+FnCtx.scope]
    add rdi, Scope.vars
    mov rsi, r15
    call vec_push8
    mov rax, r15
    LEAVE_RET

; ---------------------------------------------------------------------------
; CVar *new_tmp(FnCtx *ctx, Type *type)       rbx = ctx, r12 = type, r13 = the variable
;   A compiler-made variable: not in any scope, never warned about.
; ---------------------------------------------------------------------------
new_tmp:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov edi, CVar_size
    call xalloc
    mov r13, rax
    mov [r13+CVar.type], r12
    call next_id
    mov [r13+CVar.id], eax
    mov rax, [rbx+FnCtx.fn]
    mov [r13+CVar.fn], rax
    mov byte [r13+CVar.is_tmp], 1
    mov byte [r13+CVar.has_init], 1
    mov dword [r13+CVar.da], -1
    lea rax, [str_empty]
    mov [r13+CVar.name], rax
    lea rdi, [fmt_t_id]
    mov esi, [r13+CVar.id]
    xor eax, eax
    call xfmt
    mov [r13+CVar.cname], rax
    mov rax, r13
    pop r13
    pop r12
    pop rbx
    ret

; ===========================================================================
; Building core statements
; ===========================================================================

; void emit(FnCtx *ctx = rdi, CStmt *s = rsi): append to the statements being built
emit:
    mov rdi, [rdi+FnCtx.out]
    jmp vec_push8

; CStmt *cs_new(CSKind k = edi, Loc loc = rsi:edx)
cs_new:
    push rbx
    push r12
    push r13
    mov ebx, edi
    mov r12, rsi
    mov r13d, edx
    mov edi, CStmt_size
    call xalloc
    mov [rax+CStmt.kind], ebx
    mov [rax+CStmt.loc], r12
    mov [rax+CStmt.loc+8], r13d
    pop r13
    pop r12
    pop rbx
    ret

; CStmt *cs_let(CVar *v = rdi, CExpr *e = rsi, Loc loc = rdx:ecx)
cs_let:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov edi, CS_LET
    mov rsi, rdx
    mov edx, ecx
    call cs_new
    mov [rax+CStmt.var], rbx
    mov [rax+CStmt.e], r12
    pop r13
    pop r12
    pop rbx
    ret

; CStmt *cs_expr(CExpr *e = rdi)
cs_expr:
    push rbx
    mov rbx, rdi
    mov edi, CS_EXPR
    mov rsi, [rbx+CExpr.loc]
    mov edx, [rbx+CExpr.loc+8]
    call cs_new
    mov [rax+CStmt.e], rbx
    pop rbx
    ret

; CStmt *cs_assign(CExpr *target = rdi, CExpr *e = rsi, Loc loc = rdx:ecx)
cs_assign:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov edi, CS_ASSIGN
    mov rsi, rdx
    mov edx, ecx
    call cs_new
    mov [rax+CStmt.target], rbx
    mov [rax+CStmt.e], r12
    pop r13
    pop r12
    pop rbx
    ret

; CStmt *cs_check(CExpr *cond = rdi, int stop = esi, CExpr *msg = rdx, Loc loc = rcx:r8d)
cs_check:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov edi, CS_CHECK
    mov rsi, rcx
    mov edx, r8d
    call cs_new
    mov [rax+CStmt.e], rbx
    mov [rax+CStmt.stop], r12d
    mov [rax+CStmt.msg], r13
    pop r13
    pop r12
    pop rbx
    ret

; ===========================================================================
; Flow, definite assignment and narrowing
; ===========================================================================

; ---------------------------------------------------------------------------
; Flow flow_merge(Flow a, Flow b)
;   A Flow is 72 bytes, so both arguments are on the stack (a at [rsp+8], b right after)
;   and the result goes through the hidden pointer in rdi, which is returned in rax.
; ---------------------------------------------------------------------------
flow_merge:
    lea rsi, [rsp+8]
    lea rdx, [rsp+8+Flow_size]
    mov r8, rdi
    call flow_merge_into
    mov rax, r8
    ret

; ---------------------------------------------------------------------------
; void da_assign(FnCtx *ctx, CVar *v, Loc loc)
;   rdi = ctx, rsi = v, rdx:ecx = loc.  Notes that v has been given a value. A `fixed`
;   variable may be given one only once, and not on every pass of a loop.
;   rbx = ctx, r12 = v, r13 = word index, r14 = the bit
; ---------------------------------------------------------------------------
da_assign:
    LOCALS_BEGIN
    LOCAL .v_loc, 16
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov [rbp+.v_loc], rdx
    mov [rbp+.v_loc+8], ecx
    mov eax, [r12+CVar.da]
    test eax, eax
    js .out
    mov rdx, [r12+CVar.fn]
    cmp rdx, [rbx+FnCtx.fn]
    jne .out
    mov r13d, eax
    shr r13d, 6
    mov ecx, eax
    and ecx, 63
    mov r14, 1
    shl r14, cl
    cmp byte [r12+CVar.is_fixed], 0
    je .set
    test [rbx+r13*8+FnCtx.flow+Flow.maybe], r14
    je .not_yet
    mov rcx, [r12+CVar.name]
    cmp byte [r12+CVar.is_field_proxy], 0
    je .again_var
    ERRAT rbp+.v_loc, fmt_fixed_field_again
    jmp .set
.again_var:
    ERRAT rbp+.v_loc, fmt_fixed_var_again
    jmp .set
.not_yet:
    mov eax, [rbx+FnCtx.loop_depth]
    cmp eax, [r12+CVar.loop_depth]
    jle .set
    lea rcx, [str_variable]
    cmp byte [r12+CVar.is_field_proxy], 0
    je .in_loop
    lea rcx, [str_field]
.in_loop:
    mov r8, [r12+CVar.name]
    ERRAT rbp+.v_loc, fmt_fixed_loop
.set:
    or [rbx+r13*8+FnCtx.flow+Flow.assigned], r14
    or [rbx+r13*8+FnCtx.flow+Flow.maybe], r14
.out:
    LEAVE_RET

; ---------------------------------------------------------------------------
; void push_narrow(FnCtx *ctx = rdi, CVar *v = rsi, Type *t = rdx)
;   Records what v was narrowed to before, then narrows it to t.
; ---------------------------------------------------------------------------
push_narrow:
    push rbx
    push r12
    push r13
    mov rbx, rsi
    mov r12, rdx
    lea rdi, [rdi+FnCtx.narrows]
    mov esi, Narrow_size
    call vec_next
    mov [rax+Narrow.var], rbx
    mov rcx, [rbx+CVar.narrowed]
    mov [rax+Narrow.prev], rcx
    mov [rbx+CVar.narrowed], r12
    pop r13
    pop r12
    pop rbx
    ret

; void pop_narrows(FnCtx *ctx = rdi, int mark = esi): undo narrowings down to `mark`
pop_narrows:
.loop:
    mov eax, [rdi+FnCtx.narrows+Vec.len]
    cmp eax, esi
    jle .done
    dec eax
    mov [rdi+FnCtx.narrows+Vec.len], eax
    shl rax, 4                        ; sizeof(Narrow)
    add rax, [rdi+FnCtx.narrows+Vec.data]
    mov rcx, [rax+Narrow.var]
    mov rdx, [rax+Narrow.prev]
    mov [rcx+CVar.narrowed], rdx
    jmp .loop
.done:
    ret

; ---------------------------------------------------------------------------
; static CVar *narrowable(FnCtx *ctx = rdi, Expr *e = rsi)
;   The variable e names, when it is a local of this very function (not an alias) whose
;   current type is T?; otherwise NULL.      rbx = ctx, r12 = the variable
; ---------------------------------------------------------------------------
narrowable:
    push rbx
    push r12
    push r13
    sub rsp, 16                       ; [rsp] = owner
    xor eax, eax
    cmp dword [rsi+Expr.kind], E_IDENT
    jne .out
    mov rbx, rdi
    mov rsi, [rsi+Expr.name]
    mov qword [rsp], 0
    mov rdx, rsp
    call lookup_local
    test rax, rax
    je .out
    mov r12, rax
    xor eax, eax
    mov rcx, [rsp]
    cmp rcx, rbx
    jne .out
    cmp qword [r12+CVar.alias], 0
    jne .out
    mov rcx, [r12+CVar.narrowed]
    test rcx, rcx
    jne .have
    mov rcx, [r12+CVar.type]
.have:
    test rcx, rcx
    je .out
    cmp dword [rcx+Type.kind], TY_OPT
    jne .out
    mov rax, r12
.out:
    add rsp, 16
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; void narrow_from_cond(FnCtx *ctx, Expr *cond, bool truth)
;   What a condition shows when it is `truth`: `x != none` makes x a T instead of a T?;
;   `!`, `&&` (when true) and `||` (when false) pass it on to the parts.
;   rbx = ctx, r12 = cond, r13d = truth
; ---------------------------------------------------------------------------
narrow_from_cond:
    push rbx
    push r12
    push r13
    sub rsp, 16                       ; [rsp] = a NameVec: the variables the condition passes by `ref`
    mov rbx, rdi
    mov r12, rsi
    movzx r13d, dl
    test r12, r12
    je .out
    cmp qword [narrow_blocked], 0
    jne .normal
    mov qword [rsp], 0                ; the outermost call: collect them, then run the real thing
    mov qword [rsp+8], 0
    mov rdi, r12
    mov rsi, rsp
    call collect_ref_args
    mov [narrow_blocked], rsp
    mov rdi, rbx
    mov rsi, r12
    mov edx, r13d
    call narrow_from_cond
    mov qword [narrow_blocked], 0
    jmp .out
.normal:
    mov eax, [r12+Expr.kind]
    cmp eax, E_UNARY
    jne .not_unary
    cmp dword [r12+Expr.op], T_BANG
    jne .not_unary
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    mov edx, r13d
    xor edx, 1
    call narrow_from_cond
    jmp .out
.not_unary:
    cmp eax, E_BINARY
    jne .out
    mov eax, [r12+Expr.op]
    cmp eax, T_ANDAND
    jne .not_and
    test r13d, r13d
    je .out
    mov edx, 1
    jmp .both
.not_and:
    cmp eax, T_OROR
    jne .not_or
    test r13d, r13d
    jne .out
    xor edx, edx
.both:
    mov r13d, edx
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    call narrow_from_cond
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    mov edx, r13d
    call narrow_from_cond
    jmp .out
.not_or:
    cmp eax, T_NE
    je .compare
    cmp eax, T_EQ
    jne .out
.compare:
    mov rcx, [r12+Expr.a]             ; other = the side that is not `none`
    mov rdx, [r12+Expr.b]
    cmp dword [rcx+Expr.kind], E_NONE
    je .b_is_other
    cmp dword [rdx+Expr.kind], E_NONE
    jne .out
    mov rsi, rcx
    jmp .have_other
.b_is_other:
    mov rsi, rdx
.have_other:
    cmp dword [r12+Expr.op], T_NE     ; not_none = (op == T_NE) == truth
    sete al
    movzx eax, al
    cmp eax, r13d
    jne .out
    mov rdi, rbx
    call narrowable
    test rax, rax
    je .out
    mov rcx, [narrow_blocked]         ; a variable the condition hands to a call with `ref`
    mov rdx, [rax+CVar.name]          ; may have been set back to none by it: not narrowed
    xor esi, esi
.blocked:
    cmp esi, [rcx+Vec.len]
    jge .allowed
    mov rdi, [rcx+Vec.data]
    cmp rdx, [rdi+rsi*8]
    je .out
    inc esi
    jmp .blocked
.allowed:
    mov rsi, rax
    mov rdx, [rsi+CVar.narrowed]
    test rdx, rdx
    jne .cur
    mov rdx, [rsi+CVar.type]
.cur:
    mov rdx, [rdx+Type.elem]
    mov rdi, rbx
    call push_narrow
.out:
    add rsp, 16
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void collect_ref_args(Expr *e = rdi, NameVec *out = rsi)
;   Variables handed to a call with `ref` anywhere inside an expression: the call may
;   give them a new value.      rbx = e, r12 = out, r13d = index
; ---------------------------------------------------------------------------
collect_ref_args:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    test rbx, rbx
    je .out
    cmp dword [rbx+Expr.kind], E_CALL
    jne .walk
    cmp qword [rbx+Expr.refs], 0
    je .walk
    xor r13d, r13d
.refs:
    cmp r13d, [rbx+Expr.nitems]
    jge .walk
    mov rax, [rbx+Expr.refs]
    cmp byte [rax+r13], 0
    je .ref_next
    mov rax, [rbx+Expr.items]
    mov rax, [rax+r13*8]
    cmp dword [rax+Expr.kind], E_IDENT
    jne .ref_next
    mov rdi, r12
    mov rsi, [rax+Expr.name]
    call vec_push8
.ref_next:
    inc r13d
    jmp .refs
.walk:
    mov rdi, [rbx+Expr.a]
    mov rsi, r12
    call collect_ref_args
    mov rdi, [rbx+Expr.b]
    mov rsi, r12
    call collect_ref_args
    mov rdi, [rbx+Expr.c]
    mov rsi, r12
    call collect_ref_args
    xor r13d, r13d
.items:
    cmp r13d, [rbx+Expr.nitems]
    jge .parts_start
    cmp qword [rbx+Expr.items], 0
    je .vals
    mov rax, [rbx+Expr.items]
    mov rdi, [rax+r13*8]
    mov rsi, r12
    call collect_ref_args
.vals:
    cmp qword [rbx+Expr.vals], 0
    je .items_next
    mov rax, [rbx+Expr.vals]
    mov rdi, [rax+r13*8]
    mov rsi, r12
    call collect_ref_args
.items_next:
    inc r13d
    jmp .items
.parts_start:
    xor r13d, r13d
.parts:
    cmp r13d, [rbx+Expr.nparts]
    jge .comps_start
    imul rax, r13, StrPart_size
    add rax, [rbx+Expr.parts]
    inc r13d
    cmp byte [rax+StrPart.is_expr], 0
    je .parts
    mov rdi, [rax+StrPart.e]
    mov rsi, r12
    call collect_ref_args
    jmp .parts
.comps_start:
    xor r13d, r13d
.comps:
    cmp r13d, [rbx+Expr.ncomps]
    jge .out
    imul r14, r13, CompClause_size
    add r14, [rbx+Expr.comps]
    inc r13d
    mov rdi, [r14+CompClause.iter]
    mov rsi, r12
    call collect_ref_args
    mov rdi, [r14+CompClause.cond]
    mov rsi, r12
    call collect_ref_args
    jmp .comps
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void collect_assigned(Stmt *s = rdi, NameVec *out = rsi)
;   The names of the variables that running a statement may give a new value: those
;   assigned directly anywhere inside s, and those passed with `ref` in any of its
;   expressions.      rbx = s, r12 = out, r13d = index
; ---------------------------------------------------------------------------
collect_assigned:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    test rbx, rbx
    je .out
%assign k 0
%rep 6
%if k == 0
    mov rdi, [rbx+Stmt.init]
%elif k == 1
    mov rdi, [rbx+Stmt.cond]
%elif k == 2
    mov rdi, [rbx+Stmt.iter]
%elif k == 3
    mov rdi, [rbx+Stmt.scrut]
%elif k == 4
    mov rdi, [rbx+Stmt.expr]
%else
    mov rdi, [rbx+Stmt.msg]
%endif
    mov rsi, r12
    call collect_ref_args
%assign k k+1
%endrep
    xor r13d, r13d
.val_refs:
    cmp r13d, [rbx+Stmt.nvalues]
    jge .target_refs_start
    mov rax, [rbx+Stmt.values]
    mov rdi, [rax+r13*8]
    inc r13d
    mov rsi, r12
    call collect_ref_args
    jmp .val_refs
.target_refs_start:
    xor r13d, r13d
.target_refs:
    cmp r13d, [rbx+Stmt.ntargets]
    jge .by_kind
    mov rax, [rbx+Stmt.targets]
    mov rdi, [rax+r13*8]
    inc r13d
    mov rsi, r12
    call collect_ref_args
    jmp .target_refs
.by_kind:
    mov eax, [rbx+Stmt.kind]
    cmp eax, S_ASSIGN
    je .assign
    cmp eax, S_INCDEC
    je .assign
    cmp eax, S_IF
    je .if
    cmp eax, S_WHILE
    je .body
    cmp eax, S_FORIN
    je .body
    cmp eax, S_LOCK
    je .body
    cmp eax, S_PARALLEL
    je .body
    cmp eax, S_FORC
    je .forc
    cmp eax, S_CASE
    je .case
    cmp eax, S_BLOCK
    je .block
    jmp .out
.assign:
    xor r13d, r13d
.targets:
    cmp r13d, [rbx+Stmt.ntargets]
    jge .out
    mov rax, [rbx+Stmt.targets]
    mov rax, [rax+r13*8]
    inc r13d
    cmp dword [rax+Expr.kind], E_IDENT
    jne .targets
    mov rdi, r12
    mov rsi, [rax+Expr.name]
    call vec_push8
    jmp .targets
.if:
    mov rdi, [rbx+Stmt.then_s]
    mov rsi, r12
    call collect_assigned
    mov rdi, [rbx+Stmt.else_s]
    mov rsi, r12
    call collect_assigned
    jmp .out
.body:
    mov rdi, [rbx+Stmt.body]
    mov rsi, r12
    call collect_assigned
    jmp .out
.forc:
    mov rdi, [rbx+Stmt.init_s]
    mov rsi, r12
    call collect_assigned
    mov rdi, [rbx+Stmt.step_s]
    mov rsi, r12
    call collect_assigned
    jmp .body
.case:
    xor r13d, r13d
.arms:
    cmp r13d, [rbx+Stmt.narms]
    jge .out
    imul rax, r13, Arm_size
    add rax, [rbx+Stmt.arms]
    inc r13d
    mov r14, rax
    mov rdi, [r14+Arm.guard]
    mov rsi, r12
    call collect_ref_args
    mov rdi, [r14+Arm.body]
    mov rsi, r12
    call collect_assigned
    jmp .arms
.block:
    xor r13d, r13d
.stmts:
    cmp r13d, [rbx+Stmt.nstmts]
    jge .out
    mov rax, [rbx+Stmt.stmts]
    mov rdi, [rax+r13*8]
    inc r13d
    mov rsi, r12
    call collect_assigned
    jmp .stmts
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void forget_narrowings_in(FnCtx *ctx = rdi, Stmt *body = rsi, Stmt *extra = rdx)
;   Before a loop: whatever is assigned inside it is no longer known to be a T.
;   rbx = ctx, r12 = extra, r13d = index
; ---------------------------------------------------------------------------
forget_narrowings_in:
    LOCALS_BEGIN
    LOCAL .v_names, 16
    LOCAL .v_owner, 8
    ENTER
    mov rbx, rdi
    mov r12, rdx
    ZEROVEC rbp+.v_names
    mov rdi, rsi
    lea rsi, [rbp+.v_names]
    call collect_assigned
    mov rdi, r12
    lea rsi, [rbp+.v_names]
    call collect_assigned
    xor r13d, r13d
.next:
    cmp r13d, [rbp+.v_names+Vec.len]
    jge .out
    mov rax, [rbp+.v_names]
    mov rsi, [rax+r13*8]
    inc r13d
    mov qword [rbp+.v_owner], 0
    mov rdi, rbx
    lea rdx, [rbp+.v_owner]
    call lookup_local
    test rax, rax
    je .next
    mov rcx, [rbp+.v_owner]
    cmp rcx, rbx
    jne .next
    mov qword [rax+CVar.narrowed], 0
    jmp .next
.out:
    LEAVE_RET

; ---------------------------------------------------------------------------
; void check_body_stmts(FnCtx *ctx = rdi, Stmt *s = rsi, StmtVec *out = rdx)
;   A statement (or the statements of a block) in a scope of its own, collected in out.
;   rbx = ctx, r12 = s, r13 = the saved ctx->out, r14d = index
; ---------------------------------------------------------------------------
check_body_stmts:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    mov r13, [rbx+FnCtx.out]
    mov [rbx+FnCtx.out], rdx
    mov rdi, rbx
    call push_scope
    cmp dword [r12+Stmt.kind], S_BLOCK
    jne .single
    xor r14d, r14d
.next:
    cmp r14d, [r12+Stmt.nstmts]
    jge .after
    mov rax, [r12+Stmt.stmts]
    mov rsi, [rax+r14*8]
    inc r14d
    mov rdi, rbx
    call check_stmt
    jmp .next
.single:
    mov rdi, rbx
    mov rsi, r12
    call check_stmt
.after:
    mov rdi, rbx
    call pop_scope
    mov [rbx+FnCtx.out], r13
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static CExpr *unchecked_add(CExpr *a = rdi, int64_t k = rsi, Loc *loc = rdx)
;   a + k with no overflow test.        rbx = a, r12 = loc
unchecked_add:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rdx
    mov rdi, rsi
    mov rsi, [rbx+CExpr.type]
    mov rdx, r12
    call ce_int_p
    mov rdx, rax
    mov edi, OP_ADD
    mov rsi, rbx
    mov rcx, [rbx+CExpr.type]
    mov r8, r12
    call ce_bin_p
    mov byte [rax+CExpr.checked], 0
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void emit_contract_checks(FnCtx *ctx, Expr **conds, int n, int stop)
;   rdi = ctx, rsi = conds, edx = n, ecx = stop (a StopKind). Checks each condition as a
;   contract and emits a CS_CHECK for it. The first time `requires` / `ensures` are
;   emitted for the function, they are also recorded in it for the prover.
;   rbx = ctx, r12 = conds, r13d = n, r14d = stop, r15 = ctx->fn
; ---------------------------------------------------------------------------
emit_contract_checks:
    LOCALS_BEGIN
    LOCAL .v_save_in, 8
    LOCAL .v_save_q, 8
    LOCAL .v_rec_req, 8
    LOCAL .v_rec_ens, 8
    LOCAL .v_i, 8
    LOCAL .v_c, 8                      ; the condition just checked
    LOCAL .v_s, 8                      ; the statement just made
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov r14d, ecx
    movzx eax, byte [rbx+FnCtx.in_contract]
    mov [rbp+.v_save_in], rax
    movzx eax, byte [rbx+FnCtx.allow_quant]
    mov [rbp+.v_save_q], rax
    mov byte [rbx+FnCtx.in_contract], 1
    mov byte [rbx+FnCtx.allow_quant], 1
    mov r15, [rbx+FnCtx.fn]
    xor eax, eax                      ; record_req = stop == STOP_REQUIRES && n && !f->req
    cmp r14d, STOP_REQUIRES
    jne .no_req
    test r13d, r13d
    je .no_req
    cmp qword [r15+Func.req], 0
    jne .no_req
    mov eax, 1
.no_req:
    mov [rbp+.v_rec_req], rax
    xor eax, eax                      ; record_ens = stop == STOP_ENSURES && n && !f->ens
    cmp r14d, STOP_ENSURES
    jne .no_ens
    test r13d, r13d
    je .no_ens
    cmp qword [r15+Func.ens], 0
    jne .no_ens
    mov eax, 1
.no_ens:
    mov [rbp+.v_rec_ens], rax
    cmp qword [rbp+.v_rec_req], 0
    je .skip_req
    movsxd rdi, r13d
    shl rdi, 3
    call xalloc
    mov [r15+Func.req], rax
    mov [r15+Func.nreq], r13d
.skip_req:
    cmp qword [rbp+.v_rec_ens], 0
    je .skip_ens
    movsxd rdi, r13d
    shl rdi, 3
    call xalloc
    mov [r15+Func.ens], rax
    mov [r15+Func.nens], r13d
    mov rax, [rbx+FnCtx.result_var]
    mov [r15+Func.ens_result], rax
.skip_ens:
    mov qword [rbp+.v_i], 0
.loop:
    mov eax, [rbp+.v_i]
    cmp eax, r13d
    jge .done
    mov rax, [rbp+.v_i]
    mov rsi, [r12+rax*8]
    mov rdi, rbx
    lea rdx, [str_a_contract]
    call check_cond
    mov [rbp+.v_c], rax
    mov rdi, rax                      ; note_contract_cond(c, "requires" / "ensures" / "invariant")
    lea rsi, [str_requires]
    cmp r14d, STOP_REQUIRES
    je .named
    lea rsi, [str_ensures]
    cmp r14d, STOP_ENSURES
    je .named
    lea rsi, [str_invariant]
.named:
    call note_contract_cond
    mov rax, [rbp+.v_i]
    mov rcx, [r12+rax*8]              ; conds[i]
    mov rdi, [rbp+.v_c]
    mov esi, r14d
    xor edx, edx
    mov r8d, [rcx+Expr.loc+8]
    mov rcx, [rcx+Expr.loc]
    call cs_check
    mov [rbp+.v_s], rax
    mov rdi, rbx
    mov rsi, rax
    call emit
    cmp qword [rbp+.v_rec_req], 0
    je .no_rec_req
    mov rax, [r15+Func.req]
    mov rcx, [rbp+.v_i]
    mov rdx, [rbp+.v_s]
    mov [rax+rcx*8], rdx
.no_rec_req:
    cmp qword [rbp+.v_rec_ens], 0
    je .no_rec_ens
    mov rax, [r15+Func.ens]
    mov rcx, [rbp+.v_i]
    mov rdx, [rbp+.v_c]
    mov [rax+rcx*8], rdx
.no_rec_ens:
    inc qword [rbp+.v_i]
    jmp .loop
.done:
    mov rax, [rbp+.v_save_in]
    mov [rbx+FnCtx.in_contract], al
    mov rax, [rbp+.v_save_q]
    mov [rbx+FnCtx.allow_quant], al
    LEAVE_RET

; static void emit_class_invariants(FnCtx *ctx = rdi)
;   A class's invariants hold whenever none of its methods is running: each method tests
;   them coming in and going out.
emit_class_invariants:
    mov edx, [rdi+FnCtx.nclass_inv]
    test edx, edx
    je .none
    mov rsi, [rdi+FnCtx.class_inv]
    mov ecx, STOP_INVARIANT
    jmp emit_contract_checks
.none:
    ret


; ===========================================================================
; for ... in
; ===========================================================================

; static CVar *declare_local_p(FnCtx *ctx = rdi, const char *name = rsi, Type *type = rdx,
;                              Loc *loc = rcx, bool is_fixed = r8d, bool has_init = r9d)
declare_local_p:
    sub rsp, 24                       ; room for the seventh argument; keeps rsp aligned
    mov [rsp], r9
    mov r9d, r8d
    mov r8d, [rcx+8]
    mov rcx, [rcx]
    call declare_local
    add rsp, 24
    ret

; ---------------------------------------------------------------------------
; static void declare_loop_var(FnCtx *ctx = rdi, const char *name = rsi,
;                              CExpr *value = rdx, Loc *loc = rcx)
;   A `fixed` variable that counts as used, set to `value` by a statement.
;   rbx = ctx, r12 = value, r13 = loc, r14 = the variable
; ---------------------------------------------------------------------------
declare_loop_var:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rdx
    mov r13, rcx
    mov rdx, [r12+CExpr.type]
    mov r8d, 1
    mov r9d, 1
    call declare_local_p              ; rdi, rsi, rcx unchanged
    mov r14, rax
    mov byte [r14+CVar.used], 1
    mov rdi, r14
    mov rsi, r12
    mov rdx, r13
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void bind_loop_vars(FnCtx *ctx = rdi, ForVars *fv = rsi, Loc *loc = rdx,
;                            CExpr *elem = rcx, CExpr *key = r8)
;   The variables of one pass of a loop: a pattern for the element, or one name for
;   the element, or two names for the key (position, count) and the element.
;   rbx = ctx, r12 = fv, r13 = loc, r14 = elem, r15 = key
; ---------------------------------------------------------------------------
bind_loop_vars:
    LOCALS_BEGIN
    LOCAL .v_tmp, 8
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15, r8
    cmp qword [r12+ForVars.pat], 0
    je .names
    mov rdi, rbx                      ; tmp = new_tmp(ctx, elem->type); emit(let tmp = elem)
    mov rsi, [r14+CExpr.type]
    call new_tmp
    mov [rbp+.v_tmp], rax
    mov rdi, rax
    mov rsi, r14
    mov rdx, r13
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, [rbp+.v_tmp]
    mov rsi, r13
    call ce_var_p
    mov rdi, rbx                      ; bind_pattern(ctx, fv->pat, ce_var(tmp), true)
    mov rsi, [r12+ForVars.pat]
    mov rdx, rax
    mov ecx, 1
    call bind_pattern
    jmp .out
.names:
    cmp qword [r12+ForVars.v2], 0
    je .one
    mov rdi, rbx
    mov rsi, [r12+ForVars.v1]
    mov rdx, r15
    lea rcx, [r12+ForVars.loc]
    call declare_loop_var
    mov rdi, rbx
    mov rsi, [r12+ForVars.v2]
    mov rdx, r14
    lea rcx, [r12+ForVars.loc]
    call declare_loop_var
    jmp .out
.one:
    mov rdi, rbx
    mov rsi, [r12+ForVars.v1]
    mov rdx, r14
    lea rcx, [r12+ForVars.loc]
    call declare_loop_var
.out:
    LEAVE_RET

; ---------------------------------------------------------------------------
; static void flow_join_loop(FnCtx *ctx = rdi, const Flow *f0 = rsi)
;   After a loop body: what is known is what was known before the loop (f0), except that
;   anything the body may have assigned is now "maybe assigned".
;       Flow fb = ctx->flow; ctx->flow = f0; ctx->flow.maybe |= fb.maybe;
; ---------------------------------------------------------------------------
flow_join_loop:
    movups xmm0, [rdi+FnCtx.flow+Flow.maybe]
    movups xmm1, [rdi+FnCtx.flow+Flow.maybe+16]
    mov r8, rdi
    lea rdi, [r8+FnCtx.flow]
    COPYFLOW
    movups xmm2, [r8+FnCtx.flow+Flow.maybe]
    orps xmm2, xmm0
    movups [r8+FnCtx.flow+Flow.maybe], xmm2
    movups xmm2, [r8+FnCtx.flow+Flow.maybe+16]
    orps xmm2, xmm1
    movups [r8+FnCtx.flow+Flow.maybe+16], xmm2
    ret

; ---------------------------------------------------------------------------
; void lower_forin(FnCtx *ctx, ForVars *fv, Expr *iter_ast, bool is_ref, Loc loc,
;                  void (*body_fn)(FnCtx *, void *), void *arg)
;   rdi = ctx, rsi = fv, rdx = iter_ast, cl = is_ref, r8:r9d = loc,
;   [rbp+16] = body_fn, [rbp+24] = arg.
;   Turns a `for ... in` loop into a CS_LOOP over hidden variables. The caller supplies
;   body_fn, which checks the loop body once the loop variables are declared.
;   rbx = ctx, r12 = fv, r13 = iter_ast, r14d = is_ref, r15 = root of a `for ref` place
; ---------------------------------------------------------------------------
lower_forin:
    LOCALS_BEGIN
    LOCAL .v_loc, 16
    LOCAL .v_loop, 8                   ; the CS_LOOP being built
    LOCAL .v_body, 16                  ; StmtVec
    LOCAL .v_step, 16                  ; StmtVec
    LOCAL .v_inner, 16                 ; StmtVec
    LOCAL .v_f0, Flow_size
    LOCAL .v_save_break, 8
    LOCAL .v_save_out, 8
    LOCAL .v_locked, 8                 ; the variable made read-only for the loop, or NULL
    LOCAL .v_lockvar, 8
    LOCAL .v_iter, 8                   ; CExpr *iter
    LOCAL .v_it, 8                     ; Type *it = iter->type
    LOCAL .v_place, 8
    LOCAL .v_i, 8
    LOCAL .v_n, 8
    LOCAL .v_src, 8
    LOCAL .v_clen, 8
    LOCAL .v_sv, 8
    LOCAL .v_cnt, 8
    LOCAL .v_nx, 8
    LOCAL .v_elem, 8
    LOCAL .v_key, 8
    LOCAL .v_t1, 8
    LOCAL .v_t2, 8
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    movzx r14d, cl
    mov [rbp+.v_loc], r8
    mov [rbp+.v_loc+8], r9d
    mov rdi, rbx
    call push_scope                   ; holds the loop's hidden variables
    mov edi, CS_LOOP
    lea rsi, [rbp+.v_loc]
    call cs_new_p
    mov [rbp+.v_loop], rax
    ZEROVEC rbp+.v_body
    ZEROVEC rbp+.v_step
    ZEROVEC rbp+.v_inner
    movzx eax, byte [rbx+FnCtx.break_seen]
    mov [rbp+.v_save_break], rax
    mov qword [rbp+.v_locked], 0
    mov qword [rbp+.v_src], 0
    mov qword [rbp+.v_clen], 0
    mov qword [rbp+.v_key], 0
    test r14d, r14d
    je .general

    ; ---- for ref x in xs: the element is an alias of xs[i] -------------------------------
    mov rdi, rbx
    mov rsi, r13
    mov edx, 1
    lea rcx, [str_what_ref]
    call check_place
    mov [rbp+.v_place], rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_LIST
    je .ref_list
    cmp dword [rcx+Type.kind], TY_ERROR
    je .pop_return
    mov rdi, rcx
    call type_str
    mov rcx, rax
    ERRAT r13+Expr.loc, fmt_ref_not_list
    jmp .pop_return
.ref_list:
    cmp qword [r12+ForVars.v1], 0
    je .ref_names
    cmp qword [r12+ForVars.v2], 0
    je .ref_ok
.ref_names:
    ERRAT r12+ForVars.loc, fmt_ref_one_name
    jmp .pop_return
.ref_ok:
    mov rdi, rbx
    mov rsi, [rbp+.v_place]
    call stabilize_place
    mov [rbp+.v_place], rax
    mov rdi, rax
    call place_root
    mov r15, rax                      ; root
    mov rdi, rbx                      ; n = new_tmp(int), i = new_tmp(int)
    mov rsi, [t_int]
    call new_tmp
    mov [rbp+.v_n], rax
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rbp+.v_i], rax
    mov rdi, [rbp+.v_place]                ; let n = len(copy of place)
    call ce_copy
    mov rcx, rax
    mov edi, I_LEN
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_intr1_p
    mov rdi, [rbp+.v_n]
    mov rsi, rax
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    xor edi, edi                      ; let i = 0
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_int_p
    mov rdi, [rbp+.v_i]
    mov rsi, rax
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    CEVAR [rbp+.v_i]                       ; loop->e = i < n
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_n]
    mov rdx, rax
    mov edi, OP_LT
    mov rsi, [rbp+.v_t1]
    lea rcx, [rbp+.v_loc]
    call ce_cmp_p
    mov rcx, [rbp+.v_loop]
    mov [rcx+CStmt.e], rax
    lea rdi, [rbp+.v_step]                 ; step: i = i + 1
    mov rsi, [rbp+.v_i]
    lea rdx, [rbp+.v_loc]
    call push_incr_step
    lea rdi, [rbp+.v_f0]
    lea rsi, [rbx+FnCtx.flow]
    COPYFLOW                          ; f0 = ctx->flow
    inc dword [rbx+FnCtx.loop_depth]
    mov byte [rbx+FnCtx.break_seen], 0
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save_out], rax
    lea rax, [rbp+.v_body]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    mov rax, [rbp+.v_place]                ; x = declare_local(ctx, fv->v1, place->type->elem, fv->loc, false, true)
    mov rax, [rax+CExpr.type]
    mov rdx, [rax+Type.elem]
    mov rdi, rbx
    mov rsi, [r12+ForVars.v1]
    lea rcx, [r12+ForVars.loc]
    xor r8d, r8d
    mov r9d, 1
    call declare_local_p
    mov [rbp+.v_t2], rax                   ; x
    mov rdi, [rbp+.v_place]                ; x->alias = ce_index(copy of place, i, elem type, true, loc)
    call ce_copy
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov rdi, [rbp+.v_t1]
    mov rsi, rax
    mov rax, [rbp+.v_place]
    mov rax, [rax+CExpr.type]
    mov rdx, [rax+Type.elem]
    mov ecx, 1
    lea r8, [rbp+.v_loc]
    call ce_index_p
    mov rcx, [rbp+.v_t2]
    mov [rcx+CVar.alias], rax
    mov byte [rcx+CVar.used], 1
    test r15, r15
    je .ref_body
    mov byte [r15+CVar.mutated], 1
.ref_body:
    mov rdi, rbx
    mov rsi, [rbp+24]
    call [rbp+16]                     ; body_fn(ctx, arg)
    mov rdi, rbx
    call pop_scope
    mov rax, [rbp+.v_save_out]
    mov [rbx+FnCtx.out], rax
    jmp .finish

    ; ---- the general case ----------------------------------------------------------------
.general:
    mov rdi, rbx
    mov rsi, r13
    xor edx, edx
    call check_expr
    mov [rbp+.v_iter], rax
    mov rcx, [rax+CExpr.type]
    mov [rbp+.v_it], rcx
    cmp dword [rcx+Type.kind], TY_ERROR
    je .pop_return
    cmp dword [rcx+Type.kind], TY_EMPTY_LIST
    jne .kind_check
    mov rdi, [t_int]                  ; an empty list loops over ints
    call type_list
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rbp+.v_iter]
    mov rcx, [rbp+.v_loc]
    mov r8d, [rbp+.v_loc+8]
    lea r9, [str_what_loop]
    call coerce
    mov [rbp+.v_iter], rax
    mov rcx, [rax+CExpr.type]
    mov [rbp+.v_it], rcx
.kind_check:
    mov rcx, [rbp+.v_it]
    mov eax, [rcx+Type.kind]
    cmp eax, TY_LIST
    je .kind_ok
    cmp eax, TY_SET
    je .kind_ok
    cmp eax, TY_MAP
    je .kind_ok
    cmp eax, TY_STRING
    je .kind_ok
    cmp eax, TY_RANGE
    je .kind_ok
    cmp eax, TY_STREAM
    je .kind_ok
    cmp eax, TY_PY
    je .kind_ok
    mov rdi, rcx
    call type_str
    mov rcx, rax
    ERRAT r13+Expr.loc, fmt_cannot_loop
    jmp .pop_return
.kind_ok:
    cmp eax, TY_PY
    jne .not_py
    ; whatever Python can go through with its own `for`: iterate it as a stream of Py
    mov rdi, rbx
    mov rsi, [t_py]
    call new_tmp
    mov [rbp+.v_t1], rax                   ; pit
    mov edi, I_PY_ITER
    mov rsi, [t_py]
    lea rdx, [rbp+.v_loc]
    mov rcx, [rbp+.v_iter]
    call ce_intr1_p
    mov rdi, [rbp+.v_t1]
    mov rsi, rax
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    CEVAR [rbp+.v_t1]
    mov [rbp+.v_iter], rax
    mov rdi, [t_py]
    call type_stream
    mov [rbp+.v_it], rax
.not_py:
    mov rcx, [rbp+.v_it]
    cmp dword [rcx+Type.kind], TY_STREAM
    jne .not_stream

    ; ---- a stream: ask it for values until it has none left -----------------------------
    mov rdi, rbx                      ; sv, cnt, nx = new_tmp(...), in this order
    mov rax, [rbp+.v_iter]
    mov rsi, [rax+CExpr.type]
    call new_tmp
    mov [rbp+.v_sv], rax
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rbp+.v_cnt], rax
    mov rax, [rbp+.v_it]
    mov rdi, [rax+Type.elem]
    call type_opt
    mov rsi, rax
    mov rdi, rbx
    call new_tmp
    mov [rbp+.v_nx], rax
    mov rax, [rbp+.v_iter]                 ; sv->fresh_stream = iter is a call of a generator
    xor ecx, ecx
    cmp dword [rax+CExpr.kind], CE_CALL
    jne .fresh_set
    mov rdx, [rax+CExpr.fn]
    test rdx, rdx
    je .fresh_set
    cmp byte [rdx+Func.is_generator], 0
    je .fresh_set
    mov ecx, 1
.fresh_set:
    mov rdx, [rbp+.v_sv]
    mov [rdx+CVar.fresh_stream], cl
    mov rdi, [rbp+.v_sv]
    mov rsi, [rbp+.v_iter]
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    xor edi, edi                      ; let cnt = 0
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_int_p
    mov rdi, [rbp+.v_cnt]
    mov rsi, rax
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    lea rdi, [rbp+.v_step]                 ; step: cnt = cnt + 1
    mov rsi, [rbp+.v_cnt]
    lea rdx, [rbp+.v_loc]
    call push_incr_step
    lea rdi, [rbp+.v_f0]
    lea rsi, [rbx+FnCtx.flow]
    COPYFLOW
    inc dword [rbx+FnCtx.loop_depth]
    mov byte [rbx+FnCtx.break_seen], 0
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save_out], rax
    lea rax, [rbp+.v_body]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    CEVAR [rbp+.v_sv]                      ; let nx = next(sv)
    mov rcx, rax
    mov rax, [rbp+.v_iter]
    mov rax, [rax+CExpr.type]
    mov edi, I_STREAM_NEXT
    cmp dword [rax+Type.kind], TY_PY
    jne .next_op
    mov edi, I_PY_NEXT
.next_op:
    mov rax, [rbp+.v_nx]
    mov rsi, [rax+CVar.type]
    lea rdx, [rbp+.v_loc]
    call ce_intr1_p
    mov rdi, [rbp+.v_nx]
    mov rsi, rax
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov edi, CS_IF                    ; if !has(nx) { break }
    lea rsi, [rbp+.v_loc]
    call cs_new_p
    mov [rbp+.v_t1], rax                   ; stop
    mov edi, CE_OPT_HAS
    mov rsi, [t_bool]
    lea rdx, [rbp+.v_loc]
    call ce_new_p
    mov [rbp+.v_t2], rax                   ; has
    CEVAR [rbp+.v_nx]
    mov rcx, [rbp+.v_t2]
    mov [rcx+CExpr.a], rax
    mov rdi, rcx
    call ce_not
    mov rcx, [rbp+.v_t1]
    mov [rcx+CStmt.e], rax
    mov edi, 8
    call xalloc
    mov rcx, [rbp+.v_t1]
    mov [rcx+CStmt.body], rax
    mov edi, CS_BREAK
    lea rsi, [rbp+.v_loc]
    call cs_new_p
    mov rcx, [rbp+.v_t1]
    mov rdx, [rcx+CStmt.body]
    mov [rdx], rax
    mov dword [rcx+CStmt.nbody], 1
    mov rdi, rbx
    mov rsi, rcx
    call emit
    mov edi, CE_OPT_GET               ; elem = the value inside nx
    mov rax, [rbp+.v_it]
    mov rsi, [rax+Type.elem]
    lea rdx, [rbp+.v_loc]
    call ce_new_p
    mov [rbp+.v_elem], rax
    CEVAR [rbp+.v_nx]
    mov rcx, [rbp+.v_elem]
    mov [rcx+CExpr.a], rax
    CEVAR [rbp+.v_cnt]
    mov [rbp+.v_key], rax                  ; with two names, the first counts the values
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_loc]
    mov rcx, [rbp+.v_elem]
    mov r8, [rbp+.v_key]
    call bind_loop_vars
    mov rdi, rbx
    mov rsi, [rbp+24]
    call [rbp+16]
    mov rdi, rbx
    call pop_scope
    mov rax, [rbp+.v_save_out]
    mov [rbx+FnCtx.out], rax
    jmp .finish

    ; ---- list, string, set, map, range ---------------------------------------------------
.not_stream:
    cmp qword [r12+ForVars.v2], 0
    je .names_ok
    mov rax, [rbp+.v_it]
    mov eax, [rax+Type.kind]
    lea rcx, [str_set]
    cmp eax, TY_SET
    je .no_positions
    lea rcx, [str_range]
    cmp eax, TY_RANGE
    jne .names_ok
.no_positions:
    ERRAT r12+ForVars.loc, fmt_no_positions
    jmp .pop_return
.names_ok:
    xor ecx, ecx                      ; lockvar: the variable being looped over, if it is one of ours
    mov rax, [rbp+.v_iter]
    cmp dword [rax+CExpr.kind], CE_VAR
    jne .lockvar_set
    mov rdx, [rax+CExpr.var]
    cmp byte [rdx+CVar.is_tmp], 0
    jne .lockvar_set
    mov rsi, [rdx+CVar.fn]
    cmp rsi, [rbx+FnCtx.fn]
    jne .lockvar_set
    mov rcx, rdx
.lockvar_set:
    mov [rbp+.v_lockvar], rcx
    mov rdi, rbx                      ; i = new_tmp(int); (src); n = new_tmp(int)
    mov rsi, [t_int]
    call new_tmp
    mov [rbp+.v_i], rax
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rbp+.v_n], rax
    mov rax, [rbp+.v_it]
    cmp dword [rax+Type.kind], TY_RANGE
    jne .not_range
    mov rax, [rbp+.v_iter]
    cmp dword [rax+CExpr.kind], CE_RANGE
    jne .range_value
    mov rcx, [rax+CExpr.a]            ; lo, hi of a literal range
    mov [rbp+.v_t1], rcx
    mov rcx, [rax+CExpr.b]
    mov [rbp+.v_t2], rcx
    jmp .range_vars
.range_value:                         ; a range held in a value: its two halves
    mov rdi, rbx
    mov rsi, [rbp+.v_it]
    call new_tmp
    mov [rbp+.v_src], rax
    mov rdi, rax
    mov rsi, [rbp+.v_iter]
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov edi, CE_TUPLE_GET
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_new_p
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_src]
    mov rcx, [rbp+.v_t1]
    mov [rcx+CExpr.a], rax
    mov dword [rcx+CExpr.index], 0
    mov edi, CE_TUPLE_GET
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_new_p
    mov [rbp+.v_t2], rax
    CEVAR [rbp+.v_src]
    mov rcx, [rbp+.v_t2]
    mov [rcx+CExpr.a], rax
    mov dword [rcx+CExpr.index], 1
.range_vars:
    mov rdi, [rbp+.v_i]                    ; let i = lo; let n = hi
    mov rsi, [rbp+.v_t1]
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, [rbp+.v_n]
    mov rsi, [rbp+.v_t2]
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    jmp .bounds_done
.not_range:
    mov rdi, rbx                      ; src = a private view of what is looped over
    mov rsi, [rbp+.v_it]
    call new_tmp
    mov [rbp+.v_src], rax
    mov byte [rax+CVar.is_snapshot], 1
    mov rdi, rax
    mov rsi, [rbp+.v_iter]
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    xor edi, edi                      ; let i = 0
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_int_p
    mov rdi, [rbp+.v_i]
    mov rsi, rax
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    CEVAR [rbp+.v_src]                     ; let n = len(src), or the capacity of the table
    mov rcx, rax
    mov rax, [rbp+.v_it]
    mov edi, I_LEN
    cmp dword [rax+Type.kind], TY_LIST
    je .len_op
    cmp dword [rax+Type.kind], TY_STRING
    je .len_op
    mov edi, I_MAP_CAP
.len_op:
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_intr1_p
    mov rdi, [rbp+.v_n]
    mov rsi, rax
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbp+.v_it]
    cmp dword [rax+Type.kind], TY_STRING
    jne .bounds_done
    mov rdi, rbx                      ; a string: clen = length of the current character
    mov rsi, [t_int]
    call new_tmp
    mov [rbp+.v_clen], rax
    mov edi, 1
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_int_p
    mov rdi, [rbp+.v_clen]
    mov rsi, rax
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
.bounds_done:
    CEVAR [rbp+.v_i]                       ; loop->e = i < n
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_n]
    mov rdx, rax
    mov edi, OP_LT
    mov rsi, [rbp+.v_t1]
    lea rcx, [rbp+.v_loc]
    call ce_cmp_p
    mov rcx, [rbp+.v_loop]
    mov [rcx+CStmt.e], rax
    cmp qword [rbp+.v_clen], 0
    je .step_one
    CEVAR [rbp+.v_i]                       ; step: i = i + clen, no overflow test
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_clen]
    mov rdx, rax
    mov edi, OP_ADD
    mov rsi, [rbp+.v_t1]
    mov rcx, [t_int]
    lea r8, [rbp+.v_loc]
    call ce_bin_p
    mov byte [rax+CExpr.checked], 0
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov rdi, rax
    mov rsi, [rbp+.v_t1]
    lea rdx, [rbp+.v_loc]
    call cs_assign_p
    lea rdi, [rbp+.v_step]
    mov rsi, rax
    call vec_push8
    jmp .steps_done
.step_one:
    lea rdi, [rbp+.v_step]                 ; step: i = i + 1
    mov rsi, [rbp+.v_i]
    lea rdx, [rbp+.v_loc]
    call push_incr_step
.steps_done:
    lea rdi, [rbp+.v_f0]
    lea rsi, [rbx+FnCtx.flow]
    COPYFLOW
    inc dword [rbx+FnCtx.loop_depth]
    mov byte [rbx+FnCtx.break_seen], 0
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save_out], rax
    lea rax, [rbp+.v_inner]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    ; the element(s) for this pass
    mov qword [rbp+.v_elem], 0
    mov qword [rbp+.v_key], 0
    mov rax, [rbp+.v_it]
    mov eax, [rax+Type.kind]
    cmp eax, TY_RANGE
    je .el_range
    cmp eax, TY_LIST
    je .el_list
    cmp eax, TY_STRING
    je .el_string
    cmp eax, TY_SET
    je .el_set
    cmp eax, TY_MAP
    je .el_map
    jmp .elements_done
.el_range:
    CEVAR [rbp+.v_i]
    mov [rbp+.v_elem], rax
    jmp .elements_done
.el_list:
    CEVAR [rbp+.v_src]
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov rdi, [rbp+.v_t1]
    mov rsi, rax
    mov rax, [rbp+.v_it]
    mov rdx, [rax+Type.elem]
    xor ecx, ecx
    lea r8, [rbp+.v_loc]
    call ce_index_p
    mov [rbp+.v_elem], rax
    CEVAR [rbp+.v_i]
    mov [rbp+.v_key], rax
    jmp .elements_done
.el_string:
    CEVAR [rbp+.v_src]                     ; clen = charlen(src, i)
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov r8, rax
    mov rcx, [rbp+.v_t1]
    mov edi, I_STR_CHARLEN
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_intr2_p
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_clen]
    mov rdi, rax
    mov rsi, [rbp+.v_t1]
    lea rdx, [rbp+.v_loc]
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    CEVAR [rbp+.v_src]                     ; elem = decode(src, i)
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov r8, rax
    mov rcx, [rbp+.v_t1]
    mov edi, I_STR_DECODE
    mov rsi, [t_char]
    lea rdx, [rbp+.v_loc]
    call ce_intr2_p
    mov [rbp+.v_elem], rax
    CEVAR [rbp+.v_i]
    mov [rbp+.v_key], rax
    jmp .elements_done
.el_set:
    CEVAR [rbp+.v_src]
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov r8, rax
    mov rcx, [rbp+.v_t1]
    mov edi, I_MAP_KEY_AT
    mov rax, [rbp+.v_it]
    mov rsi, [rax+Type.elem]
    lea rdx, [rbp+.v_loc]
    call ce_intr2_p
    mov [rbp+.v_elem], rax
    jmp .elements_done
.el_map:
    CEVAR [rbp+.v_src]
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov r8, rax
    mov rcx, [rbp+.v_t1]
    mov edi, I_MAP_KEY_AT
    mov rax, [rbp+.v_it]
    mov rsi, [rax+Type.elem]
    lea rdx, [rbp+.v_loc]
    call ce_intr2_p
    mov [rbp+.v_key], rax
    mov [rbp+.v_elem], rax                 ; with one name, the key is the element
    cmp qword [r12+ForVars.v2], 0
    je .elements_done
    CEVAR [rbp+.v_src]
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov r8, rax
    mov rcx, [rbp+.v_t1]
    mov edi, I_MAP_VAL_AT
    mov rax, [rbp+.v_it]
    mov rsi, [rax+Type.val]
    lea rdx, [rbp+.v_loc]
    call ce_intr2_p
    mov [rbp+.v_elem], rax
.elements_done:
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_loc]
    mov rcx, [rbp+.v_elem]
    mov r8, [rbp+.v_key]
    call bind_loop_vars
    mov rax, [rbp+.v_lockvar]              ; the list being looped over cannot be changed in the body
    test rax, rax
    je .no_lock
    cmp byte [rax+CVar.locked], 0
    jne .no_lock
    mov byte [rax+CVar.locked], 1
    mov [rbp+.v_locked], rax
.no_lock:
    mov rdi, rbx
    mov rsi, [rbp+24]
    call [rbp+16]
    mov rdi, rbx
    call pop_scope
    mov rax, [rbp+.v_save_out]
    mov [rbx+FnCtx.out], rax
    mov rax, [rbp+.v_it]
    mov eax, [rax+Type.kind]
    cmp eax, TY_SET
    je .live
    cmp eax, TY_MAP
    je .live
    mov rax, [rbp+.v_inner]                ; body = inner
    mov [rbp+.v_body], rax
    mov rax, [rbp+.v_inner+8]
    mov [rbp+.v_body+8], rax
    jmp .finish
.live:                                ; skip slots whose entry was removed: if live(src, i) { inner }
    mov edi, CS_IF
    lea rsi, [rbp+.v_loc]
    call cs_new_p
    mov [rbp+.v_t2], rax
    CEVAR [rbp+.v_src]
    mov [rbp+.v_t1], rax
    CEVAR [rbp+.v_i]
    mov r8, rax
    mov rcx, [rbp+.v_t1]
    mov edi, I_MAP_LIVE
    mov rsi, [t_bool]
    lea rdx, [rbp+.v_loc]
    call ce_intr2_p
    mov rcx, [rbp+.v_t2]
    mov [rcx+CStmt.e], rax
    STORE_VEC rcx, CStmt.body, CStmt.nbody, rbp+.v_inner
    lea rdi, [rbp+.v_body]
    mov rsi, rcx
    call vec_push8

.finish:
    mov rax, [rbp+.v_locked]
    test rax, rax
    je .unlocked
    mov byte [rax+CVar.locked], 0
.unlocked:
    dec dword [rbx+FnCtx.loop_depth]
    mov rdi, rbx
    lea rsi, [rbp+.v_f0]
    call flow_join_loop
    mov byte [rbx+FnCtx.flow+Flow.dead], 0
    mov rax, [rbp+.v_save_break]
    mov [rbx+FnCtx.break_seen], al
    mov rcx, [rbp+.v_loop]
    STORE_VEC rcx, CStmt.body, CStmt.nbody, rbp+.v_body
    STORE_VEC rcx, CStmt.step, CStmt.nstep, rbp+.v_step
    mov rdi, rbx
    mov rsi, rcx
    call emit
.pop_return:
    mov rdi, rbx
    call pop_scope
    LEAVE_RET

; ---------------------------------------------------------------------------
; static void push_incr_step(StmtVec *step = rdi, CVar *v = rsi, Loc *loc = rdx)
;   step.push(v = v + 1), the addition without an overflow test.
;   rbx = step, r12 = v, r13 = loc, r14 = v + 1
; ---------------------------------------------------------------------------
push_incr_step:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rdi, r12
    mov rsi, r13
    call ce_var_p
    mov rdi, rax
    mov esi, 1
    mov rdx, r13
    call unchecked_add
    mov r14, rax
    mov rdi, r12
    mov rsi, r13
    call ce_var_p
    mov rdi, rax
    mov rsi, r14
    mov rdx, r13
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call vec_push8
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static void forin_stmt_body(FnCtx *ctx = rdi, void *arg = rsi)
;   The body of a plain `for ... in` (arg is the Stmt): the invariants, then the statements,
;   all in the scope lower_forin has opened.     rbx = ctx, r12 = s, r13d = index
forin_stmt_body:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov rsi, [r12+Stmt.invariants]
    mov edx, [r12+Stmt.ninvariants]
    mov ecx, STOP_INVARIANT
    call emit_contract_checks
    xor r13d, r13d
.next:
    mov rax, [r12+Stmt.body]
    cmp r13d, [rax+Stmt.nstmts]
    jge .out
    mov rcx, [rax+Stmt.stmts]
    mov rsi, [rcx+r13*8]
    inc r13d
    mov rdi, rbx
    call check_stmt
    jmp .next
.out:
    pop r13
    pop r12
    pop rbx
    ret

; static void check_forin(FnCtx *ctx = rdi, Stmt *s = rsi)
check_forin:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    cmp byte [r12+Stmt.is_parallel], 0
    je .plain
    mov rdi, rbx
    mov rsi, r12
    call check_parallel_for
    jmp .out
.plain:
    mov rdi, rbx
    mov rsi, [r12+Stmt.body]
    xor edx, edx
    call forget_narrowings_in
    sub rsp, 16                       ; the two arguments that do not fit in registers
    lea rax, [forin_stmt_body]
    mov [rsp], rax
    mov [rsp+8], r12
    mov rdi, rbx
    lea rsi, [r12+Stmt.fv]
    mov rdx, [r12+Stmt.iter]
    movzx ecx, byte [r12+Stmt.is_ref]
    mov r8, [r12+Stmt.loc]
    mov r9d, [r12+Stmt.loc+8]
    call lower_forin
    add rsp, 16
.out:
    pop r13
    pop r12
    pop rbx
    ret

; ===========================================================================
; Assignment
; ===========================================================================

; ---------------------------------------------------------------------------
; static void note_assigned(FnCtx *ctx = rdi, CExpr *place = rsi, Loc *loc = rdx)
;   The place was given a value: a variable is now assigned (and no longer narrowed); so
;   is the field of `this` in a constructor.      rbx = ctx, r12 = place, r13 = loc
; ---------------------------------------------------------------------------
note_assigned:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp dword [r12+CExpr.kind], CE_VAR
    jne .field
    mov rsi, [r12+CExpr.var]
    mov rdi, rbx
    mov rdx, [r13]
    mov ecx, [r13+8]
    call da_assign
    mov rax, [r12+CExpr.var]
    mov qword [rax+CVar.narrowed], 0
    jmp .out
.field:
    cmp byte [rbx+FnCtx.in_ctor], 0
    je .out
    cmp qword [rbx+FnCtx.field_proxy], 0
    je .out
    cmp dword [r12+CExpr.kind], CE_FIELD
    jne .out
    mov rax, [r12+CExpr.a]
    cmp dword [rax+CExpr.kind], CE_VAR
    jne .out
    mov rcx, [rax+CExpr.var]
    cmp rcx, [rbx+FnCtx.this_var]
    jne .out
    movsxd rax, dword [r12+CExpr.index]
    cmp eax, [rbx+FnCtx.nfield_proxy]
    jge .out
    mov rcx, [rbx+FnCtx.field_proxy]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    mov rdx, [r13]
    mov ecx, [r13+8]
    call da_assign
.out:
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void check_assign(FnCtx *ctx = rdi, Stmt *s = rsi)
;   `a, b = x, y;`  `a = x;`  `a op= x;`  `a++;`
;   rbx = ctx, r12 = s, r13 = place, r14 = the right side, r15d = binary operator
; ---------------------------------------------------------------------------
check_assign:
    LOCALS_BEGIN
    LOCAL .v_tmps, 8                   ; CVar **
    LOCAL .v_places, 8                 ; CExpr **
    LOCAL .v_i, 8
    LOCAL .v_v, 8
    LOCAL .v_read, 8
    ENTER
    mov rbx, rdi
    mov r12, rsi
    cmp dword [r12+Stmt.ntargets], 1
    jg .multi
    jmp .single

    ; ---- several targets: work out every right side first, then store -----------------
.multi:
    movsxd rdi, dword [r12+Stmt.ntargets]
    shl rdi, 3
    call xalloc
    mov [rbp+.v_tmps], rax
    movsxd rdi, dword [r12+Stmt.ntargets]
    shl rdi, 3
    call xalloc
    mov [rbp+.v_places], rax
    mov qword [rbp+.v_i], 0
.m_places:
    mov rax, [rbp+.v_i]
    cmp eax, [r12+Stmt.ntargets]
    jge .m_values_start
    mov rcx, [r12+Stmt.targets]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    mov edx, 1
    lea rcx, [str_what_assign]
    call check_place
    mov rcx, [rbp+.v_places]
    mov rdx, [rbp+.v_i]
    mov [rcx+rdx*8], rax
    inc qword [rbp+.v_i]
    jmp .m_places
.m_values_start:
    mov qword [rbp+.v_i], 0
.m_values:
    mov rax, [rbp+.v_i]
    cmp eax, [r12+Stmt.ntargets]
    jge .m_store_start
    mov rcx, [rbp+.v_places]
    mov r13, [rcx+rax*8]              ; places[i]
    mov rcx, [r12+Stmt.values]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    mov rdx, [r13+CExpr.type]
    lea rcx, [str_what_asgn]
    call check_expr_to
    mov [rbp+.v_v], rax
    mov rdi, rbx
    mov rsi, [r13+CExpr.type]
    call new_tmp
    mov rcx, [rbp+.v_tmps]
    mov rdx, [rbp+.v_i]
    mov [rcx+rdx*8], rax
    mov rdi, rax
    mov rsi, [rbp+.v_v]
    lea rdx, [r12+Stmt.loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    inc qword [rbp+.v_i]
    jmp .m_values
.m_store_start:
    mov qword [rbp+.v_i], 0
.m_store:
    mov rax, [rbp+.v_i]
    cmp eax, [r12+Stmt.ntargets]
    jge .out
    mov rcx, [rbp+.v_tmps]
    mov rdi, [rcx+rax*8]
    lea rsi, [r12+Stmt.loc]
    call ce_var_p
    mov rcx, [rbp+.v_places]
    mov rdx, [rbp+.v_i]
    mov rdi, [rcx+rdx*8]
    mov rsi, rax
    lea rdx, [r12+Stmt.loc]
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rcx, [rbp+.v_places]
    mov rdx, [rbp+.v_i]
    mov rsi, [rcx+rdx*8]
    mov rdi, rbx
    lea rdx, [r12+Stmt.loc]
    call note_assigned
    inc qword [rbp+.v_i]
    jmp .m_store

    ; ---- one target ---------------------------------------------------------------------
.single:
    cmp byte [program_uses_python], 0
    je .no_python
    mov rdi, rbx
    mov rsi, r12
    call py_assign
    test al, al
    jne .out
.no_python:
    mov rax, [r12+Stmt.targets]
    mov rsi, [rax]
    mov rdi, rbx
    mov edx, 1
    lea rcx, [str_what_assign]
    call check_place
    mov r13, rax
    mov rcx, [r13+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    jne .typed
    cmp dword [r12+Stmt.nvalues], 0
    je .out
    mov rax, [r12+Stmt.values]
    mov rsi, [rax]
    mov rdi, rbx
    xor edx, edx
    call check_expr
    jmp .out
.typed:
    cmp dword [r12+Stmt.kind], S_INCDEC
    je .compound
    cmp dword [r12+Stmt.op], T_ASSIGN
    jne .compound
    mov rax, [r12+Stmt.values]        ; a plain assignment
    mov rsi, [rax]
    mov rdi, rbx
    mov rdx, [r13+CExpr.type]
    lea rcx, [str_what_asgn]
    call check_expr_to
    mov rdi, r13
    mov rsi, rax
    lea rdx, [r12+Stmt.loc]
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, rbx
    mov rsi, r13
    lea rdx, [r12+Stmt.loc]
    call note_assigned
    jmp .out

.compound:                            ; x op= y, x++, x--
    cmp dword [r12+Stmt.kind], S_INCDEC
    jne .assign_op
    mov r15d, T_MINUS                 ; bop = op == T_INC ? T_PLUS : T_MINUS
    cmp dword [r12+Stmt.op], T_INC
    jne .have_bop
    mov r15d, T_PLUS
    jmp .have_bop
.assign_op:
    xor r15d, r15d                    ; binop_of_assign(op)
    mov eax, [r12+Stmt.op]
    sub eax, T_PLUSEQ
    cmp eax, T_SHREQ - T_PLUSEQ
    ja .have_bop
    lea rcx, [assign_ops]
    mov r15d, [rcx+rax*4]
.have_bop:
    ; `x` that may have no value yet cannot be changed in place
    cmp dword [r13+CExpr.kind], CE_VAR
    jne .stabilize
    mov rax, [r13+CExpr.var]
    mov ecx, [rax+CVar.da]
    test ecx, ecx
    js .stabilize
    mov rdx, [rax+CVar.fn]
    cmp rdx, [rbx+FnCtx.fn]
    jne .stabilize
    mov edx, ecx
    shr edx, 6
    and ecx, 63
    mov rsi, [rbx+rdx*8+FnCtx.flow+Flow.assigned]
    bt rsi, rcx
    jc .stabilize
    cmp byte [rbx+FnCtx.flow+Flow.dead], 0
    jne .stabilize
    mov rcx, [rax+CVar.name]
    ERRAT r12+Stmt.loc, fmt_may_not_have
.stabilize:
    mov rdi, rbx
    mov rsi, r13
    call stabilize_place
    mov r13, rax
    cmp dword [r12+Stmt.kind], S_INCDEC
    jne .op_assign
    mov rdi, [r13+CExpr.type]
    call type_is_number
    test al, al
    jne .is_number
    mov edi, [r12+Stmt.op]
    call tok_name
    mov r14, rax
    mov rdi, [r13+CExpr.type]
    call type_str
    mov r8, rax
    mov rcx, r14
    ERRAT r12+Stmt.loc, fmt_works_on_numbers
    jmp .out
.is_number:
    mov rdi, [r13+CExpr.type]
    call type_is_float
    test al, al
    je .int_one
    mov edi, CE_FLOAT
    mov rsi, [r13+CExpr.type]
    lea rdx, [r12+Stmt.loc]
    call ce_new_p
    mov r14, rax
    mov rcx, 0x3FF0000000000000       ; 1.0
    mov [r14+CExpr.fval], rcx
    jmp .have_rhs
.int_one:
    mov edi, 1
    mov rsi, [r13+CExpr.type]
    lea rdx, [r12+Stmt.loc]
    call ce_int_p
    mov r14, rax
    jmp .have_rhs
.op_assign:
    ; want = shift ? NULL : (list *= n) ? int : the type of the place
    xor edx, edx
    cmp r15d, T_SHL
    je .want_set
    cmp r15d, T_SHR
    je .want_set
    mov rcx, [r13+CExpr.type]
    mov rdx, rcx
    cmp dword [rcx+Type.kind], TY_LIST
    jne .want_set
    cmp r15d, T_STAR
    jne .want_set
    mov rdx, [t_int]
.want_set:
    mov rax, [r12+Stmt.values]
    mov rsi, [rax]
    mov rdi, rbx
    call check_expr
    mov r14, rax
.have_rhs:
    mov rdi, r13                      ; the read of the place: a copy of it, marked
    call ce_copy
    cmp dword [rax+CExpr.kind], CE_MAP_GET
    jne .not_map
    mov byte [rax+CExpr.checked], 1
.not_map:
    mov byte [rax+CExpr.place_read], 1
    mov rdi, rbx
    mov esi, r15d
    mov rdx, rax
    mov rcx, r14
    mov r8, [r12+Stmt.loc]
    mov r9d, [r12+Stmt.loc+8]
    call binary_values
    mov rdi, rbx
    mov rsi, rax
    mov rdx, [r13+CExpr.type]
    mov rcx, [r12+Stmt.loc]
    mov r8d, [r12+Stmt.loc+8]
    lea r9, [str_what_asgn]
    call coerce
    mov rdi, r13
    mov rsi, rax
    lea rdx, [r12+Stmt.loc]
    call cs_assign_p
    mov byte [rax+CStmt.compound], 1
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, rbx
    mov rsi, r13
    lea rdx, [r12+Stmt.loc]
    call note_assigned
.out:
    LEAVE_RET

; ===========================================================================
; `decreases`
; ===========================================================================

; ---------------------------------------------------------------------------
; A call of a function by itself, when the function has `decreases`: the measure worked
; out for the new arguments must be smaller than it was on entry, and that one not negative.
;
; CExpr *wrap_decreases(FnCtx *ctx = rdi, CExpr *c = rsi, Loc loc = rdx:ecx)
;   rbx = ctx, r12 = c, r13 = f, r14 = parameter index, r15 = off (arguments before the
;   parameters: 1 when there is an object the method is called on)
; ---------------------------------------------------------------------------
wrap_decreases:
    LOCALS_BEGIN
    LOCAL .v_loc, 16
    LOCAL .v_sv, 16                    ; StmtVec
    LOCAL .v_save_out, 8
    LOCAL .v_p, 8                      ; the parameter
    LOCAL .v_sh, 8                     ; its stand-in
    LOCAL .v_m, 8                      ; the measure
    LOCAL .v_save_c, 8
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov [rbp+.v_loc], rdx
    mov [rbp+.v_loc+8], ecx
    mov r13, [rbx+FnCtx.fn]
    ZEROVEC rbp+.v_sv
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save_out], rax
    lea rax, [rbp+.v_sv]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    mov r15d, [r12+CExpr.nargs]
    sub r15d, [r13+Func.nparams]
    xor r14d, r14d
.param:
    cmp r14d, [r13+Func.nparams]
    jge .measure
    mov rax, [r13+Func.params]
    mov rax, [rax+r14*8]
    mov [rbp+.v_p], rax
    mov edi, CVar_size
    call xalloc
    mov [rbp+.v_sh], rax
    mov rcx, [rbp+.v_p]
    mov rdx, [rcx+CVar.name]
    mov [rax+CVar.name], rdx
    mov rdx, [rcx+CVar.type]
    mov [rax+CVar.type], rdx
    call next_id
    mov rcx, [rbp+.v_sh]
    mov [rcx+CVar.id], eax
    mov rax, [rbp+.v_loc]
    mov [rcx+CVar.loc], rax
    mov eax, [rbp+.v_loc+8]
    mov [rcx+CVar.loc+8], eax
    mov [rcx+CVar.fn], r13
    mov byte [rcx+CVar.is_fixed], 1
    mov byte [rcx+CVar.has_init], 1
    mov byte [rcx+CVar.used], 1
    mov byte [rcx+CVar.is_tmp], 1
    mov dword [rcx+CVar.da], -1
    lea rdi, [fmt_d_id]
    mov esi, [rcx+CVar.id]
    xor eax, eax
    call xfmt
    mov rcx, [rbp+.v_sh]
    mov [rcx+CVar.cname], rax
    lea eax, [r14+r15]                ; i + off
    cdqe
    mov rdx, [r12+CExpr.refs]
    test rdx, rdx
    je .by_value
    cmp byte [rdx+rax], 0
    je .by_value
    mov rdx, [r12+CExpr.args]         ; a ref argument: the stand-in is an alias of it
    mov rdx, [rdx+rax*8]
    mov [rcx+CVar.alias], rdx
    jmp .declared
.by_value:
    mov rdx, [r12+CExpr.args]
    mov rsi, [rdx+rax*8]
    mov rdi, rcx
    lea rdx, [rbp+.v_loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, [rbp+.v_sh]
    lea rsi, [rbp+.v_loc]
    call ce_var_p
    lea ecx, [r14+r15]
    movsxd rcx, ecx
    mov rdx, [r12+CExpr.args]
    mov [rdx+rcx*8], rax
.declared:
    mov rdi, [rbx+FnCtx.scope]
    add rdi, Scope.vars
    mov rsi, [rbp+.v_sh]
    call vec_push8
    inc r14d
    jmp .param
.measure:
    movzx eax, byte [rbx+FnCtx.in_contract]
    mov [rbp+.v_save_c], rax
    mov byte [rbx+FnCtx.in_contract], 1
    mov rax, [r13+Func.decl]
    mov rsi, [rax+FuncDecl.decreases]
    mov rdi, rbx
    mov rdx, [t_int]
    lea rcx, [str_what_dec]
    call check_expr_to
    mov [rbp+.v_m], rax
    mov rax, [rbp+.v_save_c]
    mov [rbx+FnCtx.in_contract], al
    mov rdi, [rbp+.v_m]
    lea rsi, [str_decreases]
    call note_contract_cond
    mov rdi, rbx
    call pop_scope
    ; cond = m < dec0 && dec0 >= 0
    CEVAR [rbx+FnCtx.dec0]
    mov rdx, rax
    mov edi, OP_LT
    mov rsi, [rbp+.v_m]
    lea rcx, [rbp+.v_loc]
    call ce_cmp_p
    mov r14, rax
    xor edi, edi
    mov rsi, [t_int]
    lea rdx, [rbp+.v_loc]
    call ce_int_p
    mov r15, rax
    CEVAR [rbx+FnCtx.dec0]
    mov rdx, r15
    mov edi, OP_GE
    mov rsi, rax
    lea rcx, [rbp+.v_loc]
    call ce_cmp_p
    mov rdi, r14
    mov rsi, rax
    call ce_and
    mov rdi, rax
    mov esi, STOP_DECREASES
    xor edx, edx
    lea rcx, [rbp+.v_loc]
    call cs_check_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbp+.v_save_out]
    mov [rbx+FnCtx.out], rax
    mov rdi, [rbp+.v_sv]                   ; the block: the tests first, the call as its value
    mov rsi, [rbp+.v_sv+8]
    mov rdx, r12
    mov rcx, [r12+CExpr.type]
    mov r8, [rbp+.v_loc]
    mov r9d, [rbp+.v_loc+8]
    call ce_block
    mov dword [rax+CExpr.index], DEC_WRAP
    LEAVE_RET

; ---------------------------------------------------------------------------
; `decreases e` on a loop: e is noted at the start of each pass and compared at its end.
; The state is a LoopDec { CVar *d0 (offset 0); Expr *measure (offset 8) } in the caller.
; ---------------------------------------------------------------------------

; static void loop_dec_begin(FnCtx *ctx = rdi, Stmt *s = rsi, LoopDec *ld = rdx)
;   rbx = ctx, r12 = s, r13 = ld
loop_dec_begin:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov qword [r13], 0
    mov rax, [r12+Stmt.decreases]
    mov [r13+8], rax
    test rax, rax
    je .out
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [r13], rax
    xor edi, edi
    mov rsi, [t_int]
    lea rdx, [r12+Stmt.loc]
    call ce_int_p
    mov rdi, [r13]
    mov rsi, rax
    lea rdx, [r12+Stmt.loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
.out:
    pop r13
    pop r12
    pop rbx
    ret

; static CExpr *loop_measure(FnCtx *ctx = rdi, LoopDec *ld = rsi)
;   The measure of the loop, checked as part of a contract.   rbx = ctx, r12 = the result
loop_measure:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    movzx r13d, byte [rbx+FnCtx.in_contract]
    mov byte [rbx+FnCtx.in_contract], 1
    mov rsi, [rsi+8]
    mov rdx, [t_int]
    lea rcx, [str_what_dec]
    call check_expr_to
    mov r12, rax
    mov [rbx+FnCtx.in_contract], r13b
    mov rdi, r12
    lea rsi, [str_decreases]
    call note_contract_cond
    mov rax, r12
    pop r13
    pop r12
    pop rbx
    ret

; static void loop_dec_body(FnCtx *ctx = rdi, LoopDec *ld = rsi, StmtVec *body = rdx)
;   The measure is worked out first thing in the body: a new body is made, starting with
;   `d0 = measure`, followed by the old one.    rbx = ctx, r12 = ld, r13 = body
loop_dec_body:
    LOCALS_BEGIN
    LOCAL .v_nb, 16
    LOCAL .v_save, 8
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp qword [r12], 0
    je .out
    ZEROVEC rbp+.v_nb
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save], rax
    lea rax, [rbp+.v_nb]
    mov [rbx+FnCtx.out], rax
    mov rax, [r12+8]
    lea r14, [rax+Expr.loc]           ; the measure's location
    mov rdi, [r12]
    mov rsi, r14
    call ce_var_p
    mov r15, rax
    mov rdi, rbx
    mov rsi, r12
    call loop_measure
    mov rdi, r15
    mov rsi, rax
    mov rdx, r14
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbp+.v_save]
    mov [rbx+FnCtx.out], rax
    xor r14d, r14d
.copy:
    cmp r14d, [r13+Vec.len]
    jge .copied
    mov rax, [r13+Vec.data]
    mov rsi, [rax+r14*8]
    inc r14d
    lea rdi, [rbp+.v_nb]
    call vec_push8
    jmp .copy
.copied:
    mov rax, [rbp+.v_nb]
    mov [r13], rax
    mov rax, [rbp+.v_nb+8]
    mov [r13+8], rax
.out:
    LEAVE_RET

; static void loop_dec_step(FnCtx *ctx = rdi, LoopDec *ld = rsi, StmtVec *step = rdx)
;   At the end of the pass: the measure is smaller than at the start, and that was not
;   negative. Goes last in what runs between passes.
;   rbx = ctx, r12 = ld, r13 = step, r14 = the measure's location, r15 = temporary
loop_dec_step:
    LOCALS_BEGIN
    LOCAL .v_save, 8
    LOCAL .v_t, 8
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp qword [r12], 0
    je .out
    mov rax, [r12+8]
    lea r14, [rax+Expr.loc]
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save], rax
    mov [rbx+FnCtx.out], r13
    mov rdi, rbx
    mov rsi, r12
    call loop_measure
    mov r15, rax
    mov rdi, [r12]                    ; measure < d0
    mov rsi, r14
    call ce_var_p
    mov rdx, rax
    mov edi, OP_LT
    mov rsi, r15
    mov rcx, r14
    call ce_cmp_p
    mov r15, rax
    mov rdi, [r12]                    ; d0 >= 0
    mov rsi, r14
    call ce_var_p
    mov [rbp+.v_t], rax
    xor edi, edi
    mov rsi, [t_int]
    mov rdx, r14
    call ce_int_p
    mov rdx, rax
    mov edi, OP_GE
    mov rsi, [rbp+.v_t]
    mov rcx, r14
    call ce_cmp_p
    mov rdi, r15
    mov rsi, rax
    call ce_and
    mov rdi, rax
    mov esi, STOP_DECREASES
    xor edx, edx
    mov rcx, r14
    call cs_check_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbp+.v_save]
    mov [rbx+FnCtx.out], rax
.out:
    LEAVE_RET

; ===========================================================================
; return
; ===========================================================================

; ---------------------------------------------------------------------------
; static void check_return(FnCtx *ctx = rdi, Stmt *s = rsi)
;   rbx = ctx, r12 = s, r13 = e (the returned value), r14 = f, r15 = f->decl
;   Locals: v_nens (ensures, then plus the class invariants), v_ninv.
; ---------------------------------------------------------------------------
check_return:
    LOCALS_BEGIN
    LOCAL .v_nens, 8
    LOCAL .v_ninv, 8
    LOCAL .v_r, 8                      ; the variable holding the result
    LOCAL .v_save, 8
    LOCAL .v_is_call, 8
    LOCAL .v_self, 8
    LOCAL .v_nerr, 8                   ; error_count before the value is converted
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov r14, [rbx+FnCtx.fn]
    cmp byte [rbx+FnCtx.in_global_init], 0
    je .not_global
    ERRAT r12+Stmt.loc, fmt_return_outside
    jmp .out
.not_global:
    cmp byte [rbx+FnCtx.is_task], 0
    je .not_task
    ERRAT r12+Stmt.loc, fmt_return_task
    cmp qword [r12+Stmt.expr], 0
    je .dead_out
    mov rdi, rbx
    mov rsi, [r12+Stmt.expr]
    xor edx, edx
    call check_expr
.dead_out:
    mov byte [rbx+FnCtx.flow+Flow.dead], 1
    jmp .out
.not_task:
    cmp byte [r14+Func.is_ctor], 0
    je .not_ctor
    cmp qword [r12+Stmt.expr], 0
    je .ctor_ret
    ERRAT r12+Stmt.loc, fmt_ctor_no_value
.ctor_ret:
    mov rdi, rbx
    call emit_class_invariants
    mov edi, CS_RETURN
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    jmp .dead_out
.not_ctor:
    mov r15, [r14+Func.decl]
    xor eax, eax                      ; nens = d ? d->nensures : 0
    test r15, r15
    je .nens_set
    mov eax, [r15+FuncDecl.nensures]
.nens_set:
    mov [rbp+.v_nens], rax
    mov eax, [rbx+FnCtx.nclass_inv]
    mov [rbp+.v_ninv], rax
    cmp byte [r14+Func.is_generator], 0
    je .not_gen
    cmp qword [r12+Stmt.expr], 0
    je .not_gen
    ERRAT r12+Stmt.loc, fmt_gen_return
    mov rdi, rbx
    mov rsi, [r12+Stmt.expr]
    xor edx, edx
    call check_expr
    jmp .dead_out
.not_gen:
    cmp qword [r12+Stmt.expr], 0
    jne .has_value

    ; ---- `return;` ------------------------------------------------------------------------
    cmp byte [rbx+FnCtx.ret_unknown], 0
    je .known_void
    mov rax, [t_void]
    mov [rbx+FnCtx.ret_type], rax
    mov byte [rbx+FnCtx.ret_unknown], 0
.known_void:
    mov rax, [rbx+FnCtx.ret_type]
    cmp rax, [t_void]
    je .void_ok
    cmp dword [rax+Type.kind], TY_ERROR
    je .void_ok
    mov rdi, rax
    call type_str
    mov rcx, rax
    ERRAT r12+Stmt.loc, fmt_return_needs
.void_ok:
    cmp qword [rbp+.v_nens], 0
    je .void_inv
    mov rdi, rbx
    mov rsi, [r15+FuncDecl.ensures]
    mov edx, [rbp+.v_nens]
    mov ecx, STOP_ENSURES
    call emit_contract_checks
.void_inv:
    mov rdi, rbx
    call emit_class_invariants
    mov edi, CS_RETURN
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    jmp .dead_out

    ; ---- `return e;` ----------------------------------------------------------------------
.has_value:
    cmp byte [rbx+FnCtx.ret_unknown], 0
    jne .check_value
    mov rax, [rbx+FnCtx.ret_type]
    cmp rax, [t_void]
    jne .check_value
    ERRAT r12+Stmt.loc, fmt_return_void
    mov rdi, rbx
    mov rsi, [r12+Stmt.expr]
    xor edx, edx
    call check_expr
    jmp .dead_out
.check_value:
    xor edx, edx                      ; the expected type, unless the lambda's is unknown
    cmp byte [rbx+FnCtx.ret_unknown], 0
    jne .expected
    mov rdx, [rbx+FnCtx.ret_type]
.expected:
    mov rdi, rbx
    mov rsi, [r12+Stmt.expr]
    call check_expr
    mov r13, rax
    cmp dword [r13+CExpr.kind], CE_BLOCK
    jne .no_wrap
    cmp dword [r13+CExpr.index], DEC_WRAP
    jne .no_wrap
    mov qword [rbp+.v_save], 0             ; the `decreases` test goes before the statement, so that
.wrap_loop:                           ; the call itself can still be a tail call
    mov rax, [rbp+.v_save]
    cmp eax, [r13+CExpr.nstmts]
    jge .wrap_done
    mov rcx, [r13+CExpr.stmts]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    call emit
    inc qword [rbp+.v_save]
    jmp .wrap_loop
.wrap_done:
    mov r13, [r13+CExpr.a]
.no_wrap:
    cmp byte [rbx+FnCtx.ret_unknown], 0
    je .ret_known
    mov rax, [r13+CExpr.type]
    mov eax, [rax+Type.kind]
    cmp eax, TY_NONE
    je .lambda_err
    cmp eax, TY_EMPTY_LIST
    je .lambda_err
    cmp eax, TY_EMPTY_BRACES
    jne .lambda_ok
.lambda_err:
    ERRAT r12+Stmt.loc, fmt_lambda_ret
.lambda_ok:
    mov rax, [r13+CExpr.type]
    mov [rbx+FnCtx.ret_type], rax
    mov byte [rbx+FnCtx.ret_unknown], 0
.ret_known:
    ; a call in tail position
    xor eax, eax
    mov ecx, [r13+CExpr.kind]
    cmp ecx, CE_CALL
    je .is_call
    cmp ecx, CE_CALL_VIRT
    je .is_call
    cmp ecx, CE_CALL_CLOSURE
    je .is_call
    cmp ecx, CE_CALL_IFACE
    jne .call_set
.is_call:
    mov eax, 1
.call_set:
    mov [rbp+.v_is_call], rax
    mov eax, [rbp+.v_ninv]
    add [rbp+.v_nens], rax                 ; either kind of test runs after the call comes back
    ; self = e is a call of f itself, with the same result type, nothing to test afterwards
    xor eax, eax
    cmp dword [r13+CExpr.kind], CE_CALL
    jne .self_set
    cmp [r13+CExpr.fn], r14
    jne .self_set
    cmp byte [r14+Func.is_lambda], 0
    jne .self_set
    mov rcx, [r13+CExpr.type]
    cmp rcx, [rbx+FnCtx.ret_type]
    jne .self_set
    cmp qword [rbp+.v_nens], 0
    jne .self_set
    mov eax, 1
.self_set:
    mov [rbp+.v_self], rax
    test eax, eax
    je .self_done
    cmp byte [r14+Func.is_method], 0
    je .self_args
    xor eax, eax                      ; a method: the object must be this one
    cmp dword [r13+CExpr.nargs], 0
    jle .self_set2
    mov rcx, [r13+CExpr.args]
    mov rcx, [rcx]
    cmp dword [rcx+CExpr.kind], CE_VAR
    jne .self_set2
    mov rdx, [rcx+CExpr.var]
    cmp rdx, [r14+Func.this_var]
    jne .self_set2
    mov eax, 1
.self_set2:
    mov [rbp+.v_self], rax
    test eax, eax
    je .self_done
.self_args:
    xor ecx, ecx                      ; a ref argument must pass the same ref parameter straight through
.self_loop:
    cmp ecx, [r13+CExpr.nargs]
    jge .self_done
    mov rdx, [r13+CExpr.refs]
    test rdx, rdx
    je .self_next
    cmp byte [rdx+rcx], 0
    je .self_next
    mov eax, ecx                      ; pi = f->is_method ? i - 1 : i
    cmp byte [r14+Func.is_method], 0
    je .have_pi
    dec eax
.have_pi:
    mov rsi, [r13+CExpr.args]
    mov rsi, [rsi+rcx*8]
    cmp dword [rsi+CExpr.kind], CE_VAR
    jne .self_fail
    test eax, eax
    js .self_fail
    cdqe
    mov rdi, [r14+Func.params]
    mov rdi, [rdi+rax*8]
    cmp rdi, [rsi+CExpr.var]
    jne .self_fail
.self_next:
    inc ecx
    jmp .self_loop
.self_fail:
    mov qword [rbp+.v_self], 0
.self_done:
    cmp qword [rbp+.v_self], 0
    je .not_self
    mov edi, CS_TAILCALL
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov [rax+CStmt.e], r13
    mov byte [r14+Func.has_self_tail], 1
    mov rdi, rbx
    mov rsi, rax
    call emit
    jmp .dead_out
.not_self:
    cmp byte [r12+Stmt.is_tail], 0
    je .coerce
    cmp qword [rbp+.v_is_call], 0
    jne .tail_call
    ERRAT r12+Stmt.loc, fmt_tail_call
    jmp .coerce
.tail_call:
    mov rax, [r13+CExpr.type]
    cmp rax, [rbx+FnCtx.ret_type]
    je .tail_nens
    mov rdi, rax
    call type_str
    mov r8, rax                       ; (held in r8 only until the next call: save it)
    mov [rbp+.v_save], rax
    mov rdi, [rbx+FnCtx.ret_type]
    call type_str
    mov r8, rax
    mov rcx, [rbp+.v_save]
    ERRAT r12+Stmt.loc, fmt_tail_conv
    jmp .coerce
.tail_nens:
    cmp qword [rbp+.v_nens], 0
    je .tail_same
    lea rcx, [str_is]
    cmp qword [rbp+.v_ninv], 0
    je .tail_ens_msg
    lea rcx, [str_inv_or]
.tail_ens_msg:
    ERRAT r12+Stmt.loc, fmt_tail_ens
    jmp .coerce
.tail_same:
    ; the call is to f, or to another function with the same parameter types
    mov r8, [r13+CExpr.fn]            ; callee
    xor eax, eax
    cmp dword [r13+CExpr.kind], CE_CALL
    jne .same_set
    cmp byte [r14+Func.is_lambda], 0
    jne .same_set
    cmp byte [r8+Func.is_lambda], 0
    jne .same_set
    mov ecx, [r8+Func.nparams]
    cmp ecx, [r14+Func.nparams]
    jne .same_set
    mov cl, [r8+Func.is_method]
    cmp cl, [r14+Func.is_method]
    jne .same_set
    cmp byte [r14+Func.is_method], 0
    je .same_params
    mov rsi, [r8+Func.owner]          ; (!f->is_method || e->fn->owner->kind == f->owner->kind)
    mov rdi, [r14+Func.owner]
    mov ecx, [rdi+Type.kind]
    cmp [rsi+Type.kind], ecx
    jne .same_set
.same_params:
    xor ecx, ecx
.same_loop:
    cmp ecx, [r14+Func.nparams]
    jge .same_owner
    mov rsi, [r8+Func.params]
    mov rsi, [rsi+rcx*8]
    mov rdi, [r14+Func.params]
    mov rdi, [rdi+rcx*8]
    mov rdx, [rsi+CVar.type]
    cmp rdx, [rdi+CVar.type]
    jne .same_set
    mov dl, [rsi+CVar.is_ref]
    cmp dl, [rdi+CVar.is_ref]
    jne .same_set
    inc ecx
    jmp .same_loop
.same_owner:
    mov eax, 1
    cmp byte [r14+Func.is_method], 0
    je .same_set
    mov rsi, [r8+Func.owner]
    mov rdi, [r14+Func.owner]
    cmp rsi, rdi
    je .same_set
    cmp dword [rdi+Type.kind], TY_STRUCT
    jne .same_set
    xor eax, eax
.same_set:
    test eax, eax
    jne .same_ok
    ERRAT r12+Stmt.loc, fmt_tail_same
    jmp .coerce
.same_ok:
    mov edi, CS_TAILCALL
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov [rax+CStmt.e], r13
    mov rdi, rbx
    mov rsi, rax
    call emit
    jmp .dead_out
.coerce:
    mov rax, [r12+Stmt.expr]          ; e = coerce(ctx, e, ret_type, s->expr->loc, "the returned value")
    mov rcx, [rax+Expr.loc]
    mov r8d, [rax+Expr.loc+8]
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [rbx+FnCtx.ret_type]
    lea r9, [str_what_ret]
    mov eax, [error_count]            ; nerr = error_count
    mov [rbp+.v_nerr], eax
    call coerce
    mov r13, rax
    mov eax, [error_count]            ; a mismatch was reported: show the declared return type
    cmp eax, [rbp+.v_nerr]
    je .ret_noted
    mov rax, [r14+Func.decl]
    test rax, rax
    je .ret_noted
    cmp qword [rax+FuncDecl.ret], 0
    je .ret_noted
    mov rdi, [rbx+FnCtx.ret_type]
    call type_str
    mov r8, rax
    mov rcx, [r14+Func.name]
    mov rax, [r14+Func.decl]
    mov rax, [rax+FuncDecl.ret]
    mov rdi, [rax+TypeExpr.loc]
    mov esi, [rax+TypeExpr.loc+8]
    lea rdx, [fmt_declared_ret]
    xor eax, eax
    call note_at
.ret_noted:
    cmp qword [rbp+.v_nens], 0
    je .plain_return
    mov rdi, rbx                      ; the value is kept in a variable while the tests run
    mov rsi, [rbx+FnCtx.ret_type]
    call new_tmp
    mov [rbp+.v_r], rax
    mov rdi, rax
    mov rsi, r13
    lea rdx, [r12+Stmt.loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbx+FnCtx.result_var]
    mov [rbp+.v_save], rax
    mov rax, [rbp+.v_r]
    mov [rbx+FnCtx.result_var], rax
    test r15, r15
    je .no_ens
    cmp dword [r15+FuncDecl.nensures], 0
    je .no_ens
    mov rdi, rbx
    mov rsi, [r15+FuncDecl.ensures]
    mov edx, [r15+FuncDecl.nensures]
    mov ecx, STOP_ENSURES
    call emit_contract_checks
.no_ens:
    mov rax, [rbp+.v_save]
    mov [rbx+FnCtx.result_var], rax
    mov rdi, rbx
    call emit_class_invariants
    mov rdi, [rbp+.v_r]
    lea rsi, [r12+Stmt.loc]
    call ce_var_p
    mov r13, rax
.plain_return:
    mov edi, CS_RETURN
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov [rax+CStmt.e], r13
    mov rdi, rbx
    mov rsi, rax
    call emit
    jmp .dead_out
.out:
    LEAVE_RET

; ===========================================================================
; Statements
; ===========================================================================

; static bool is_true_lit(Expr *e = rdi)    al = e && e->kind == E_BOOL && e->ival
is_true_lit:
    xor eax, eax
    test rdi, rdi
    je .no
    cmp dword [rdi+Expr.kind], E_BOOL
    jne .no
    cmp qword [rdi+Expr.ival], 0
    setne al
.no:
    ret

; static bool is_false_lit(Expr *e = rdi)   al = e && e->kind == E_BOOL && !e->ival
is_false_lit:
    xor eax, eax
    test rdi, rdi
    je .no
    cmp dword [rdi+Expr.kind], E_BOOL
    jne .no
    cmp qword [rdi+Expr.ival], 0
    sete al
.no:
    ret

; static void wrap_block(FnCtx *ctx = rdi, Stmt *s = rsi, StmtVec *v = rdx)
;   emit(ctx, a CS_BLOCK at s->loc whose statements are those of v)
wrap_block:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r13, rdx
    mov edi, CS_BLOCK
    add rsi, Stmt.loc
    call cs_new_p
    mov r12, rax
    STORE_VEC r12, CStmt.body, CStmt.nbody, r13
    mov rdi, rbx
    mov rsi, r12
    call emit
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; void check_stmt(FnCtx *ctx = rdi, Stmt *s = rsi)
;   One statement; what it builds is appended to *ctx->out.
;   rbx = ctx, r12 = s; r13, r14, r15 are temporaries of each case.
; ---------------------------------------------------------------------------
check_stmt:
    LOCALS_BEGIN
    LOCAL .v_f0, Flow_size
    LOCAL .v_f1, Flow_size
    LOCAL .v_f2, Flow_size
    LOCAL .v_tv, 16                    ; StmtVec
    LOCAL .v_ev, 16
    LOCAL .v_body, 16
    LOCAL .v_step, 16
    LOCAL .v_outer, 16
    LOCAL .v_ld, 16                    ; LoopDec { CVar *d0; Expr *measure; }
    LOCAL .v_save_out, 8
    LOCAL .v_save_break, 8
    LOCAL .v_mark, 8
    LOCAL .v_had_break, 8
    LOCAL .v_save_q, 8
    LOCAL .v_cond, 8
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov eax, [r12+Stmt.kind]
    cmp eax, S_VARDECL
    je .vardecl
    cmp eax, S_ASSIGN
    je .assign
    cmp eax, S_INCDEC
    je .assign
    cmp eax, S_IF
    je .if
    cmp eax, S_WHILE
    je .while
    cmp eax, S_FORC
    je .forc
    cmp eax, S_FORIN
    je .forin
    cmp eax, S_CASE
    je .case
    cmp eax, S_RETURN
    je .return
    cmp eax, S_BREAK
    je .break
    cmp eax, S_CONTINUE
    je .break
    cmp eax, S_ASSERT
    je .assert
    cmp eax, S_CHECK
    je .assert
    cmp eax, S_YIELD
    je .yield
    cmp eax, S_PARALLEL
    je .parallel
    cmp eax, S_LOCK
    je .lock
    cmp eax, S_BLOCK
    je .block
    cmp eax, S_EXPR
    je .expr
    jmp .out

    ; ---- var / fixed declarations ----------------------------------------------------------
.vardecl:
    cmp qword [r12+Stmt.pat], 0
    je .var_plain
    mov rdi, rbx                      ; a pattern: evaluate once, then take it apart
    mov rsi, [r12+Stmt.init]
    xor edx, edx
    call check_expr
    mov r13, rax
    mov rcx, [r13+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .out
    mov rdi, rbx
    mov rsi, rcx
    call new_tmp
    mov r14, rax
    mov rdi, r14
    mov rsi, r13
    lea rdx, [r12+Stmt.loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, r14
    lea rsi, [r12+Stmt.loc]
    call ce_var_p
    mov rdi, rbx
    mov rsi, [r12+Stmt.pat]
    mov rdx, rax
    movzx ecx, byte [r12+Stmt.is_fixed]
    call bind_pattern
    jmp .out
.var_plain:
    xor r13d, r13d                    ; t = the written type, or NULL
    mov rdx, [r12+Stmt.texpr]
    test rdx, rdx
    je .no_type
    mov rdi, [rbx+FnCtx.mod]
    mov rsi, [rbx+FnCtx.tbinds]
    call resolve_type
    mov r13, rax
    cmp r13, [t_void]
    jne .no_type
    mov r15, [r12+Stmt.texpr]
    ERRAT r15+TypeExpr.loc, fmt_var_void
    mov r13, [t_error]
.no_type:
    xor r14d, r14d                    ; init = the checked initial value, or NULL
    mov rax, [r12+Stmt.init]
    test rax, rax
    je .declare
    mov rdi, rbx
    mov rsi, rax
    mov rdx, r13
    call check_expr
    mov r14, rax
    test r13, r13
    je .infer
    lea rdi, [fmt_bq_name]            ; coerce(ctx, init, t, s->init->loc, "`name`")
    mov rsi, [r12+Stmt.name]
    xor eax, eax
    call xfmt
    mov r9, rax
    mov rax, [r12+Stmt.init]
    mov rcx, [rax+Expr.loc]
    mov r8d, [rax+Expr.loc+8]
    mov rdi, rbx
    mov rsi, r14
    mov rdx, r13
    call coerce
    mov r14, rax
    jmp .declare
.infer:                               ; the type comes from the value
    mov r13, [r14+CExpr.type]
    mov eax, [r13+Type.kind]
    cmp eax, TY_NONE
    je .unknown
    cmp eax, TY_EMPTY_LIST
    je .unknown
    cmp eax, TY_EMPTY_BRACES
    jne .maybe_void
.unknown:
    mov rcx, [r12+Stmt.name]
    lea r8, [str_var]
    cmp byte [r12+Stmt.is_fixed], 0
    je .unknown_msg
    lea r8, [str_fixed]
.unknown_msg:
    mov rax, [r12+Stmt.init]
    ERRAT rax+Expr.loc, fmt_var_type_unknown
    mov r13, [t_error]
    jmp .declare
.maybe_void:
    cmp r13, [t_void]
    jne .declare
    mov rcx, [r12+Stmt.name]
    mov rax, [r12+Stmt.init]
    ERRAT rax+Expr.loc, fmt_var_no_value
    mov r13, [t_error]
.declare:
    mov rdi, rbx
    mov rsi, [r12+Stmt.name]
    mov rdx, r13
    lea rcx, [r12+Stmt.loc]
    movzx r8d, byte [r12+Stmt.is_fixed]
    xor r9d, r9d
    cmp qword [r12+Stmt.init], 0
    setne r9b
    call declare_local_p
    mov rdi, rax
    mov rsi, r14
    lea rdx, [r12+Stmt.loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    jmp .out

.assign:
    mov rdi, rbx
    mov rsi, r12
    call check_assign
    jmp .out

    ; ---- if ----------------------------------------------------------------------------------
.if:
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    lea rdx, [str_cond_if]
    call check_cond
    mov r15, rax
    mov edi, CS_IF
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov r13, rax                      ; c
    mov [r13+CStmt.e], r15
    ZEROVEC rbp+.v_tv
    ZEROVEC rbp+.v_ev
    lea rdi, [rbp+.v_f0]
    lea rsi, [rbx+FnCtx.flow]
    COPYFLOW                          ; f0 = ctx->flow
    mov r14d, [rbx+FnCtx.narrows+Vec.len]     ; mark
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    mov edx, 1
    call narrow_from_cond
    mov rdi, rbx
    mov rsi, [r12+Stmt.then_s]
    lea rdx, [rbp+.v_tv]
    call check_body_stmts
    mov rdi, rbx
    mov esi, r14d
    call pop_narrows
    lea rdi, [rbp+.v_f1]
    lea rsi, [rbx+FnCtx.flow]
    COPYFLOW                          ; f1 = ctx->flow
    lea rdi, [rbx+FnCtx.flow]
    lea rsi, [rbp+.v_f0]
    COPYFLOW                          ; ctx->flow = f0
    cmp qword [r12+Stmt.else_s], 0
    je .if_after_else
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    xor edx, edx
    call narrow_from_cond
    mov rdi, rbx
    mov rsi, [r12+Stmt.else_s]
    lea rdx, [rbp+.v_ev]
    call check_body_stmts
    mov rdi, rbx
    mov esi, r14d
    call pop_narrows
.if_after_else:
    lea rdi, [rbp+.v_f2]
    lea rsi, [rbx+FnCtx.flow]
    COPYFLOW                          ; f2 = ctx->flow
    lea rdi, [rbx+FnCtx.flow]
    lea rsi, [rbp+.v_f1]
    lea rdx, [rbp+.v_f2]
    call flow_merge_into
    cmp byte [rbp+.v_f0+Flow.dead], 0
    je .if_emit
    mov byte [rbx+FnCtx.flow+Flow.dead], 1
.if_emit:
    STORE_VEC r13, CStmt.body, CStmt.nbody, rbp+.v_tv
    STORE_VEC r13, CStmt.els, CStmt.nels, rbp+.v_ev
    mov rdi, rbx
    mov rsi, r13
    call emit
    ; when one branch always leaves, the rest of the block knows the other was taken
    cmp byte [rbp+.v_f1+Flow.dead], 0
    je .if_f1_alive
    cmp byte [rbp+.v_f2+Flow.dead], 0
    jne .out
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    xor edx, edx
    call narrow_from_cond
    jmp .out
.if_f1_alive:
    cmp byte [rbp+.v_f2+Flow.dead], 0
    je .out
    cmp qword [r12+Stmt.else_s], 0
    je .out
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    mov edx, 1
    call narrow_from_cond
    jmp .out

    ; ---- while -------------------------------------------------------------------------------
.while:
    mov rdi, rbx
    mov rsi, [r12+Stmt.body]
    xor edx, edx
    call forget_narrowings_in
    mov rdi, rbx
    mov rsi, [r12+Stmt.invariants]
    mov edx, [r12+Stmt.ninvariants]
    mov ecx, STOP_INVARIANT
    call emit_contract_checks
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_ld]
    call loop_dec_begin
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    lea rdx, [str_cond_while]
    call check_cond
    mov [rbp+.v_cond], rax
    mov edi, CS_LOOP
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov r13, rax                      ; l
    mov rax, [rbp+.v_cond]
    mov [r13+CStmt.e], rax
    lea rdi, [rbp+.v_f0]
    lea rsi, [rbx+FnCtx.flow]
    COPYFLOW
    movzx eax, byte [rbx+FnCtx.break_seen]
    mov [rbp+.v_save_break], rax
    mov byte [rbx+FnCtx.break_seen], 0
    inc dword [rbx+FnCtx.loop_depth]
    ZEROVEC rbp+.v_body
    ZEROVEC rbp+.v_step
    mov r14d, [rbx+FnCtx.narrows+Vec.len]     ; mark
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    mov edx, 1
    call narrow_from_cond
    mov rdi, rbx
    mov rsi, [r12+Stmt.body]
    lea rdx, [rbp+.v_body]
    call check_body_stmts
    mov rdi, rbx
    lea rsi, [rbp+.v_ld]
    lea rdx, [rbp+.v_body]
    call loop_dec_body
    mov rdi, rbx
    mov esi, r14d
    call pop_narrows
    cmp dword [r12+Stmt.ninvariants], 0
    je .while_dec
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save_out], rax
    lea rax, [rbp+.v_step]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    mov rsi, [r12+Stmt.invariants]
    mov edx, [r12+Stmt.ninvariants]
    mov ecx, STOP_INVARIANT
    call emit_contract_checks
    mov rax, [rbp+.v_save_out]
    mov [rbx+FnCtx.out], rax
.while_dec:
    mov rdi, rbx
    lea rsi, [rbp+.v_ld]
    lea rdx, [rbp+.v_step]
    call loop_dec_step
    dec dword [rbx+FnCtx.loop_depth]
    mov rdi, rbx
    lea rsi, [rbp+.v_f0]
    call flow_join_loop
    ; dead = f0.dead || (the condition is `true` and nothing breaks out)
    movzx eax, byte [rbp+.v_f0+Flow.dead]
    test eax, eax
    jne .while_dead
    mov rdi, [r12+Stmt.cond]
    call is_true_lit
    test al, al
    je .while_dead_set
    cmp byte [rbx+FnCtx.break_seen], 0
    jne .while_dead_zero
    mov eax, 1
    jmp .while_dead
.while_dead_zero:
.while_dead_set:
    xor eax, eax
.while_dead:
    mov [rbx+FnCtx.flow+Flow.dead], al
    movzx eax, byte [rbx+FnCtx.break_seen]
    mov [rbp+.v_had_break], rax
    mov rax, [rbp+.v_save_break]
    mov [rbx+FnCtx.break_seen], al
    STORE_VEC r13, CStmt.body, CStmt.nbody, rbp+.v_body
    STORE_VEC r13, CStmt.step, CStmt.nstep, rbp+.v_step
    mov rdi, rbx
    mov rsi, r13
    call emit
    cmp qword [rbp+.v_had_break], 0
    jne .out
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    xor edx, edx
    call narrow_from_cond
    jmp .out

    ; ---- for (init; cond; step) ------------------------------------------------------------
.forc:
    mov rdi, rbx
    call push_scope
    ZEROVEC rbp+.v_outer
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save_out], rax
    lea rax, [rbp+.v_outer]
    mov [rbx+FnCtx.out], rax
    cmp qword [r12+Stmt.init_s], 0
    je .forc_a
    mov rdi, rbx
    mov rsi, [r12+Stmt.init_s]
    call check_stmt
.forc_a:
    mov rdi, rbx
    mov rsi, [r12+Stmt.body]
    mov rdx, [r12+Stmt.step_s]
    call forget_narrowings_in
    mov rdi, rbx
    mov rsi, [r12+Stmt.invariants]
    mov edx, [r12+Stmt.ninvariants]
    mov ecx, STOP_INVARIANT
    call emit_contract_checks
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_ld]
    call loop_dec_begin
    mov edi, CS_LOOP
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov r13, rax                      ; l
    xor eax, eax
    cmp qword [r12+Stmt.cond], 0
    je .forc_cond
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    lea rdx, [str_cond_for]
    call check_cond
.forc_cond:
    mov [r13+CStmt.e], rax
    lea rdi, [rbp+.v_f0]
    lea rsi, [rbx+FnCtx.flow]
    COPYFLOW
    movzx eax, byte [rbx+FnCtx.break_seen]
    mov [rbp+.v_save_break], rax
    mov byte [rbx+FnCtx.break_seen], 0
    inc dword [rbx+FnCtx.loop_depth]
    ZEROVEC rbp+.v_body
    ZEROVEC rbp+.v_step
    mov rdi, rbx
    mov rsi, [r12+Stmt.body]
    lea rdx, [rbp+.v_body]
    call check_body_stmts
    mov rdi, rbx
    lea rsi, [rbp+.v_ld]
    lea rdx, [rbp+.v_body]
    call loop_dec_body
    mov byte [rbx+FnCtx.flow+Flow.dead], 0
    lea rax, [rbp+.v_step]
    mov [rbx+FnCtx.out], rax
    cmp qword [r12+Stmt.step_s], 0
    je .forc_b
    mov rdi, rbx
    mov rsi, [r12+Stmt.step_s]
    call check_stmt
.forc_b:
    mov rdi, rbx
    mov rsi, [r12+Stmt.invariants]
    mov edx, [r12+Stmt.ninvariants]
    mov ecx, STOP_INVARIANT
    call emit_contract_checks
    mov rdi, rbx
    lea rsi, [rbp+.v_ld]
    lea rdx, [rbp+.v_step]
    call loop_dec_step
    lea rax, [rbp+.v_outer]
    mov [rbx+FnCtx.out], rax
    dec dword [rbx+FnCtx.loop_depth]
    mov rdi, rbx
    lea rsi, [rbp+.v_f0]
    call flow_join_loop
    ; dead = f0.dead || ((no condition || the condition is `true`) && nothing breaks out)
    cmp byte [rbp+.v_f0+Flow.dead], 0
    jne .forc_dead_one
    cmp byte [rbx+FnCtx.break_seen], 0
    jne .forc_dead_zero
    cmp qword [r12+Stmt.cond], 0
    je .forc_dead_one
    mov rdi, [r12+Stmt.cond]
    call is_true_lit
    test al, al
    jne .forc_dead_one
.forc_dead_zero:
    xor eax, eax
    jmp .forc_dead
.forc_dead_one:
    mov eax, 1
.forc_dead:
    mov [rbx+FnCtx.flow+Flow.dead], al
    mov rax, [rbp+.v_save_break]
    mov [rbx+FnCtx.break_seen], al
    STORE_VEC r13, CStmt.body, CStmt.nbody, rbp+.v_body
    STORE_VEC r13, CStmt.step, CStmt.nstep, rbp+.v_step
    mov rdi, rbx
    mov rsi, r13
    call emit
    mov rax, [rbp+.v_save_out]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call pop_scope
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_outer]
    call wrap_block
    jmp .out

    ; ---- for x in ... ----------------------------------------------------------------------
.forin:
    ZEROVEC rbp+.v_outer
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save_out], rax
    lea rax, [rbp+.v_outer]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    mov rsi, r12
    call check_forin
    mov rax, [rbp+.v_save_out]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_outer]
    call wrap_block
    jmp .out

    ; ---- case ------------------------------------------------------------------------------
.case:
    ZEROVEC rbp+.v_outer
    mov rax, [rbx+FnCtx.out]
    mov [rbp+.v_save_out], rax
    lea rax, [rbp+.v_outer]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    mov rdi, rbx
    mov rsi, [r12+Stmt.scrut]
    xor edx, edx
    call check_expr
    mov r13, rax                      ; v
    mov rcx, [r13+CExpr.type]
    mov eax, [rcx+Type.kind]
    cmp eax, TY_NONE
    je .case_unknown
    cmp eax, TY_EMPTY_LIST
    je .case_unknown
    cmp eax, TY_EMPTY_BRACES
    je .case_unknown
    cmp eax, TY_ERROR
    je .case_done
    mov r14, r13                      ; subj = v, unless it needs a variable of its own
    cmp dword [r13+CExpr.kind], CE_VAR
    jne .case_tmp
    mov rax, [r13+CExpr.var]
    cmp qword [rax+CVar.alias], 0
    je .case_arms
.case_tmp:
    mov rdi, rbx
    mov rsi, [r13+CExpr.type]
    call new_tmp
    mov r15, rax
    mov rdi, r15
    mov rsi, r13
    lea rdx, [r12+Stmt.loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, r15
    lea rsi, [r12+Stmt.loc]
    call ce_var_p
    mov r14, rax
.case_arms:
    sub rsp, 16                       ; `what` is the seventh argument
    lea rax, [str_this_case]
    mov [rsp], rax
    mov rdi, rbx
    mov rsi, r14
    mov rdx, [r12+Stmt.arms]
    mov ecx, [r12+Stmt.narms]
    mov r8, [r12+Stmt.loc]
    mov r9d, [r12+Stmt.loc+8]
    call check_arms
    add rsp, 16
    jmp .case_done
.case_unknown:
    mov rax, [r12+Stmt.scrut]
    xor ecx, ecx
    ERRAT rax+Expr.loc, fmt_scrut_type
.case_done:
    mov rdi, rbx
    call pop_scope
    mov rax, [rbp+.v_save_out]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_outer]
    call wrap_block
    jmp .out

.return:
    mov rdi, rbx
    mov rsi, r12
    call check_return
    jmp .out

    ; ---- break, continue -------------------------------------------------------------------
.break:
    cmp dword [rbx+FnCtx.loop_depth], 0
    jne .in_loop
    lea rcx, [str_continue]
    cmp dword [r12+Stmt.kind], S_BREAK
    jne .outside
    lea rcx, [str_break]
.outside:
    ERRAT r12+Stmt.loc, fmt_outside_loop
    jmp .out
.in_loop:
    cmp byte [rbx+FnCtx.is_task], 0
    je .brk_ok
    cmp dword [r12+Stmt.kind], S_BREAK
    jne .brk_ok
    mov eax, [rbx+FnCtx.loop_depth]
    cmp eax, [rbx+FnCtx.task_loop_depth]
    jne .brk_ok
    ERRAT r12+Stmt.loc, fmt_break_parallel
    jmp .out
.brk_ok:
    mov edi, CS_CONTINUE
    cmp dword [r12+Stmt.kind], S_BREAK
    jne .brk_new
    mov byte [rbx+FnCtx.break_seen], 1
    mov edi, CS_BREAK
.brk_new:
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov byte [rbx+FnCtx.flow+Flow.dead], 1
    jmp .out

    ; ---- assert, check -----------------------------------------------------------------------
.assert:
    movzx eax, byte [rbx+FnCtx.allow_quant]
    mov [rbp+.v_save_q], rax
    mov byte [rbx+FnCtx.allow_quant], 1
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    lea rdx, [str_cond_assert]
    cmp dword [r12+Stmt.kind], S_ASSERT
    je .assert_cond
    lea rdx, [str_cond_check]
.assert_cond:
    call check_cond
    mov r13, rax
    mov rax, [rbp+.v_save_q]
    mov [rbx+FnCtx.allow_quant], al
    cmp dword [r12+Stmt.kind], S_ASSERT
    jne .assert_msg
    mov rdi, r13
    lea rsi, [str_assert]
    call note_contract_cond
.assert_msg:
    xor r14d, r14d                    ; msg = the text after `else`, or NULL
    cmp qword [r12+Stmt.msg], 0
    je .assert_emit
    mov rdi, rbx
    mov rsi, [r12+Stmt.msg]
    mov rdx, [t_string]
    lea rcx, [str_what_msg]
    call check_expr_to
    mov r14, rax
.assert_emit:
    mov rdi, r13
    mov esi, STOP_CHECK
    cmp dword [r12+Stmt.kind], S_ASSERT
    jne .assert_stop
    mov esi, STOP_ASSERT
.assert_stop:
    mov rdx, r14
    lea rcx, [r12+Stmt.loc]
    call cs_check_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, rbx
    mov rsi, [r12+Stmt.cond]
    mov edx, 1
    call narrow_from_cond
    mov rdi, [r12+Stmt.cond]
    call is_false_lit
    test al, al
    je .out
    mov byte [rbx+FnCtx.flow+Flow.dead], 1
    jmp .out

    ; ---- yield -------------------------------------------------------------------------------
.yield:
    mov r13, [rbx+FnCtx.fn]
    cmp byte [rbx+FnCtx.in_global_init], 0
    jne .yield_bad
    test r13, r13
    je .yield_bad
    cmp byte [r13+Func.is_generator], 0
    jne .yield_ok
.yield_bad:
    ERRAT r12+Stmt.loc, fmt_yield_where
    jmp .out
.yield_ok:
    cmp dword [rbx+FnCtx.lock_depth], 0
    je .yield_emit
    ERRAT r12+Stmt.loc, fmt_yield_lock
    jmp .out
.yield_emit:
    mov edi, CS_YIELD
    lea rsi, [r12+Stmt.loc]
    call cs_new_p
    mov r14, rax
    mov rdi, rbx
    mov rsi, [r12+Stmt.expr]
    mov rdx, [r13+Func.yield_type]
    lea rcx, [str_what_yield]
    call check_expr_to
    mov [r14+CStmt.e], rax
    inc dword [r13+Func.nyields]
    mov rdi, rbx
    mov rsi, r14
    call emit
    jmp .out

.parallel:
    mov rdi, rbx
    mov rsi, r12
    call check_parallel_block
    jmp .out

.lock:
    mov rdi, rbx
    mov rsi, r12
    call check_lock
    jmp .out

.block:
    ZEROVEC rbp+.v_body
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_body]
    call check_body_stmts
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp+.v_body]
    call wrap_block
    jmp .out

    ; ---- an expression used as a statement -----------------------------------------------
.expr:
    mov rdi, rbx
    mov rsi, [r12+Stmt.expr]
    xor edx, edx
    call check_expr
    mov r13, rax
    mov rcx, [r13+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .out
    mov eax, [r13+CExpr.kind]
    cmp eax, CE_CALL
    je .expr_ok
    cmp eax, CE_CALL_VIRT
    je .expr_ok
    cmp eax, CE_CALL_IFACE
    je .expr_ok
    cmp eax, CE_CALL_CLOSURE
    je .expr_ok
    cmp eax, CE_INTR
    je .expr_ok
    cmp eax, CE_BLOCK
    je .expr_ok
    ERRAT r12+Stmt.loc, fmt_not_used
    jmp .out
.expr_ok:
    mov rdi, r13
    call cs_expr
    mov rdi, rbx
    mov rsi, rax
    call emit
.out:
    LEAVE_RET

; ===========================================================================
; Functions
; ===========================================================================

; static CExpr *this_field(FnCtx *ctx = rdi, int index = esi, Loc *loc = rdx)
;   `this.<field index>`.   rbx = ctx, r12d = index, r13 = loc
this_field:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov rdi, [rbx+FnCtx.this_type]
    call type_info                    ; rax = ti
    movsxd rcx, r12d
    lea rcx, [rcx+rcx*4]              ; index * 5 (* 8 below) = index * sizeof(Field)
    mov rax, [rax+TypeInfo.fields]
    mov r14, [rax+rcx*8+Field.type]
    mov rdi, [rbx+FnCtx.this_var]
    mov rsi, r13
    call ce_var_p
    mov rdi, rax
    mov esi, r12d
    mov rdx, r14
    mov rcx, [r13]
    mov r8d, [r13+8]
    call ce_field
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void ctor_prologue(FnCtx *ctx = rdi, Func *f = rsi)
;   Start of a constructor: one stand-in variable per field (so that definite assignment
;   can be followed), and what runs before the body: the parent's constructor and the
;   fields' default values.
;   rbx = ctx, r12 = f, r13 = d = f->decl, r14 = ti, r15 = ninherited (the parent's fields)
; ---------------------------------------------------------------------------
ctor_prologue:
    LOCALS_BEGIN
    LOCAL .v_parent, 8
    LOCAL .v_calls_super, 8
    LOCAL .v_i, 8
    LOCAL .v_t, 8
    LOCAL .v_u, 8
    LOCAL .v_save_mod, 8
    ENTER
    mov rbx, rdi
    mov r12, rsi
    mov r13, [r12+Func.decl]
    mov rdi, [r12+Func.owner]
    call type_info
    mov r14, rax
    mov rax, [r14+TypeInfo.parent]
    mov [rbp+.v_parent], rax
    mov eax, [r14+TypeInfo.nfields]
    mov [rbx+FnCtx.nfield_proxy], eax
    lea edi, [rax+1]
    movsxd rdi, edi
    shl rdi, 3
    call xalloc
    mov [rbx+FnCtx.field_proxy], rax
    mov qword [rbp+.v_i], 0
.proxies:
    mov rax, [rbp+.v_i]
    cmp eax, [r14+TypeInfo.nfields]
    jge .proxies_done
    mov edi, CVar_size
    call xalloc
    mov [rbp+.v_t], rax                    ; p
    mov rcx, [rbp+.v_i]
    lea rcx, [rcx+rcx*4]
    mov rdx, [r14+TypeInfo.fields]
    lea rdx, [rdx+rcx*8]              ; &ti->fields[i]
    mov rcx, [rdx+Field.name]
    mov [rax+CVar.name], rcx
    mov rcx, [rdx+Field.type]
    mov [rax+CVar.type], rcx
    mov [rax+CVar.fn], r12
    mov cl, [rdx+Field.is_fixed]
    mov [rax+CVar.is_fixed], cl
    mov byte [rax+CVar.is_field_proxy], 1
    mov ecx, -1                       ; p->da = ctx->nda < 256 ? ctx->nda++ : -1
    cmp dword [rbx+FnCtx.nda], 256
    jge .da_set
    mov ecx, [rbx+FnCtx.nda]
    inc dword [rbx+FnCtx.nda]
.da_set:
    mov [rax+CVar.da], ecx
    mov rcx, [rbx+FnCtx.field_proxy]
    mov rdx, [rbp+.v_i]
    mov [rcx+rdx*8], rax
    inc qword [rbp+.v_i]
    jmp .proxies
.proxies_done:
    xor r15d, r15d                    ; ninherited = parent ? type_info(parent)->nfields : 0
    mov rdi, [rbp+.v_parent]
    test rdi, rdi
    je .have_inherited
    call type_info
    mov r15d, [rax+TypeInfo.nfields]
.have_inherited:
    ; calls_super = the first statement is `super(...)`
    xor eax, eax
    mov rcx, [r13+FuncDecl.body]
    test rcx, rcx
    je .super_set
    cmp dword [rcx+Stmt.nstmts], 0
    jle .super_set
    mov rdx, [rcx+Stmt.stmts]
    mov rdx, [rdx]
    cmp dword [rdx+Stmt.kind], S_EXPR
    jne .super_set
    mov rdx, [rdx+Stmt.expr]
    cmp dword [rdx+Expr.kind], E_CALL
    jne .super_set
    mov rdx, [rdx+Expr.a]
    cmp dword [rdx+Expr.kind], E_SUPER
    jne .super_set
    mov eax, 1
.super_set:
    mov [rbp+.v_calls_super], rax
    cmp qword [rbp+.v_parent], 0
    je .no_parent_part
    test eax, eax
    jne .no_parent_part
    mov rdi, [rbp+.v_parent]
    call type_info
    mov [rbp+.v_u], rax                    ; pi
    cmp dword [rax+TypeInfo.nctors], 0
    jle .parent_defaults
    mov rax, [rax+TypeInfo.ctors]
    mov rax, [rax]                    ; pc = pi->ctors[0]
    mov [rbp+.v_t], rax
    cmp dword [rax+Func.nparams], 0
    jle .call_parent
    mov rdi, [rbp+.v_parent]
    call type_str
    mov rcx, rax
    ERRAT r13+FuncDecl.loc, fmt_super_args
    jmp .inherited_flow
.call_parent:                         ; call the parent's constructor with `this` as the parent
    mov edi, CE_CALL
    mov rsi, [t_void]
    lea rdx, [r13+FuncDecl.loc]
    call ce_new_p
    mov [rbp+.v_u], rax                    ; call
    mov rcx, [rbp+.v_t]
    mov [rax+CExpr.fn], rcx
    mov dword [rax+CExpr.nargs], 1
    mov edi, 8
    call xalloc
    mov rcx, [rbp+.v_u]
    mov [rcx+CExpr.args], rax
    mov edi, CE_UPCAST
    mov rsi, [rbp+.v_parent]
    lea rdx, [r13+FuncDecl.loc]
    call ce_new_p
    mov [rbp+.v_t], rax                    ; up
    mov rdi, [rbx+FnCtx.this_var]
    lea rsi, [r13+FuncDecl.loc]
    call ce_var_p
    mov rcx, [rbp+.v_t]
    mov [rcx+CExpr.a], rax
    mov rdx, [rbp+.v_u]
    mov rdx, [rdx+CExpr.args]
    mov [rdx], rcx
    mov rdi, [rbp+.v_u]
    call cs_expr
    mov rdi, rbx
    mov rsi, rax
    call emit
.inherited_flow:
    mov qword [rbp+.v_i], 0
.inh_loop:
    mov rax, [rbp+.v_i]
    cmp eax, r15d
    jge .no_parent_part
    mov rcx, [rbx+FnCtx.field_proxy]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    mov rdx, [r13+FuncDecl.loc]
    mov ecx, [r13+FuncDecl.loc+8]
    call da_assign
    inc qword [rbp+.v_i]
    jmp .inh_loop
.parent_defaults:                     ; the parent has no constructor: its fields' defaults are filled in here
    mov qword [rbp+.v_i], 0
.def_loop:
    mov rax, [rbp+.v_i]
    cmp eax, r15d
    jge .no_parent_part
    lea rcx, [rax+rax*4]
    mov rdx, [r14+TypeInfo.fields]
    lea r8, [rdx+rcx*8]              ; fl = &ti->fields[i]
    mov rdx, [r8+Field.decl]
    mov rdx, [rdx+FieldDecl.def]
    test rdx, rdx
    je .def_next
    mov rax, [rbx+FnCtx.mod]
    mov [rbp+.v_save_mod], rax
    mov rax, [r8+Field.owner]
    mov rax, [rax+Type.decl]
    mov rax, [rax+TypeDecl.module]
    mov [rbx+FnCtx.mod], rax
    mov [rbp+.v_u], r8
    mov rdi, rbx
    mov rsi, rdx
    mov rdx, [r8+Field.type]
    lea rcx, [str_what_field_def]
    call check_expr_to
    mov [rbp+.v_t], rax
    mov rax, [rbp+.v_save_mod]
    mov [rbx+FnCtx.mod], rax
    mov rdi, rbx
    mov esi, [rbp+.v_i]
    lea rdx, [r13+FuncDecl.loc]
    call this_field
    mov rdi, rax
    mov rsi, [rbp+.v_t]
    lea rdx, [r13+FuncDecl.loc]
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbp+.v_i]
    mov rcx, [rbx+FnCtx.field_proxy]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    mov rdx, [r13+FuncDecl.loc]
    mov ecx, [r13+FuncDecl.loc+8]
    call da_assign
.def_next:
    inc qword [rbp+.v_i]
    jmp .def_loop
.no_parent_part:
    cmp qword [rbp+.v_calls_super], 0
    je .own_fields
    cmp qword [rbp+.v_parent], 0
    jne .own_fields
    mov rax, [r13+FuncDecl.body]
    mov rax, [rax+Stmt.stmts]
    mov rax, [rax]
    ERRAT rax+Stmt.loc, fmt_super_noparent
.own_fields:
    cmp qword [rbp+.v_calls_super], 0
    jne .out
    movsxd rax, r15d
    mov [rbp+.v_i], rax
.own_loop:
    mov rax, [rbp+.v_i]
    cmp eax, [r14+TypeInfo.nfields]
    jge .out
    lea rcx, [rax+rax*4]
    mov rdx, [r14+TypeInfo.fields]
    lea r8, [rdx+rcx*8]
    mov rdx, [r8+Field.decl]
    mov rdx, [rdx+FieldDecl.def]
    test rdx, rdx
    je .own_next
    mov rdi, rbx
    mov rsi, rdx
    mov rdx, [r8+Field.type]
    lea rcx, [str_what_field_def]
    call check_expr_to
    mov [rbp+.v_t], rax
    mov rdi, rbx
    mov esi, [rbp+.v_i]
    lea rdx, [r13+FuncDecl.loc]
    call this_field
    mov rdi, rax
    mov rsi, [rbp+.v_t]
    lea rdx, [r13+FuncDecl.loc]
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbp+.v_i]
    mov rcx, [rbx+FnCtx.field_proxy]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    mov rdx, [r13+FuncDecl.loc]
    mov ecx, [r13+FuncDecl.loc+8]
    call da_assign
.own_next:
    inc qword [rbp+.v_i]
    jmp .own_loop
.out:
    LEAVE_RET

; ---------------------------------------------------------------------------
; void ctor_after_super(FnCtx *ctx = rdi, Loc loc = rsi:edx)
;   Called right after `super(...)` has been checked as the first statement of a
;   constructor: the inherited fields have their values, the own ones get their defaults.
;   rbx = ctx, r12 = ti, r13d = ninherited
; ---------------------------------------------------------------------------
ctor_after_super:
    LOCALS_BEGIN
    LOCAL .v_loc, 16
    LOCAL .v_i, 8
    LOCAL .v_t, 8
    ENTER
    mov rbx, rdi
    mov [rbp+.v_loc], rsi
    mov [rbp+.v_loc+8], edx
    mov rax, [rbx+FnCtx.fn]
    mov rdi, [rax+Func.owner]
    call type_info
    mov r12, rax
    xor r13d, r13d
    mov rdi, [r12+TypeInfo.parent]
    test rdi, rdi
    je .have_inherited
    call type_info
    mov r13d, [rax+TypeInfo.nfields]
.have_inherited:
    mov qword [rbp+.v_i], 0
.inherited:
    mov rax, [rbp+.v_i]
    cmp eax, r13d
    jge .own
    mov rcx, [rbx+FnCtx.field_proxy]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    mov rdx, [rbp+.v_loc]
    mov ecx, [rbp+.v_loc+8]
    call da_assign
    inc qword [rbp+.v_i]
    jmp .inherited
.own:
    movsxd rax, r13d
    mov [rbp+.v_i], rax
.own_loop:
    mov rax, [rbp+.v_i]
    cmp eax, [r12+TypeInfo.nfields]
    jge .out
    lea rcx, [rax+rax*4]
    mov rdx, [r12+TypeInfo.fields]
    lea r8, [rdx+rcx*8]
    mov rdx, [r8+Field.decl]
    mov rdx, [rdx+FieldDecl.def]
    test rdx, rdx
    je .own_next
    mov rdi, rbx
    mov rsi, rdx
    mov rdx, [r8+Field.type]
    lea rcx, [str_what_field_def]
    call check_expr_to
    mov [rbp+.v_t], rax
    mov rdi, rbx
    mov esi, [rbp+.v_i]
    lea rdx, [rbp+.v_loc]
    call this_field
    mov rdi, rax
    mov rsi, [rbp+.v_t]
    lea rdx, [rbp+.v_loc]
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbp+.v_i]
    mov rcx, [rbx+FnCtx.field_proxy]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    mov rdx, [rbp+.v_loc]
    mov ecx, [rbp+.v_loc+8]
    call da_assign
.own_next:
    inc qword [rbp+.v_i]
    jmp .own_loop
.out:
    LEAVE_RET

; ---------------------------------------------------------------------------
; static void collect_old(Expr *e = rdi, ExprVec *out = rsi)
;   The `old(e)` calls inside a condition, in order; their insides are not searched.
;   rbx = e, r12 = out, r13d = index
; ---------------------------------------------------------------------------
collect_old:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    test rbx, rbx
    je .out
    cmp dword [rbx+Expr.kind], E_CALL
    jne .walk
    mov rax, [rbx+Expr.a]
    test rax, rax
    je .walk
    cmp dword [rax+Expr.kind], E_IDENT
    jne .walk
    mov rdi, [rax+Expr.name]
    lea rsi, [str_old]
    ccall strcmp
    test eax, eax
    jne .walk
    mov rdi, r12
    mov rsi, rbx
    call vec_push8
    jmp .out
.walk:
    mov rdi, [rbx+Expr.a]
    mov rsi, r12
    call collect_old
    mov rdi, [rbx+Expr.b]
    mov rsi, r12
    call collect_old
    mov rdi, [rbx+Expr.c]
    mov rsi, r12
    call collect_old
    xor r13d, r13d
.items:
    cmp r13d, [rbx+Expr.nitems]
    jge .parts_start
    cmp qword [rbx+Expr.items], 0
    je .vals
    mov rax, [rbx+Expr.items]
    mov rdi, [rax+r13*8]
    mov rsi, r12
    call collect_old
.vals:
    cmp qword [rbx+Expr.vals], 0
    je .items_next
    mov rax, [rbx+Expr.vals]
    mov rdi, [rax+r13*8]
    mov rsi, r12
    call collect_old
.items_next:
    inc r13d
    jmp .items
.parts_start:
    xor r13d, r13d
.parts:
    cmp r13d, [rbx+Expr.nparts]
    jge .out
    imul rax, r13, StrPart_size
    add rax, [rbx+Expr.parts]
    inc r13d
    cmp byte [rax+StrPart.is_expr], 0
    je .parts
    mov rdi, [rax+StrPart.e]
    mov rsi, r12
    call collect_old
    jmp .parts
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void trust_ensures(CStmt **ss = rdi, int n = esi)
;   What a foreign function promises about its result cannot be tested from here: it is
;   taken on trust.     rbx = ss, r12d = n, r13d = index, r14 = the statement
; ---------------------------------------------------------------------------
trust_ensures:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.next:
    cmp r13d, r12d
    jge .out
    mov r14, [rbx+r13*8]
    inc r13d
    cmp dword [r14+CStmt.kind], CS_CHECK
    jne .recurse
    cmp dword [r14+CStmt.stop], STOP_ENSURES
    jne .recurse
    mov byte [r14+CStmt.proved], 1
.recurse:
    mov rdi, [r14+CStmt.body]
    mov esi, [r14+CStmt.nbody]
    call trust_ensures
    mov rdi, [r14+CStmt.els]
    mov esi, [r14+CStmt.nels]
    call trust_ensures
    jmp .next
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; void check_func(Func *f)
;   Checks the body of a function (once): builds f->body, notes the contracts.
;   rbx = &ctx (the FnCtx kept in the frame), r12 = f, r13 = d = f->decl, r14d = index
; ---------------------------------------------------------------------------
check_func:
    LOCALS_BEGIN
    LOCAL .v_ctx, FnCtx_size
    LOCAL .v_body, 16                  ; StmtVec
    LOCAL .v_inv, 16                   ; VEC(Expr *) of the class invariants
    LOCAL .v_olds, 16                  ; VEC(Expr *) of the old(...) calls
    LOCAL .v_parts, 64*8               ; Type *parts[64]
    LOCAL .v_t, 8
    LOCAL .v_u, 8
    ENTER
    mov r12, rdi
    cmp dword [r12+Func.state], 0
    jne .out
    mov dword [r12+Func.state], 1
    mov r13, [r12+Func.decl]
    lea rbx, [rbp+.v_ctx]
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+FuncDecl.module]
    xor ecx, ecx
    call ctx_init
    mov rax, [t_void]                 ; ctx.ret_type = f->is_ctor ? t_void : f->ret
    cmp byte [r12+Func.is_ctor], 0
    jne .ret_set
    mov rax, [r12+Func.ret]
.ret_set:
    mov [rbx+FnCtx.ret_type], rax
    cmp byte [r12+Func.is_ctor], 0
    jne .generator_done
    mov rax, [r12+Func.ret]
    cmp dword [rax+Type.kind], TY_STREAM
    jne .generator_done
    mov byte [r12+Func.is_generator], 1
    mov rax, [rax+Type.elem]
    mov [r12+Func.yield_type], rax
    mov rax, [t_void]
    mov [rbx+FnCtx.ret_type], rax
    cmp dword [r13+FuncDecl.nensures], 0
    je .gen_params
    mov rax, [r13+FuncDecl.ensures]
    mov rax, [rax]
    xor ecx, ecx
    ERRAT rax+Expr.loc, fmt_gen_ensures
.gen_params:
    xor r14d, r14d
.gen_loop:
    cmp r14d, [r12+Func.nparams]
    jge .generator_done
    mov rax, [r12+Func.params]
    mov rax, [rax+r14*8]
    inc r14d
    cmp byte [rax+CVar.is_ref], 0
    je .gen_loop
    xor ecx, ecx
    ERRAT rax+CVar.loc, fmt_gen_ref
    jmp .gen_loop
.generator_done:
    mov al, [r13+FuncDecl.is_strict]
    mov [r12+Func.is_strict], al
    cmp byte [r12+Func.is_method], 0
    je .not_method
    mov rax, [r12+Func.owner]
    mov [rbx+FnCtx.this_type], rax
    mov rax, [r12+Func.this_var]
    mov [rbx+FnCtx.this_var], rax
.not_method:
    mov al, [r12+Func.is_ctor]
    mov [rbx+FnCtx.in_ctor], al
    ZEROVEC rbp+.v_body
    lea rax, [rbp+.v_body]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    xor r14d, r14d
.params:
    cmp r14d, [r12+Func.nparams]
    jge .params_done
    mov rax, [r12+Func.params]
    mov rax, [rax+r14*8]
    inc r14d
    mov [rbp+.v_t], rax
    mov rdi, rbx
    mov rsi, [rax+CVar.name]
    mov rdx, [rax+CVar.loc]
    mov ecx, [rax+CVar.loc+8]
    call check_name_free
    mov rdi, [rbx+FnCtx.scope]
    add rdi, Scope.vars
    mov rsi, [rbp+.v_t]
    call vec_push8
    jmp .params
.params_done:
    cmp dword [r13+FuncDecl.foreign], 0
    je .no_foreign
    mov rdi, r12
    call check_foreign_signature
.no_foreign:
    cmp byte [r12+Func.is_method], 0
    je .no_class
    mov rax, [r12+Func.owner]
    cmp dword [rax+Type.kind], TY_CLASS
    jne .no_class
    ZEROVEC rbp+.v_inv                     ; the invariants of the class and of every class it extends
    mov [rbp+.v_t], rax
.class_loop:
    mov rax, [rbp+.v_t]
    test rax, rax
    je .class_done
    xor r14d, r14d
.inv_loop:
    mov rax, [rbp+.v_t]
    mov rcx, [rax+Type.decl]
    cmp r14d, [rcx+TypeDecl.ninvariants]
    jge .inv_done
    mov rdx, [rcx+TypeDecl.invariants]
    mov rsi, [rdx+r14*8]
    inc r14d
    lea rdi, [rbp+.v_inv]
    call vec_push8
    jmp .inv_loop
.inv_done:
    mov rdi, [rbp+.v_t]
    call type_info
    mov rax, [rax+TypeInfo.parent]
    mov [rbp+.v_t], rax
    jmp .class_loop
.class_done:
    mov rax, [rbp+.v_inv]
    mov [rbx+FnCtx.class_inv], rax
    mov eax, [rbp+.v_inv+Vec.len]
    mov [rbx+FnCtx.nclass_inv], eax
.no_class:
    cmp byte [r12+Func.is_ctor], 0
    jne .requires
    mov rdi, rbx
    call emit_class_invariants
.requires:
    mov rdi, rbx
    mov rsi, [r13+FuncDecl.requires]
    mov edx, [r13+FuncDecl.nrequires]
    mov ecx, STOP_REQUIRES
    call emit_contract_checks
    cmp qword [r13+FuncDecl.decreases], 0
    je .no_decreases
    cmp byte [r12+Func.is_ctor], 0
    jne .no_decreases
    cmp byte [r12+Func.is_generator], 0
    jne .no_decreases
    mov byte [rbx+FnCtx.in_contract], 1
    mov rdi, rbx
    mov rsi, [r13+FuncDecl.decreases]
    mov rdx, [t_int]
    lea rcx, [str_what_dec]
    call check_expr_to
    mov [rbp+.v_t], rax
    mov byte [rbx+FnCtx.in_contract], 0
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rbp+.v_u], rax
    mov rcx, [r13+FuncDecl.decreases]
    mov rdi, rax
    mov rsi, [rbp+.v_t]
    mov rdx, [rcx+Expr.loc]
    mov ecx, [rcx+Expr.loc+8]
    call cs_let
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rax, [rbp+.v_u]
    mov [rbx+FnCtx.dec0], rax
.no_decreases:
    cmp dword [r13+FuncDecl.nensures], 0
    je .no_ensures
    ; every old(e) in the `ensures` is worked out now, while e still has its value from the start
    ZEROVEC rbp+.v_olds
    xor r14d, r14d
.collect:
    cmp r14d, [r13+FuncDecl.nensures]
    jge .collected
    mov rax, [r13+FuncDecl.ensures]
    mov rdi, [rax+r14*8]
    inc r14d
    lea rsi, [rbp+.v_olds]
    call collect_old
    jmp .collect
.collected:
    mov rax, [rbp+.v_olds]
    mov [rbx+FnCtx.old_exprs], rax
    mov eax, [rbp+.v_olds+Vec.len]
    mov [rbx+FnCtx.nold], eax
    lea edi, [rax+1]
    movsxd rdi, edi
    shl rdi, 3
    call xalloc
    mov [rbx+FnCtx.old_vars], rax
    mov byte [rbx+FnCtx.in_contract], 1
    xor r14d, r14d
.old_loop:
    cmp r14d, [rbp+.v_olds+Vec.len]
    jge .old_done
    mov rax, [rbp+.v_olds]
    mov r15, [rax+r14*8]              ; call
    xor eax, eax                      ; v = call->nitems == 1 ? check_expr(call->items[0]) : NULL
    cmp dword [r15+Expr.nitems], 1
    jne .old_v
    mov rax, [r15+Expr.items]
    mov rsi, [rax]
    mov rdi, rbx
    xor edx, edx
    call check_expr
.old_v:
    mov [rbp+.v_t], rax
    test rax, rax
    jne .old_have
    xor ecx, ecx
    ERRAT r15+Expr.loc, fmt_old_one
    jmp .old_zero
.old_have:
    mov rcx, [rax+CExpr.type]
    cmp rcx, [t_void]
    je .old_bad
    mov eax, [rcx+Type.kind]
    cmp eax, TY_NONE
    je .old_bad
    cmp eax, TY_EMPTY_LIST
    je .old_bad
    cmp eax, TY_EMPTY_BRACES
    jne .old_emit
.old_bad:
    ERRAT r15+Expr.loc, fmt_old_known
.old_zero:
    xor edi, edi
    mov rsi, [t_int]
    lea rdx, [r15+Expr.loc]
    call ce_int_p
    mov [rbp+.v_t], rax
.old_emit:
    mov rax, [rbp+.v_t]
    mov rdi, rbx
    mov rsi, [rax+CExpr.type]
    call new_tmp
    mov rcx, [rbx+FnCtx.old_vars]
    mov [rcx+r14*8], rax
    mov rdi, rax
    mov rsi, [rbp+.v_t]
    lea rdx, [r15+Expr.loc]
    call cs_let_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    inc r14d
    jmp .old_loop
.old_done:
    mov byte [rbx+FnCtx.in_contract], 0
.no_ensures:
    cmp byte [r12+Func.is_ctor], 0
    je .body
    mov rdi, rbx
    mov rsi, r12
    call ctor_prologue
.body:
    cmp qword [r13+FuncDecl.arms], 0
    je .stmts
    cmp dword [r12+Func.nparams], 0
    jne .cases
    mov rcx, [r12+Func.name]
    ERRAT r13+FuncDecl.loc, fmt_no_param
    jmp .after_body
.cases:
    mov rdi, rbx
    call push_scope
    cmp dword [r12+Func.nparams], 1
    jne .tuple
    mov rax, [r12+Func.params]        ; subj = the one parameter
    mov rsi, [rax]
    mov rdi, rbx
    mov rdx, rbx
    mov rcx, [r13+FuncDecl.loc]
    mov r8d, [r13+FuncDecl.loc+8]
    call read_var
    mov r15, rax
    jmp .arms_check
.tuple:                               ; subj = (p1, p2, ...)
    mov edi, CE_TUPLE
    xor esi, esi
    lea rdx, [r13+FuncDecl.loc]
    call ce_new_p
    mov r15, rax
    mov eax, [r12+Func.nparams]
    mov [r15+CExpr.nargs], eax
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov [r15+CExpr.args], rax
    xor r14d, r14d
.tuple_loop:
    cmp r14d, [r12+Func.nparams]
    jge .tuple_type
    cmp r14d, 64
    jge .tuple_type
    mov rax, [r12+Func.params]
    mov rsi, [rax+r14*8]
    mov rdi, rbx
    mov rdx, rbx
    mov rcx, [r13+FuncDecl.loc]
    mov r8d, [r13+FuncDecl.loc+8]
    call read_var
    mov rcx, [r15+CExpr.args]
    mov [rcx+r14*8], rax
    mov rax, [rax+CExpr.type]
    mov [rbp+.v_parts+r14*8], rax
    inc r14d
    jmp .tuple_loop
.tuple_type:
    lea rdi, [rbp+.v_parts]
    mov esi, [r12+Func.nparams]
    call type_tuple
    mov [r15+CExpr.type], rax
.arms_check:
    lea rdi, [fmt_cases_of]
    mov rsi, [r12+Func.name]
    xor eax, eax
    call xfmt
    sub rsp, 16
    mov [rsp], rax                    ; what: the seventh argument
    mov rdi, rbx
    mov rsi, r15
    mov rdx, [r13+FuncDecl.arms]
    mov ecx, [r13+FuncDecl.narms]
    mov r8, [r13+FuncDecl.loc]
    mov r9d, [r13+FuncDecl.loc+8]
    call check_arms
    add rsp, 16
    mov rdi, rbx
    call pop_scope
    jmp .after_body
.stmts:
    cmp qword [r13+FuncDecl.body], 0
    je .after_body
    xor r14d, r14d
.stmt_loop:
    mov rax, [r13+FuncDecl.body]
    cmp r14d, [rax+Stmt.nstmts]
    jge .after_body
    mov rcx, [rax+Stmt.stmts]
    mov rsi, [rcx+r14*8]
    inc r14d
    mov rdi, rbx
    call check_stmt
    jmp .stmt_loop

.after_body:
    cmp byte [r12+Func.is_ctor], 0
    je .not_ctor
    mov rdi, [r12+Func.owner]
    call type_info
    mov r15, rax                      ; ti
    xor r14d, r14d
.ctor_fields:
    cmp r14d, [r15+TypeInfo.nfields]
    jge .ctor_fields_done
    mov rax, [rbx+FnCtx.field_proxy]
    mov rax, [rax+r14*8]              ; p
    inc r14d
    mov ecx, [rax+CVar.da]
    test ecx, ecx
    js .ctor_fields
    mov [rbp+.v_t], rax
    mov edx, ecx
    shr edx, 6
    and ecx, 63
    mov rsi, [rbx+rdx*8+FnCtx.flow+Flow.assigned]
    bt rsi, rcx
    jc .ctor_fields
    cmp byte [rbx+FnCtx.flow+Flow.dead], 0
    jne .ctor_fields
    mov rdi, [r12+Func.owner]
    call type_str
    mov rcx, rax
    mov rax, [rbp+.v_t]
    mov r8, [rax+CVar.name]
    ERRAT r13+FuncDecl.end_loc, fmt_ctor_field
    jmp .ctor_fields
.ctor_fields_done:
    cmp byte [rbx+FnCtx.flow+Flow.dead], 0
    jne .finish
    mov rdi, rbx
    call emit_class_invariants
    jmp .finish
.not_ctor:
    cmp byte [r12+Func.is_generator], 0
    je .not_gen
    cmp byte [r12+Func.mutates_this], 0
    je .finish
    ERRAT r13+FuncDecl.loc, fmt_gen_mutates
    jmp .finish
.not_gen:
    mov rax, [r12+Func.ret]
    cmp rax, [t_void]
    je .void_ret
    cmp dword [rax+Type.kind], TY_ERROR
    je .finish
    cmp byte [rbx+FnCtx.flow+Flow.dead], 0
    jne .finish
    mov rdi, rax
    call type_str
    mov r8, rax
    mov rcx, [r12+Func.name]
    ERRAT r13+FuncDecl.end_loc, fmt_no_return
    jmp .finish
.void_ret:
    cmp byte [rbx+FnCtx.flow+Flow.dead], 0
    jne .finish
    cmp dword [r13+FuncDecl.nensures], 0
    je .void_inv
    mov rdi, rbx
    mov rsi, [r13+FuncDecl.ensures]
    mov edx, [r13+FuncDecl.nensures]
    mov ecx, STOP_ENSURES
    call emit_contract_checks
.void_inv:
    mov rdi, rbx
    call emit_class_invariants
.finish:
    mov rdi, rbx
    call pop_scope
    mov rax, [rbp+.v_body]
    mov [r12+Func.body], rax
    mov eax, [rbp+.v_body+Vec.len]
    mov [r12+Func.nbody], eax
    mov dword [r12+Func.state], 2
    cmp dword [r13+FuncDecl.foreign], 0
    je .out
    mov rdi, [r12+Func.body]
    mov esi, [r12+Func.nbody]
    call trust_ensures
.out:
    LEAVE_RET

; ---------------------------------------------------------------------------
; void check_global_inits(Func *init, void *order)
;   rdi = init (the function that holds the initialisations), rsi = order, a
;   VEC(Module *) in the order the modules are initialised.
;   rbx = &ctx, r12 = init, r13 = order, r14d = module index, r15d = global index
; ---------------------------------------------------------------------------
check_global_inits:
    LOCALS_BEGIN
    LOCAL .v_ctx, FnCtx_size
    LOCAL .v_body, 16
    LOCAL .v_m, 8                      ; the module
    LOCAL .v_g, 8                      ; the global's declaration
    LOCAL .v_v, 8                      ; its variable
    LOCAL .v_e, 8                      ; its checked initial value
    ENTER
    mov r12, rdi
    mov r13, rsi
    lea rbx, [rbp+.v_ctx]
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r12+Func.module]
    xor ecx, ecx
    call ctx_init
    mov rax, [t_void]
    mov [rbx+FnCtx.ret_type], rax
    mov byte [rbx+FnCtx.in_global_init], 1
    ZEROVEC rbp+.v_body
    lea rax, [rbp+.v_body]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    xor r14d, r14d
.modules:
    cmp r14d, [r13+Vec.len]
    jge .done
    mov rax, [r13+Vec.data]
    mov rax, [rax+r14*8]
    inc r14d
    mov [rbp+.v_m], rax
    mov [rbx+FnCtx.mod], rax
    xor r15d, r15d
.globals:
    mov rax, [rbp+.v_m]
    cmp r15d, [rax+Module.nglobals]
    jge .modules
    mov rcx, [rax+Module.globals]
    mov rcx, [rcx+r15*8]
    inc r15d
    mov [rbp+.v_g], rcx
    mov rdx, [rcx+GlobalDecl.var]
    mov [rbp+.v_v], rdx
    lea rdi, [fmt_global]
    mov rsi, [rcx+GlobalDecl.name]
    xor eax, eax
    call xfmt
    mov rcx, rax                      ; what
    mov rax, [rbp+.v_g]
    mov rsi, [rax+GlobalDecl.init]
    mov rax, [rbp+.v_v]
    mov rdx, [rax+CVar.type]
    mov rdi, rbx
    call check_expr_to
    mov [rbp+.v_e], rax
    mov rcx, [rbp+.v_v]
    mov [rcx+CVar.ginit], rax
    mov rax, [rbp+.v_g]
    lea rsi, [rax+GlobalDecl.loc]
    mov rdi, [rbp+.v_v]
    call ce_var_p
    mov rdi, rax
    mov rsi, [rbp+.v_e]
    mov rax, [rbp+.v_g]
    lea rdx, [rax+GlobalDecl.loc]
    call cs_assign_p
    mov rdi, rbx
    mov rsi, rax
    call emit
    lea rdi, [all_globals]
    mov rsi, [rbp+.v_v]
    call vec_push8
    jmp .globals
.done:
    mov rdi, rbx
    call pop_scope
    mov rax, [rbp+.v_body]
    mov [r12+Func.body], rax
    mov eax, [rbp+.v_body+Vec.len]
    mov [r12+Func.nbody], eax
    LEAVE_RET

section .note.GNU-stack noexec
