; check_par.asm: parallel code and what it may touch (replaces src/check_par.c; the
; declarations are in src/check.h).
;
; The body of a `parallel for`, a `parallel { }` block or a `parallel [ ... ]`
; comprehension becomes a *task*: a function that the run-time library calls from several
; threads. What has to be decided while compiling is that no two tasks can touch the same
; place while one of them changes it. That is done in two parts once the whole program has
; been checked:
;
;   1. what each function may change outside its own variables (globals, fields of class
;      instances), followed through every call, so a task cannot reach shared state by
;      calling something (compute_effects);
;   2. how each task uses each outer variable (analyze_region): a pass of a loop may
;      change only the element at its own position, and the statements of a `parallel`
;      block must use different variables.
;
; The file also holds `lock`, the test that contract conditions change nothing, and the
; lowering of `Py.attempt`.

%include "layouts.inc"
%include "macros.inc"
%include "check_par_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xfmt, intern, error_at
extern memcpy, strcmp
extern next_id, ce_new, ce_var, ce_int, ce_bool, ce_intr, ce_bin, ce_cmp, ce_and, ce_index
extern ce_block, ce_copy, check_expr, coerce, read_var, require_writable
extern cs_new, cs_let, cs_expr, cs_assign, emit, new_tmp, push_scope, pop_scope
extern note_at, near_start, near_help, near_locals
extern declare_local, lookup_local, check_stmt, ctx_init, da_assign, bind_pattern
extern new_lambda_func, mod_lookup_own, capture_by_ref, comp_body
extern type_list, type_opt, type_func, type_nominal, type_info, type_str
extern type_is_number, type_is_float, type_is_signed, type_bits
extern all_funcs, init_func, error_count, prelude, program_uses_python
extern t_error, t_void, t_bool, t_int, t_string

global program_uses_threads, effects_known
global check_parallel_for, check_parallel_block, check_parallel_comp, check_lock
global py_attempt, note_contract_cond, check_parallel_regions
global expr_effects, note_ctor_this_use

section .bss
align 8
regions:        resq 2              ; VEC(Region): the parallel regions found so far
edges:          resq 2              ; VEC(Edge): calls that pass effects on
accs:           resq 2              ; VEC(Access): the uses found in the region being analysed
conds:          resq 2              ; VEC(Cond): the contract conditions noted
cond_locals:    resq 2              ; VarVec: variables a condition makes for itself
this_uses:      resq 2              ; VEC(ThisUse): uses of `this` in constructors, settled at the end
fx_memo:        resq 128            ; the 64 slots { CExpr *e; int bits } of expr_effects
cond_kind:      resq 1              ; const char *: "requires", "assert", ...
cur:            resq 1              ; Func *: the function whose effects are being collected
reg:            resq 1              ; Region *: the region being analysed
cur_task:       resd 1              ; int: the task of it being looked at
fx_bits:        resd 1              ; int: what expr_effects has found so far
cond_bad:       resb 1              ; bool: this condition has been reported already
program_uses_threads: resb 1        ; bool: has parallel code, a Mutex or an Atomic
effects_known:  resb 1              ; bool: every function's `effects` has been worked out

section .text

; ---------------------------------------------------------------------------
; Vectors. A VEC(T) is { T *data; int len; int cap; }; growing follows util.h's vec_push
; (capacity 8, then doubling, grown with xgrow).
; ---------------------------------------------------------------------------

; void *vec_slot(Vec *v, size_t esize)
;   Makes room for one more element and returns its address.
;   rbx = v, r12 = element size, r13d = new capacity
FUNC vec_slot
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx + VEC_len]
    cmp eax, [rbx + VEC_cap]
    jne .room
    mov r13d, [rbx + VEC_cap]
    add r13d, r13d                  ; ncap = cap ? cap * 2 : 8
    jnz .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx + VEC_data]
    movsxd rsi, dword [rbx + VEC_cap]
    imul rsi, r12
    movsxd rdx, r13d
    imul rdx, r12
    call xgrow
    mov [rbx + VEC_data], rax
    mov [rbx + VEC_cap], r13d
.room:
    movsxd rax, dword [rbx + VEC_len]
    inc dword [rbx + VEC_len]
    imul rax, r12
    add rax, [rbx + VEC_data]
    pop r13
    pop r12
    pop rbx
    ret

; void vec_push8(Vec *v, void *x)       push a pointer.   rdi = v, rsi = x
FUNC vec_push8
    push rbx
    mov rbx, rsi
    mov esi, 8
    call vec_slot
    mov [rax], rbx
    pop rbx
    ret

; void vec_push_n(Vec *v, const void *elem, size_t size)    push a copy of a structure
;   rdi = v, rsi = elem, rdx = size
FUNC vec_push_n
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rsi
    mov r12, rdx
    mov rsi, rdx
    call vec_slot
    mov rdi, rax
    mov rsi, rbx
    mov rdx, r12
    ccall memcpy
    add rsp, 8
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Building a task
;
; A task is a function (a lambda, flagged is_task) with three int parameters, lo, hi and
; chunk: it goes through the passes lo .. hi-1 of a loop, or for a `parallel` block it
; ignores them. It is checked with a FnCtx of its own whose outer context is the one
; that starts it; the variables it uses from outside are captured by reference (see
; capture_by_ref).
; ---------------------------------------------------------------------------

; static CExpr *ce_error(Loc loc)          rdi:rsi = loc
;   An expression of the error type, to return after a message has been given.
FUNC ce_error
    mov rdx, rdi
    mov ecx, esi
    mov edi, CE_INT
    mov rsi, [t_error]
    jmp ce_new

; static void emit_let(FnCtx *ctx, CVar *v, CExpr *e, Loc loc)
;   rdi = ctx, rsi = v, rdx = e, rcx:r8 = loc.   emit(ctx, cs_let(v, e, loc))
FUNC emit_let
    push rbx
    mov rbx, rdi
    mov rdi, rsi
    mov rsi, rdx
    mov rdx, rcx
    mov ecx, r8d
    call cs_let
    mov rdi, rbx
    mov rsi, rax
    call emit
    pop rbx
    ret

; static void emit_assign(FnCtx *ctx, CExpr *target, CExpr *e, Loc loc)
;   rdi = ctx, rsi = target, rdx = e, rcx:r8 = loc.   emit(ctx, cs_assign(target, e, loc))
FUNC emit_assign
    push rbx
    mov rbx, rdi
    mov rdi, rsi
    mov rsi, rdx
    mov rdx, rcx
    mov ecx, r8d
    call cs_assign
    mov rdi, rbx
    mov rsi, rax
    call emit
    pop rbx
    ret

; static void emit_expr(FnCtx *ctx, CExpr *e)        rdi = ctx, rsi = e.   emit(ctx, cs_expr(e))
FUNC emit_expr
    push rbx
    mov rbx, rdi
    mov rdi, rsi
    call cs_expr
    mov rdi, rbx
    mov rsi, rax
    call emit
    pop rbx
    ret

; static CVar *declare_fixed(FnCtx *ctx, const char *name, Type *type, Loc *loc)
;   rdi = ctx, rsi = name, rdx = type, rcx = loc
;   declare_local(ctx, name, type, *loc, true, true): a fixed variable that has a value
FUNC declare_fixed
    mov r8d, [rcx + 8]
    mov rcx, [rcx]
    mov r9d, 1
    sub rsp, 24                     ; the last argument goes on the stack (16 bytes kept aligned)
    mov qword [rsp], 1
    call declare_local
    add rsp, 24
    ret

; static CVar *task_param(Func *f, const char *what)       rdi = f, rsi = what
;   One of the task's three int parameters, named "<what>_<id>" in the C text.
;   rbx = f, r12 = what, r13 = the variable
FUNC task_param
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov edi, CVar_size
    call xalloc
    mov r13, rax
    STR rcx, ""
    mov [r13 + CVar.name], rcx
    mov rax, [t_int]
    mov [r13 + CVar.type], rax
    call next_id
    mov [r13 + CVar.id], eax
    mov [r13 + CVar.fn], rbx
    mov byte [r13 + CVar.is_param], 1
    mov byte [r13 + CVar.is_fixed], 1
    mov byte [r13 + CVar.has_init], 1
    mov byte [r13 + CVar.used], 1
    mov byte [r13 + CVar.is_tmp], 1
    mov dword [r13 + CVar.da], -1
    STR rdi, "%s_%d"
    mov rsi, r12
    mov edx, [r13 + CVar.id]
    xor eax, eax
    call xfmt
    mov [r13 + CVar.cname], rax
    mov rax, r13
    FLEAVE

; static void task_begin(FnCtx *ctx, TaskB *t)          rdi = ctx, rsi = t
;   Starts a task: its function, its context with an open scope, its output list and its
;   parameters lo, hi and chunk.
;   rbx = ctx, r12 = t, r13 = the function
FUNC task_begin
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    xor esi, esi
    call new_lambda_func
    mov r13, rax
    STR rcx, "parallel task"
    mov [r13 + Func.name], rcx
    mov byte [r13 + Func.is_task], 1
    mov [r12 + TaskB.f], r13
    lea rdi, [r12 + TaskB.tc]
    mov rsi, r13
    mov rdx, [rbx + FnCtx.mod]
    mov rcx, rbx
    call ctx_init
    mov byte [r12 + TaskB.tc + FnCtx.is_task], 1
    mov rax, [t_void]
    mov [r12 + TaskB.tc + FnCtx.ret_type], rax
    mov dword [r12 + TaskB.tc + FnCtx.task_loop_depth], -1
    mov qword [r12 + TaskB.body], 0
    mov qword [r12 + TaskB.body + 8], 0
    lea rax, [r12 + TaskB.body]
    mov [r12 + TaskB.tc + FnCtx.out], rax
    lea rdi, [r12 + TaskB.tc]
    call push_scope
    mov rdi, r13
    STR rsi, "lo"
    call task_param
    mov [r12 + TaskB.lo], rax
    mov rdi, r13
    STR rsi, "hi"
    call task_param
    mov [r12 + TaskB.hi], rax
    mov rdi, r13
    STR rsi, "chunk"
    call task_param
    mov [r12 + TaskB.chunk], rax
    mov dword [r13 + Func.nparams], 3
    mov edi, 24
    call xalloc
    mov [r13 + Func.params], rax
    mov rcx, [r12 + TaskB.lo]
    mov [rax], rcx
    mov rcx, [r12 + TaskB.hi]
    mov [rax + 8], rcx
    mov rcx, [r12 + TaskB.chunk]
    mov [rax + 16], rcx
    FLEAVE

; static CExpr *task_end(FnCtx *ctx, TaskB *t, Loc loc)      rdi = ctx, rsi = t, rdx:rcx = loc
;   Finishes the task: its function gets the body and the captures and joins all_funcs;
;   the result is the closure that creates it, whose arguments are the outer variables.
;   What a task changes through a reference is changed out here too.
;   rbx = ctx, r12 = t, r13 = the closure, r14d = i, r15 = the function
;   [rsp] = the three parameter types
FUNC task_end
    FENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    lea rdi, [r12 + TaskB.tc]
    call pop_scope
    mov r15, [r12 + TaskB.f]
    mov rax, [t_int]
    mov [rsp], rax
    mov [rsp + 8], rax
    mov [rsp + 16], rax
    mov rax, [t_void]
    mov [r15 + Func.ret], rax
    mov rdi, rsp
    mov esi, 3
    mov rdx, rax
    call type_func
    mov [r15 + Func.ftype], rax
    mov rax, [r12 + TaskB.body + VEC_data]
    mov [r15 + Func.body], rax
    mov eax, [r12 + TaskB.body + VEC_len]
    mov [r15 + Func.nbody], eax
    mov rax, [r12 + TaskB.tc + FnCtx.cap_inner + VEC_data]
    mov [r15 + Func.captures], rax
    mov eax, [r12 + TaskB.tc + FnCtx.cap_inner + VEC_len]
    mov [r15 + Func.ncaptures], eax
    lea rdi, [all_funcs]
    mov rsi, r15
    call vec_push8
    mov edi, CE_CLOSURE
    mov rsi, [r15 + Func.ftype]
    mov rdx, r13
    mov ecx, r14d
    call ce_new
    mov r13, rax
    mov [r13 + CExpr.fn], r15
    mov eax, [r12 + TaskB.tc + FnCtx.cap_init + VEC_len]
    mov [r13 + CExpr.nargs], eax
    mov rax, [r12 + TaskB.tc + FnCtx.cap_init + VEC_data]
    mov [r13 + CExpr.args], rax
    movsxd rdi, dword [r13 + CExpr.nargs]
    inc rdi
    call xalloc
    mov [r13 + CExpr.refs], rax
    xor r14d, r14d
.loop:
    cmp r14d, [r13 + CExpr.nargs]
    jge .done
    mov rax, [r15 + Func.captures]
    mov rax, [rax + r14*8]          ; inner
    movzx ecx, byte [rax + CVar.is_ref]
    mov rdx, [r13 + CExpr.refs]
    mov [rdx + r14], cl
    test cl, cl
    jz .next
    cmp byte [rax + CVar.mutated], 0
    je .next
    mov rdx, [r13 + CExpr.args]
    mov rdx, [rdx + r14*8]
    cmp dword [rdx + CExpr.kind], CE_VAR
    jne .next
    mov rdx, [rdx + CExpr.var]      ; what a task changes is changed out here too
    mov byte [rdx + CVar.mutated], 1
    cmp byte [rdx + CVar.is_this], 0
    je .next
    mov rax, [rbx + FnCtx.fn]
    mov byte [rax + Func.mutates_this], 1
.next:
    inc r14d
    jmp .loop
.done:
    mov rax, r13
    FLEAVE

; static bool par_allowed(FnCtx *ctx, Loc loc)           rdi = ctx, rsi:rdx = loc
;   Parallel code cannot be used in the starting value of a global, nor in a constructor.
;   rbx = ctx, r12:r13d = loc
FUNC par_allowed
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    cmp byte [rbx + FnCtx.in_global_init], 0
    je .ctors
    mov rdi, r12
    mov esi, r13d
    STR rdx, "parallel code cannot be used in the starting value of a global"
    xor eax, eax
    call error_at
    jmp .no
.ctors:
    mov rax, rbx
.loop:
    test rax, rax
    jz .yes
    cmp byte [rax + FnCtx.in_ctor], 0
    jne .in_ctor
    mov rax, [rax + FnCtx.outer]
    jmp .loop
.in_ctor:
    mov rdi, r12
    mov esi, r13d
    STR rdx, "parallel code cannot be used in a constructor: the object is not complete yet"
    xor eax, eax
    call error_at
.no:
    xor eax, eax
    jmp .out
.yes:
    mov eax, 1
.out:
    FLEAVE

; ---------------------------------------------------------------------------
; reduce
; ---------------------------------------------------------------------------

; static CExpr *ce_float(double bits, Type *t, Loc loc)
;   rdi = the bit pattern of the number, rsi = t, rdx:rcx = loc
FUNC ce_float
    push rbx
    mov rbx, rdi
    mov edi, CE_FLOAT
    call ce_new
    mov [rax + CExpr.fval], rbx
    pop rbx
    ret

; static const char *rd_name(int op)          edi = op
;   How the combining operator is written: + * && || min max.
FUNC rd_name
    STR rax, "+"
    cmp edi, T_PLUS
    je .ret
    STR rax, "*"
    cmp edi, T_STAR
    je .ret
    STR rax, "&&"
    cmp edi, T_ANDAND
    je .ret
    STR rax, "||"
    cmp edi, T_OROR
    je .ret
    STR rax, "min"
    cmp edi, RD_MIN
    je .ret
    STR rax, "max"
.ret:
    ret

; static bool rd_type_ok(int op, Type *t)        edi = op, rsi = t
;   && and || combine bools, + numbers and lists, the others numbers.
FUNC rd_type_ok
    cmp edi, T_ANDAND
    je .bool
    cmp edi, T_OROR
    je .bool
    cmp edi, T_PLUS
    jne .number
    cmp dword [rsi + Type.kind], TY_LIST
    je .yes
.number:
    mov rdi, rsi
    jmp type_is_number
.bool:
    cmp rsi, [t_bool]
    sete al
    movzx eax, al
    ret
.yes:
    mov eax, 1
    ret

; static CExpr *rd_neutral(int op, Type *t, Loc loc)      edi = op, rsi = t, rdx:rcx = loc
;   The value that leaves the other operand unchanged: true for &&, false for ||, an
;   empty list for +, 0 / 1 / infinity / -infinity or the largest / smallest whole number
;   that fits the type.
;   r12d = op, rbx = t, r13:r14d = loc, r15d = number of bits
FUNC rd_neutral
    FENTER 0
    mov r12d, edi
    mov rbx, rsi
    mov r13, rdx
    mov r14d, ecx
    cmp rbx, [t_bool]
    jne .not_bool
    xor edi, edi
    cmp r12d, T_ANDAND
    sete dil
    mov rsi, r13
    mov edx, r14d
    call ce_bool
    jmp .out
.not_bool:
    cmp dword [rbx + Type.kind], TY_LIST
    jne .not_list
    mov edi, CE_LIST
    mov rsi, rbx
    mov rdx, r13
    mov ecx, r14d
    call ce_new
    jmp .out
.not_list:
    mov rdi, rbx
    call type_is_float
    test al, al
    jz .whole
    xor edi, edi                    ; 0.0 for +
    cmp r12d, T_PLUS
    je .float
    mov rdi, 0x3FF0000000000000     ; 1.0 for *
    cmp r12d, T_STAR
    je .float
    mov rdi, 0x7FF0000000000000     ; +infinity for min
    cmp r12d, RD_MIN
    je .float
    mov rdi, 0xFFF0000000000000     ; -infinity for max
.float:
    mov rsi, rbx
    mov rdx, r13
    mov ecx, r14d
    call ce_float
    jmp .out
.whole:
    xor edi, edi
    cmp r12d, T_PLUS
    je .make
    mov edi, 1
    cmp r12d, T_STAR
    je .make
    mov rdi, rbx
    call type_bits
    mov r15d, eax
    mov rdi, rbx
    call type_is_signed
    test al, al
    jz .unsigned
    cmp r15d, 64
    je .signed64
    lea ecx, [r15 - 1]
    mov eax, 1
    shl rax, cl                     ; 1 << (bits - 1)
    mov rdx, rax
    neg rdx                         ; the smallest
    dec rax                         ; the largest
    jmp .pick
.signed64:
    mov rax, 0x7FFFFFFFFFFFFFFF
    mov rdx, 0x8000000000000000
    jmp .pick
.unsigned:
    xor edx, edx                    ; the smallest
    mov rax, -1
    cmp r15d, 64
    je .pick
    mov ecx, r15d
    mov eax, 1
    shl rax, cl
    dec rax                         ; (1 << bits) - 1
.pick:
    cmp r12d, RD_MIN                ; min starts at the largest, max at the smallest
    cmovne rax, rdx
    mov rdi, rax
.make:
    mov rsi, rbx
    mov rdx, r13
    mov ecx, r14d
    call ce_int
.out:
    FLEAVE

; static CExpr *rd_apply(int op, CExpr *a, CExpr *b, Type *t, Loc loc)
;   edi = op, rsi = a, rdx = b, rcx = t, r8:r9 = loc
;   a combined with b by the operator: a sum, a product, `&&`, `||`, or for min and max
;   `b < a ? b : a` (`b > a ? b : a`).
;   r12d = op, r13 = a, r14 = b, r15 = t, [rsp] = loc, rbx = the new expression,
;   [rsp+16] = a copy of b
FUNC rd_apply
    FENTER 32
    mov r12d, edi
    mov r13, rsi
    mov r14, rdx
    mov r15, rcx
    mov [rsp], r8
    mov [rsp + 8], r9d
    cmp r12d, T_PLUS
    je .plus
    cmp r12d, T_STAR
    je .star
    cmp r12d, T_ANDAND
    je .and
    cmp r12d, T_OROR
    je .or
    mov edi, CE_COND
    mov rsi, r15
    LOCLD rdx, ecx, rsp
    call ce_new
    mov rbx, rax
    mov rdi, r14
    call ce_copy
    mov [rsp + 16], rax
    mov rdi, r13
    call ce_copy
    mov rdx, rax
    mov rsi, [rsp + 16]
    mov edi, OP_GT
    cmp r12d, RD_MIN
    jne .cmp
    mov edi, OP_LT
.cmp:
    LOCLD rcx, r8d, rsp
    call ce_cmp
    mov [rbx + CExpr.a], rax
    mov [rbx + CExpr.b], r14
    mov [rbx + CExpr.c], r13
    mov rax, rbx
    jmp .out
.plus:
    mov edi, OP_ADD
    jmp .bin
.star:
    mov edi, OP_MUL
.bin:
    mov rsi, r13
    mov rdx, r14
    mov rcx, r15
    LOCLD r8, r9d, rsp
    call ce_bin
    jmp .out
.and:
    mov rdi, r13
    mov rsi, r14
    call ce_and
    jmp .out
.or:
    mov edi, CE_OR
    mov rsi, [t_bool]
    LOCLD rdx, ecx, rsp
    call ce_new
    mov [rax + CExpr.a], r13
    mov [rax + CExpr.b], r14
.out:
    FLEAVE

; static CExpr *add1(CVar *v, Loc loc)       rdi = v, rsi:rdx = loc
;   v + 1, as an unchecked sum.
;   rbx = the variable, [rsp] = loc, r12 = the variable's expression
FUNC add1
    FENTER 16
    mov rbx, rdi
    mov [rsp], rsi
    mov [rsp + 8], edx
    LOCLD rsi, edx, rsp
    call ce_var
    mov r12, rax
    mov edi, 1
    mov rsi, [t_int]
    LOCLD rdx, ecx, rsp
    call ce_int
    mov rdx, rax
    mov edi, OP_ADD
    mov rsi, r12
    mov rcx, [t_int]
    LOCLD r8, r9d, rsp
    call ce_bin
    mov byte [rax + CExpr.checked], 0
    FLEAVE

; static void emit_chunk_loop(FnCtx *ctx, CVar *nch, CStmt *(*body)(CVar *c, void *arg),
;                             void *arg, Loc loc)
;   rdi = ctx, rsi = nch, rdx = body, rcx = arg, r8:r9 = loc
;   Emits `let c = 0; while c < nch { body(c, arg); c = c + 1 }` (a CS_LOOP with a step).
;   rbx = ctx, r12 = nch, r13 = body, r14 = arg, r15 = c; [rsp] = loc, [rsp+16] = the loop
FUNC emit_chunk_loop
    FENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov [rsp], r8
    mov [rsp + 8], r9d
    mov rsi, [t_int]
    call new_tmp
    mov r15, rax
    xor edi, edi
    mov rsi, [t_int]
    LOCLD rdx, ecx, rsp
    call ce_int
    mov rdx, rax
    mov rdi, rbx
    mov rsi, r15
    LOCLD rcx, r8d, rsp
    call emit_let
    mov edi, CS_LOOP
    LOCLD rsi, edx, rsp
    call cs_new
    mov [rsp + 16], rax
    mov rdi, r15                    ; loop->e = c < nch
    LOCLD rsi, edx, rsp
    call ce_var
    mov [rsp + 24], rax
    mov rdi, r12
    LOCLD rsi, edx, rsp
    call ce_var
    mov rdx, rax
    mov edi, OP_LT
    mov rsi, [rsp + 24]
    LOCLD rcx, r8d, rsp
    call ce_cmp
    mov rcx, [rsp + 16]
    mov [rcx + CStmt.e], rax
    mov edi, 8                      ; loop->body = { body(c, arg) }
    call xalloc
    mov rcx, [rsp + 16]
    mov [rcx + CStmt.body], rax
    mov rdi, r15
    mov rsi, r14
    call r13
    mov rcx, [rsp + 16]
    mov rdx, [rcx + CStmt.body]
    mov [rdx], rax
    mov dword [rcx + CStmt.nbody], 1
    mov edi, 8                      ; loop->step = { c = c + 1 }
    call xalloc
    mov rcx, [rsp + 16]
    mov [rcx + CStmt.step], rax
    mov rdi, r15
    LOCLD rsi, edx, rsp
    call ce_var
    mov [rsp + 24], rax
    mov rdi, r15
    LOCLD rsi, edx, rsp
    call add1
    mov rsi, rax
    mov rdi, [rsp + 24]
    LOCLD rdx, ecx, rsp
    call cs_assign
    mov rcx, [rsp + 16]
    mov rdx, [rcx + CStmt.step]
    mov [rdx], rax
    mov dword [rcx + CStmt.nstep], 1
    mov rdi, rbx
    mov rsi, rcx
    call emit
    FLEAVE

; static CStmt *combine_stmt(CVar *c, void *arg)       rdi = c, rsi = arg (a Red)
;   The statement that folds chunk c's partial result into the variable: for a list
;   `place.extend(accs[c])`, otherwise `place = place op accs[c]`.
;   rbx = part (accs[c]), r12 = the Red, r13 = c, r14 = a copy of the place
FUNC combine_stmt
    FENTER 16
    mov r13, rdi
    mov r12, rsi
    mov rdi, [r12 + Red.accs]
    LOCLD rsi, edx, r12 + Red.loc
    call ce_var
    mov rbx, rax
    mov rdi, r13
    LOCLD rsi, edx, r12 + Red.loc
    call ce_var
    mov rsi, rax
    mov rdi, rbx
    mov rdx, [r12 + Red.t]
    xor ecx, ecx
    LOCLD r8, r9d, r12 + Red.loc
    call ce_index
    mov rbx, rax                    ; part
    mov rax, [r12 + Red.t]
    cmp dword [rax + Type.kind], TY_LIST
    jne .scalar
    mov rdi, [r12 + Red.place]
    call ce_copy
    mov r9, rax
    mov edi, I_LIST_EXTEND
    mov rsi, [t_void]
    LOCLD rdx, ecx, r12 + Red.loc
    mov r8d, 2
    sub rsp, 16
    mov [rsp], rbx
    xor eax, eax
    call ce_intr
    add rsp, 16
    mov rdi, rax
    call cs_expr
    jmp .out
.scalar:
    mov rdi, [r12 + Red.place]
    call ce_copy
    mov r13, rax
    mov rdi, [r12 + Red.place]
    call ce_copy
    mov rsi, rax
    mov edi, [r12 + Red.op]
    mov rdx, rbx
    mov rcx, [r12 + Red.t]
    LOCLD r8, r9d, r12 + Red.loc
    call rd_apply
    mov rsi, rax
    mov rdi, r13
    LOCLD rdx, ecx, r12 + Red.loc
    call cs_assign
.out:
    FLEAVE

; ---------------------------------------------------------------------------
; parallel for, parallel [...]
; ---------------------------------------------------------------------------

; static CVar *par_loop(FnCtx *ctx, ForVars *fv, Expr *iter_ast, Loc loc, ReduceVar *rv,
;                       int nrv, Stmt *stmt, Expr *comp, Type *want_elem)
;   rdi = ctx, rsi = fv, rdx = iter_ast, rcx:r8 = loc, r9 = rv; on the stack nrv, stmt,
;   comp, want_elem.
;   Lowers a loop whose passes run as tasks. With `comp`, the passes build the list a
;   comprehension describes, and the variable holding that list is returned; otherwise
;   the result is NULL (also after a message).
;
;   rbx = ctx throughout. Other values are in the frame. tc, the task's context, is
;   [rbp + v_t + TaskB.tc].
FUNC par_loop
    FRAME_BEGIN pl
    LOCAL pl_loc, 16
    LOCAL pl_fv, 8
    LOCAL pl_iter_ast, 8
    LOCAL pl_rv, 8
    LOCAL pl_nrv, 8
    LOCAL pl_stmt, 8
    LOCAL pl_comp, 8
    LOCAL pl_want, 8
    LOCAL pl_iter, 8                 ; CExpr *: what is gone through
    LOCAL pl_it, 8                   ; Type *: its type
    LOCAL pl_src, 8                  ; CVar *: the list (snapshot), or NULL for a range
    LOCAL pl_lo0, 8                  ; CVar *: the start of a range
    LOCAL pl_hi0, 8
    LOCAL pl_loe, 8
    LOCAL pl_hie, 8
    LOCAL pl_n, 8                    ; CVar *: the number of passes
    LOCAL pl_reds, 8                 ; Red *
    LOCAL pl_nred, 8
    LOCAL pl_nch, 8                  ; CVar *: the number of chunks
    LOCAL pl_caccs, 8
    LOCAL pl_crep, 8
    LOCAL pl_prep, 8
    LOCAL pl_j, 8
    LOCAL pl_loop, 8
    LOCAL pl_elem, 8
    LOCAL pl_clo, 8
    LOCAL pl_failed, 8
    LOCAL pl_owner, 8
    LOCAL pl_d, 8
    LOCAL pl_tmp, 8
    LOCAL pl_tmp2, 8
    LOCAL pl_lbody, 16               ; StmtVec
    LOCAL pl_cst, CompState_size
    LOCAL pl_rg, Region_size         ; Region
    LOCAL pl_t, TaskB_size           ; TaskB
    FENTER_FRAME
    mov rbx, rdi
    mov [rbp + pl_fv], rsi
    mov [rbp + pl_iter_ast], rdx
    mov [rbp + pl_loc], rcx
    mov [rbp + pl_loc + 8], r8d
    mov [rbp + pl_rv], r9
    mov eax, [rbp + 16]
    mov [rbp + pl_nrv], eax
    mov rax, [rbp + 24]
    mov [rbp + pl_stmt], rax
    mov rax, [rbp + 32]
    mov [rbp + pl_comp], rax
    mov rax, [rbp + 40]
    mov [rbp + pl_want], rax
    mov byte [program_uses_threads], 1
    mov rdi, rbx
    mov rsi, [rbp + pl_iter_ast]
    xor edx, edx
    call check_expr
    mov [rbp + pl_iter], rax
    mov rax, [rax + CExpr.type]
    mov [rbp + pl_it], rax
    cmp dword [rax + Type.kind], TY_ERROR
    je .ret_null
    mov rdi, rbx
    VLOC rsi, edx
    call par_allowed
    test al, al
    jz .ret_null
    mov rax, [rbp + pl_it]
    cmp dword [rax + Type.kind], TY_EMPTY_LIST
    jne .have_it
    mov rdi, [t_int]
    call type_list
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rbp + pl_iter]
    VLOC rcx, r8d
    STR r9, "the loop"
    call coerce
    mov [rbp + pl_iter], rax
    mov rax, [rax + CExpr.type]
    mov [rbp + pl_it], rax
.have_it:
    mov rax, [rbp + pl_it]
    mov ecx, [rax + Type.kind]
    cmp ecx, TY_LIST
    je .kind_ok
    cmp ecx, TY_RANGE
    je .kind_ok
    mov rdi, rax
    call type_str
    mov rcx, rax
    mov rax, [rbp + pl_iter_ast]
    LOCLD rdi, esi, rax + Expr.loc
    STR rdx, "a parallel loop goes through a list or a range, but this is `%s`"
    xor eax, eax
    call error_at
    jmp .ret_null
.kind_ok:
    mov rax, [rbp + pl_fv]
    cmp qword [rax + ForVars.v2], 0
    je .no_v2
    mov rcx, [rbp + pl_it]
    cmp dword [rcx + Type.kind], TY_RANGE
    jne .no_v2
    LOCLD rdi, esi, rax + ForVars.loc
    STR rdx, "a range has no positions or keys; use one name: `for x in ...`"
    xor eax, eax
    call error_at
    jmp .ret_null
.no_v2:
    mov rax, [rbp + pl_stmt]
    test rax, rax
    jz .no_stmt
    cmp dword [rax + Stmt.ninvariants], 0
    je .no_stmt
    mov rcx, [rax + Stmt.invariants]
    mov rcx, [rcx]
    LOCLD rdi, esi, rcx + Expr.loc
    STR rdx, "a `parallel for` cannot have an `invariant`: its passes do not run one after another"
    xor eax, eax
    call error_at
    jmp .ret_null

    ; ---- what is gone through, and how many passes there are
.no_stmt:
    mov qword [rbp + pl_src], 0
    mov qword [rbp + pl_lo0], 0
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rbp + pl_n], rax
    mov rax, [rbp + pl_it]
    cmp dword [rax + Type.kind], TY_LIST
    jne .range
    mov rdi, rbx
    mov rsi, rax
    call new_tmp
    mov [rbp + pl_src], rax
    mov byte [rax + CVar.is_snapshot], 1
    mov rdi, rbx
    mov rsi, rax
    mov rdx, [rbp + pl_iter]
    VLOC rcx, r8d
    call emit_let
    mov rdi, [rbp + pl_src]
    VLOC rsi, edx
    call ce_var
    mov r9, rax
    mov edi, I_LEN
    mov rsi, [t_int]
    VLOC rdx, ecx
    mov r8d, 1
    xor eax, eax
    call ce_intr
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rbp + pl_n]
    VLOC rcx, r8d
    call emit_let
    jmp .reduce_vars
.range:
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rbp + pl_hi0], rax
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rbp + pl_lo0], rax
    mov rax, [rbp + pl_iter]
    cmp dword [rax + CExpr.kind], CE_RANGE
    jne .tuple
    mov rcx, [rax + CExpr.a]
    mov [rbp + pl_loe], rcx
    mov rcx, [rax + CExpr.b]
    mov [rbp + pl_hie], rcx
    jmp .have_lohi
.tuple:                             ; a range value: its two parts
    mov rdi, rbx
    mov rsi, [rbp + pl_it]
    call new_tmp
    mov r12, rax
    mov rdi, rbx
    mov rsi, rax
    mov rdx, [rbp + pl_iter]
    VLOC rcx, r8d
    call emit_let
    mov edi, CE_TUPLE_GET
    mov rsi, [t_int]
    VLOC rdx, ecx
    call ce_new
    mov [rbp + pl_loe], rax
    mov rdi, r12
    VLOC rsi, edx
    call ce_var
    mov rcx, [rbp + pl_loe]
    mov [rcx + CExpr.a], rax
    mov dword [rcx + CExpr.index], 0
    mov edi, CE_TUPLE_GET
    mov rsi, [t_int]
    VLOC rdx, ecx
    call ce_new
    mov [rbp + pl_hie], rax
    mov rdi, r12
    VLOC rsi, edx
    call ce_var
    mov rcx, [rbp + pl_hie]
    mov [rcx + CExpr.a], rax
    mov dword [rcx + CExpr.index], 1
.have_lohi:
    mov rdi, rbx
    mov rsi, [rbp + pl_lo0]
    mov rdx, [rbp + pl_loe]
    VLOC rcx, r8d
    call emit_let
    mov rdi, rbx
    mov rsi, [rbp + pl_hi0]
    mov rdx, [rbp + pl_hie]
    VLOC rcx, r8d
    call emit_let
    mov edi, CE_COND                ; n = hi0 > lo0 ? hi0 - lo0 : 0
    mov rsi, [t_int]
    VLOC rdx, ecx
    call ce_new
    mov r12, rax
    mov rdi, [rbp + pl_hi0]
    VLOC rsi, edx
    call ce_var
    mov r13, rax
    mov rdi, [rbp + pl_lo0]
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    mov edi, OP_GT
    mov rsi, r13
    VLOC rcx, r8d
    call ce_cmp
    mov [r12 + CExpr.a], rax
    mov rdi, [rbp + pl_hi0]
    VLOC rsi, edx
    call ce_var
    mov r13, rax
    mov rdi, [rbp + pl_lo0]
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    mov edi, OP_SUB
    mov rsi, r13
    mov rcx, [t_int]
    VLOC r8, r9d
    call ce_bin
    mov [r12 + CExpr.b], rax
    xor edi, edi
    mov rsi, [t_int]
    VLOC rdx, ecx
    call ce_int
    mov [r12 + CExpr.c], rax
    mov rdi, rbx
    mov rsi, [rbp + pl_n]
    mov rdx, r12
    VLOC rcx, r8d
    call emit_let

    ; ---- variables the passes combine into
.reduce_vars:
    movsxd rdi, dword [rbp + pl_nrv]
    inc rdi
    imul rdi, rdi, Red_size
    call xalloc
    mov [rbp + pl_reds], rax
    mov dword [rbp + pl_nred], 0
    mov qword [rbp + pl_nch], 0
    cmp dword [rbp + pl_nrv], 0
    jne .make_nch
    cmp qword [rbp + pl_comp], 0
    je .reds
.make_nch:
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rbp + pl_nch], rax
    mov rdi, [rbp + pl_n]
    VLOC rsi, edx
    call ce_var
    mov r9, rax
    mov edi, I_PAR_CHUNKS
    mov rsi, [t_int]
    VLOC rdx, ecx
    mov r8d, 1
    xor eax, eax
    call ce_intr
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rbp + pl_nch]
    VLOC rcx, r8d
    call emit_let
.reds:
    xor r14d, r14d                  ; k
.red_loop:
    cmp r14d, [rbp + pl_nrv]
    jge .red_done
    movsxd rax, r14d
    imul rax, rax, ReduceVar_size
    add rax, [rbp + pl_rv]
    mov r13, rax                    ; r = &rv[k]
    mov qword [rbp + pl_owner], 0
    mov rdi, rbx
    mov rsi, [r13 + ReduceVar.name]
    lea rdx, [rbp + pl_owner]
    call lookup_local
    mov r15, rax                    ; v
    test rax, rax
    jnz .have_v
    mov rdi, [r13 + ReduceVar.name] ; the closest local is offered, or the general advice
    call near_start
    mov rdi, rbx
    call near_locals
    call near_help
    mov r8, rax
    cmp byte [rax], 0
    jne .near_v
    STR r8, {10, "help: declare it before the loop"}
.near_v:
    LOCLD rdi, esi, r13 + ReduceVar.loc
    mov rcx, [r13 + ReduceVar.name]
    STR rdx, "there is no variable named `%s` to combine into%s"
    xor eax, eax
    call error_at
    jmp .ret_null
.have_v:
    xor r12d, r12d
.dup:                               ; listed twice?
    cmp r12d, [rbp + pl_nred]
    jge .dup_done
    movsxd rax, r12d
    imul rax, rax, Red_size
    add rax, [rbp + pl_reds]
    mov rax, [rax + Red.place]
    mov rax, [rax + CExpr.var]
    mov rax, [rax + CVar.name]
    cmp rax, [r15 + CVar.name]
    jne .dup_next
    LOCLD rdi, esi, r13 + ReduceVar.loc
    mov rcx, [r13 + ReduceVar.name]
    STR rdx, "`%s` is listed twice in `reduce`"
    xor eax, eax
    call error_at
    jmp .ret_null
.dup_next:
    inc r12d
    jmp .dup
.dup_done:
    mov rdi, rbx
    mov rsi, r15
    mov rdx, [rbp + pl_owner]
    LOCLD rcx, r8d, r13 + ReduceVar.loc
    call read_var
    mov r12, rax                    ; place
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_ERROR
    je .ret_null
    cmp dword [r12 + CExpr.kind], CE_VAR
    je .place_var
    LOCLD rdi, esi, r13 + ReduceVar.loc
    mov rcx, [r13 + ReduceVar.name]
    STR rdx, "`%s` cannot be a `reduce` variable here"
    xor eax, eax
    call error_at
    jmp .ret_null
.place_var:
    mov rdi, rbx
    mov rsi, r12
    LOCLD rdx, ecx, r13 + ReduceVar.loc
    STR r8, "combine results into"
    xor r9d, r9d
    call require_writable
    test al, al
    jz .ret_null
    mov r15, [r12 + CExpr.type]     ; t
    mov edi, [r13 + ReduceVar.op]
    mov rsi, r15
    call rd_type_ok
    test al, al
    jnz .type_ok
    mov edi, [r13 + ReduceVar.op]
    call rd_name
    mov [rbp + pl_tmp], rax
    mov rdi, r15
    call type_str
    mov [rbp + pl_tmp2], rax
    mov eax, [r13 + ReduceVar.op]
    cmp eax, T_ANDAND
    je .what_bool
    cmp eax, T_OROR
    je .what_bool
    cmp eax, T_PLUS
    je .what_plus
    STR r10, "numbers"
    jmp .what_have
.what_bool:
    STR r10, "`bool` values"
    jmp .what_have
.what_plus:
    STR r10, "numbers or lists"
.what_have:
    LOCLD rdi, esi, r13 + ReduceVar.loc
    STR rdx, "`reduce (%s: %s)` does not work on `%s`: `%s` combines %s"
    mov rcx, [r13 + ReduceVar.name]
    mov r8, [rbp + pl_tmp]
    mov r9, [rbp + pl_tmp2]
    sub rsp, 16
    mov [rsp], r8
    mov [rsp + 8], r10
    xor eax, eax
    call error_at
    add rsp, 16
    jmp .ret_null
.type_ok:
    movsxd rax, dword [rbp + pl_nred]
    inc dword [rbp + pl_nred]
    imul rax, rax, Red_size
    add rax, [rbp + pl_reds]         ; d = &reds[nred++]
    mov [rbp + pl_d], rax
    mov ecx, [r13 + ReduceVar.op]
    mov [rax + Red.op], ecx
    mov [rax + Red.place], r12
    mov [rax + Red.t], r15
    mov rcx, [r13 + ReduceVar.loc]
    mov [rax + Red.loc], rcx
    mov ecx, [r13 + ReduceVar.loc + 8]
    mov [rax + Red.loc + 8], ecx
    mov rdi, r15                    ; d->accs = new_tmp(ctx, type_list(t))
    call type_list
    mov rdi, rbx
    mov rsi, rax
    call new_tmp
    mov rcx, [rbp + pl_d]
    mov [rcx + Red.accs], rax
    mov rdi, r15                    ; one = [neutral]
    call type_list
    mov rsi, rax
    mov edi, CE_LIST
    VLOC rdx, ecx
    call ce_new
    mov r12, rax
    mov dword [r12 + CExpr.nargs], 1
    mov edi, 8
    call xalloc
    mov [r12 + CExpr.args], rax
    mov edi, [r13 + ReduceVar.op]
    mov rsi, r15
    VLOC rdx, ecx
    call rd_neutral
    mov rcx, [r12 + CExpr.args]
    mov [rcx], rax
    mov rdi, [rbp + pl_nch]          ; let accs = [neutral] * nch
    VLOC rsi, edx
    call ce_var
    mov [rbp + pl_tmp], rax
    mov rdi, r15
    call type_list
    mov rsi, rax
    mov edi, I_LIST_REPEAT
    VLOC rdx, ecx
    mov r8d, 2
    mov r9, r12
    sub rsp, 16
    mov rax, [rbp + pl_tmp]
    mov [rsp], rax
    xor eax, eax
    call ce_intr
    add rsp, 16
    mov rdx, rax
    mov rax, [rbp + pl_d]
    mov rsi, [rax + Red.accs]
    mov rdi, rbx
    VLOC rcx, r8d
    call emit_let
    inc r14d
    jmp .red_loop
.red_done:
    mov qword [rbp + pl_caccs], 0
    mov qword [rbp + pl_crep], 0
    cmp qword [rbp + pl_comp], 0
    je .prep
    mov rdi, rbx                    ; the list the passes' lists are collected in
    mov rsi, [t_error]
    call new_tmp
    mov [rbp + pl_caccs], rax
    mov edi, CE_LIST
    mov rsi, [t_error]
    VLOC rdx, ecx
    call ce_new
    mov r12, rax
    mov dword [r12 + CExpr.nargs], 1
    mov edi, 8
    call xalloc
    mov [r12 + CExpr.args], rax
    mov edi, CE_LIST
    mov rsi, [t_error]
    VLOC rdx, ecx
    call ce_new
    mov rcx, [r12 + CExpr.args]
    mov [rcx], rax
    mov rdi, [rbp + pl_nch]
    VLOC rsi, edx
    call ce_var
    mov [rbp + pl_tmp], rax
    mov edi, I_LIST_REPEAT
    mov rsi, [t_error]
    VLOC rdx, ecx
    mov r8d, 2
    mov r9, r12
    sub rsp, 16
    mov rax, [rbp + pl_tmp]
    mov [rsp], rax
    xor eax, eax
    call ce_intr
    add rsp, 16
    mov [rbp + pl_crep], rax
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rbp + pl_caccs]
    VLOC rcx, r8d
    call emit_let
.prep:
    mov edi, CS_BLOCK
    VLOC rsi, edx
    call cs_new
    mov [rbp + pl_prep], rax
    mov rdi, rbx
    mov rsi, rax
    call emit

    ; ---- the task: for j in lo..hi { one pass }
    mov rdi, rbx
    lea rsi, [rbp + pl_t]
    call task_begin
    lea rdi, [rbp + pl_rg]           ; Region rg = {0}
    xor eax, eax
    mov ecx, Region_size / 8
    rep stosq
    mov byte [rbp + pl_rg + Region.is_loop], 1
    mov rax, [rbp + pl_loc]
    mov [rbp + pl_rg + Region.loc], rax
    mov eax, [rbp + pl_loc + 8]
    mov [rbp + pl_rg + Region.loc + 8], eax
    mov rax, [rbp + pl_prep]
    mov [rbp + pl_rg + Region.prep], rax
    mov rax, [rbp + pl_t + TaskB.chunk]
    mov [rbp + pl_rg + Region.dvars], rax
    mov dword [rbp + pl_rg + Region.ndvars], 1
    xor r14d, r14d
.mine_loop:                         ; inside the task the name stands for the task's own running value
    cmp r14d, [rbp + pl_nred]
    jge .mine_done
    movsxd rax, r14d
    imul rax, rax, Red_size
    add rax, [rbp + pl_reds]
    mov r13, rax                    ; d
    mov edi, CVar_size
    call xalloc
    mov r12, rax                    ; mine
    mov rax, [r13 + Red.place]
    mov rax, [rax + CExpr.var]
    mov rax, [rax + CVar.name]
    mov [r12 + CVar.name], rax
    mov rax, [r13 + Red.t]
    mov [r12 + CVar.type], rax
    call next_id
    mov [r12 + CVar.id], eax
    mov rax, [r13 + Red.loc]
    mov [r12 + CVar.loc], rax
    mov eax, [r13 + Red.loc + 8]
    mov [r12 + CVar.loc + 8], eax
    mov rax, [rbp + pl_t + TaskB.f]
    mov [r12 + CVar.fn], rax
    mov byte [r12 + CVar.has_init], 1
    mov byte [r12 + CVar.used], 1
    mov byte [r12 + CVar.mutated], 1
    mov dword [r12 + CVar.da], -1
    STR rdi, "r_%s_%d"
    mov rsi, [r12 + CVar.name]
    mov edx, [r12 + CVar.id]
    xor eax, eax
    call xfmt
    mov [r12 + CVar.cname], rax
    mov rax, [rbp + pl_t + TaskB.tc + FnCtx.scope]
    lea rdi, [rax + Scope.vars]
    mov rsi, r12
    call vec_push8
    mov edi, [r13 + Red.op]
    mov rsi, [r13 + Red.t]
    VLOC rdx, ecx
    call rd_neutral
    mov rdx, rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, r12
    VLOC rcx, r8d
    call emit_let
    mov [r13 + Red.mine], r12
    inc r14d
    jmp .mine_loop
.mine_done:
    lea rdi, [rbp + pl_cst]          ; CompState cst = {0}
    xor eax, eax
    mov ecx, CompState_size / 8
    rep stosq
    cmp qword [rbp + pl_comp], 0
    je .no_comp
    mov rax, [rbp + pl_comp]
    mov [rbp + pl_cst + CompState.e], rax
    mov rax, [rbp + pl_want]
    mov [rbp + pl_cst + CompState.want_elem], rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [t_error]
    call new_tmp
    mov [rbp + pl_cst + CompState.out], rax
    mov edi, CE_LIST
    mov rsi, [t_error]
    VLOC rdx, ecx
    call ce_new
    mov [rbp + pl_cst + CompState.init], rax
    mov rdx, rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [rbp + pl_cst + CompState.out]
    VLOC rcx, r8d
    call emit_let
.no_comp:
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [t_int]
    call new_tmp
    mov [rbp + pl_j], rax
    mov rdi, [rbp + pl_t + TaskB.lo]
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [rbp + pl_j]
    VLOC rcx, r8d
    call emit_let
    mov edi, CS_LOOP
    VLOC rsi, edx
    call cs_new
    mov [rbp + pl_loop], rax
    mov rdi, [rbp + pl_j]            ; loop->e = j < hi
    VLOC rsi, edx
    call ce_var
    mov [rbp + pl_tmp], rax
    mov rdi, [rbp + pl_t + TaskB.hi]
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    mov edi, OP_LT
    mov rsi, [rbp + pl_tmp]
    VLOC rcx, r8d
    call ce_cmp
    mov rcx, [rbp + pl_loop]
    mov [rcx + CStmt.e], rax
    mov qword [rbp + pl_lbody], 0    ; the statements of one pass go to lbody
    mov qword [rbp + pl_lbody + 8], 0
    lea rax, [rbp + pl_lbody]
    mov [rbp + pl_t + TaskB.tc + FnCtx.out], rax
    mov dword [rbp + pl_t + TaskB.tc + FnCtx.loop_depth], 1
    mov dword [rbp + pl_t + TaskB.tc + FnCtx.task_loop_depth], 1
    lea rdi, [rbp + pl_t + TaskB.tc]
    call push_scope
    cmp qword [rbp + pl_src], 0
    je .elem_range
    lea rdi, [rbp + pl_t + TaskB.tc] ; elem = src[j]
    mov rsi, [rbp + pl_src]
    mov rdx, rbx
    VLOC rcx, r8d
    call read_var
    mov [rbp + pl_tmp], rax
    mov rdi, [rbp + pl_j]
    VLOC rsi, edx
    call ce_var
    mov rsi, rax
    mov rdi, [rbp + pl_tmp]
    mov rax, [rbp + pl_it]
    mov rdx, [rax + Type.elem]
    xor ecx, ecx
    VLOC r8, r9d
    call ce_index
    mov [rbp + pl_elem], rax
    jmp .have_elem
.elem_range:                        ; elem = lo0 + j, unchecked
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [rbp + pl_lo0]
    mov rdx, rbx
    VLOC rcx, r8d
    call read_var
    mov [rbp + pl_tmp], rax
    mov rdi, [rbp + pl_j]
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    mov edi, OP_ADD
    mov rsi, [rbp + pl_tmp]
    mov rcx, [t_int]
    VLOC r8, r9d
    call ce_bin
    mov byte [rax + CExpr.checked], 0
    mov [rbp + pl_elem], rax
.have_elem:
    mov rax, [rbp + pl_fv]
    cmp qword [rax + ForVars.pat], 0
    je .no_pat
    mov rax, [rbp + pl_elem]         ; for a pattern: a temporary, then the pattern is bound to it
    mov rsi, [rax + CExpr.type]
    lea rdi, [rbp + pl_t + TaskB.tc]
    call new_tmp
    mov r12, rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, r12
    mov rdx, [rbp + pl_elem]
    VLOC rcx, r8d
    call emit_let
    mov rdi, r12
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    mov rax, [rbp + pl_fv]
    mov rsi, [rax + ForVars.pat]
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov ecx, 1
    call bind_pattern
    jmp .body
.no_pat:
    cmp qword [rax + ForVars.v2], 0
    je .one_name
    lea rdi, [rbp + pl_t + TaskB.tc] ; `for i, x in xs`: i is the position
    mov rsi, [rax + ForVars.v1]
    mov rdx, [t_int]
    lea rcx, [rax + ForVars.loc]
    call declare_fixed
    mov r12, rax
    mov byte [r12 + CVar.used], 1
    mov rdi, [rbp + pl_j]
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, r12
    VLOC rcx, r8d
    call emit_let
    movsxd rax, dword [rbp + pl_rg + Region.ndvars]
    mov [rbp + pl_rg + Region.dvars + rax*8], r12
    inc dword [rbp + pl_rg + Region.ndvars]
    mov rax, [rbp + pl_fv]
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [rax + ForVars.v2]
    mov rdx, [rbp + pl_elem]
    mov rdx, [rdx + CExpr.type]
    lea rcx, [rax + ForVars.loc]
    call declare_fixed
    mov r12, rax
    mov byte [r12 + CVar.used], 1
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, r12
    mov rdx, [rbp + pl_elem]
    VLOC rcx, r8d
    call emit_let
    jmp .body
.one_name:
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [rax + ForVars.v1]
    mov rdx, [rbp + pl_elem]
    mov rdx, [rdx + CExpr.type]
    lea rcx, [rax + ForVars.loc]
    call declare_fixed
    mov r12, rax
    mov byte [r12 + CVar.used], 1
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, r12
    mov rdx, [rbp + pl_elem]
    VLOC rcx, r8d
    call emit_let
    cmp qword [rbp + pl_src], 0
    jne .body
    movsxd rax, dword [rbp + pl_rg + Region.ndvars]     ; every pass of a range has a different number
    mov [rbp + pl_rg + Region.dvars + rax*8], r12
    inc dword [rbp + pl_rg + Region.ndvars]
.body:
    cmp qword [rbp + pl_comp], 0
    je .stmts
    lea rdi, [rbp + pl_t + TaskB.tc]
    lea rsi, [rbp + pl_cst]
    call comp_body
    jmp .body_done
.stmts:
    xor r14d, r14d
.stmt_loop:
    mov rax, [rbp + pl_stmt]
    mov rax, [rax + Stmt.body]
    cmp r14d, [rax + Stmt.nstmts]
    jge .body_done
    mov rax, [rax + Stmt.stmts]
    mov rsi, [rax + r14*8]
    lea rdi, [rbp + pl_t + TaskB.tc]
    call check_stmt
    inc r14d
    jmp .stmt_loop
.body_done:
    lea rdi, [rbp + pl_t + TaskB.tc]
    call pop_scope
    lea rax, [rbp + pl_t + TaskB.body]
    mov [rbp + pl_t + TaskB.tc + FnCtx.out], rax
    mov dword [rbp + pl_t + TaskB.tc + FnCtx.loop_depth], 0
    mov rcx, [rbp + pl_loop]
    mov rax, [rbp + pl_lbody + VEC_data]
    mov [rcx + CStmt.body], rax
    mov eax, [rbp + pl_lbody + VEC_len]
    mov [rcx + CStmt.nbody], eax
    mov edi, 8                      ; loop->step = { j = j + 1 }
    call xalloc
    mov rcx, [rbp + pl_loop]
    mov [rcx + CStmt.step], rax
    mov rdi, [rbp + pl_j]
    VLOC rsi, edx
    call ce_var
    mov [rbp + pl_tmp], rax
    mov rdi, [rbp + pl_j]
    VLOC rsi, edx
    call add1
    mov rsi, rax
    mov rdi, [rbp + pl_tmp]
    VLOC rdx, ecx
    call cs_assign
    mov rcx, [rbp + pl_loop]
    mov rdx, [rcx + CStmt.step]
    mov [rdx], rax
    mov dword [rcx + CStmt.nstep], 1
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, rcx
    call emit
    mov dword [rbp + pl_failed], 0
    cmp qword [rbp + pl_comp], 0
    je .results
    cmp byte [rbp + pl_cst + CompState.failed], 0
    jne .failed
    mov rax, [rbp + pl_cst + CompState.out]
    mov r12, [rax + CVar.type]      ; lt: the type of the list one pass builds
    cmp dword [r12 + Type.kind], TY_ERROR
    je .failed
    mov rdi, r12
    call type_list
    mov rcx, [rbp + pl_caccs]
    mov [rcx + CVar.type], rax
    mov rcx, [rbp + pl_crep]
    mov [rcx + CExpr.type], rax
    mov rcx, [rcx + CExpr.args]
    mov rcx, [rcx]
    mov [rcx + CExpr.type], rax
    mov rcx, [rcx + CExpr.args]
    mov rcx, [rcx]
    mov [rcx + CExpr.type], r12
    jmp .results
.failed:
    mov dword [rbp + pl_failed], 1

    ; ---- hand the task's results over, in the slot of its chunk
.results:
    xor r14d, r14d
.slot_loop:
    cmp dword [rbp + pl_failed], 0
    jne .slot_done
    cmp r14d, [rbp + pl_nred]
    jge .slot_done
    movsxd rax, r14d
    imul rax, rax, Red_size
    add rax, [rbp + pl_reds]
    mov r13, rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [r13 + Red.accs]
    mov rdx, rbx
    VLOC rcx, r8d
    call capture_by_ref
    mov r12, rax                    ; slot
    mov byte [r12 + CVar.mutated], 1
    mov rdi, r12
    VLOC rsi, edx
    call ce_var
    mov [rbp + pl_tmp], rax
    mov rdi, [rbp + pl_t + TaskB.chunk]
    VLOC rsi, edx
    call ce_var
    mov rsi, rax
    mov rdi, [rbp + pl_tmp]
    mov rdx, [r13 + Red.t]
    xor ecx, ecx
    VLOC r8, r9d
    call ce_index
    mov [rbp + pl_tmp], rax
    mov rdi, [r13 + Red.mine]
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [rbp + pl_tmp]
    VLOC rcx, r8d
    call emit_assign
    inc r14d
    jmp .slot_loop
.slot_done:
    cmp qword [rbp + pl_comp], 0
    je .task_done
    cmp dword [rbp + pl_failed], 0
    jne .task_done
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [rbp + pl_caccs]
    mov rdx, rbx
    VLOC rcx, r8d
    call capture_by_ref
    mov r12, rax
    mov byte [r12 + CVar.mutated], 1
    mov rdi, r12
    VLOC rsi, edx
    call ce_var
    mov [rbp + pl_tmp], rax
    mov rdi, [rbp + pl_t + TaskB.chunk]
    VLOC rsi, edx
    call ce_var
    mov rsi, rax
    mov rdi, [rbp + pl_tmp]
    mov rax, [rbp + pl_cst + CompState.out]
    mov rdx, [rax + CVar.type]
    xor ecx, ecx
    VLOC r8, r9d
    call ce_index
    mov [rbp + pl_tmp], rax
    mov rdi, [rbp + pl_cst + CompState.out]
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    lea rdi, [rbp + pl_t + TaskB.tc]
    mov rsi, [rbp + pl_tmp]
    VLOC rcx, r8d
    call emit_assign
.task_done:
    mov rdi, rbx
    lea rsi, [rbp + pl_t]
    VLOC rdx, ecx
    call task_end
    mov [rbp + pl_clo], rax
    cmp dword [rbp + pl_failed], 0
    jne .ret_null
    mov edi, 8
    call xalloc
    mov [rbp + pl_rg + Region.tasks], rax
    mov rcx, [rbp + pl_t + TaskB.f]
    mov [rax], rcx
    mov dword [rbp + pl_rg + Region.ntasks], 1
    mov edi, 8
    call xalloc
    mov [rbp + pl_rg + Region.closures], rax
    mov rcx, [rbp + pl_clo]
    mov [rax], rcx
    lea rdi, [regions]
    lea rsi, [rbp + pl_rg]
    mov edx, Region_size
    call vec_push_n
    mov rdi, [rbp + pl_n]            ; par_for(n, task)
    VLOC rsi, edx
    call ce_var
    mov r9, rax
    mov edi, I_PAR_FOR
    mov rsi, [t_void]
    VLOC rdx, ecx
    mov r8d, 2
    sub rsp, 16
    mov rax, [rbp + pl_clo]
    mov [rsp], rax
    xor eax, eax
    call ce_intr
    add rsp, 16
    mov rsi, rax
    mov rdi, rbx
    call emit_expr

    ; ---- combine, always in the order of the chunks
    xor r14d, r14d
.comb_loop:
    cmp r14d, [rbp + pl_nred]
    jge .comb_done
    movsxd rcx, r14d
    imul rcx, rcx, Red_size
    add rcx, [rbp + pl_reds]
    mov rdi, rbx
    mov rsi, [rbp + pl_nch]
    lea rdx, [combine_stmt]
    VLOC r8, r9d
    call emit_chunk_loop
    inc r14d
    jmp .comb_loop
.comb_done:
    cmp qword [rbp + pl_comp], 0
    je .ret_null
    mov rax, [rbp + pl_cst + CompState.out]
    mov rsi, [rax + CVar.type]
    mov rdi, rbx
    call new_tmp
    mov r12, rax                    ; res
    mov rax, [rbp + pl_cst + CompState.out]
    mov rsi, [rax + CVar.type]
    mov edi, CE_LIST
    VLOC rdx, ecx
    call ce_new
    mov rdx, rax
    mov rdi, rbx
    mov rsi, r12
    VLOC rcx, r8d
    call emit_let
    mov edi, Red_size
    call xalloc
    mov r13, rax
    mov dword [r13 + Red.op], T_PLUS
    mov rdi, r12
    VLOC rsi, edx
    call ce_var
    mov [r13 + Red.place], rax
    mov rax, [rbp + pl_cst + CompState.out]
    mov rax, [rax + CVar.type]
    mov [r13 + Red.t], rax
    mov rax, [rbp + pl_caccs]
    mov [r13 + Red.accs], rax
    mov qword [r13 + Red.mine], 0
    mov rax, [rbp + pl_loc]
    mov [r13 + Red.loc], rax
    mov eax, [rbp + pl_loc + 8]
    mov [r13 + Red.loc + 8], eax
    mov rdi, rbx
    mov rsi, [rbp + pl_nch]
    lea rdx, [combine_stmt]
    mov rcx, r13
    VLOC r8, r9d
    call emit_chunk_loop
    mov rax, r12
    jmp .out
.ret_null:
    xor eax, eax
.out:
    FLEAVE

; void check_parallel_for(FnCtx *ctx, Stmt *s)          rdi = ctx, rsi = s
;   A `parallel for` statement.
;   rbx = ctx, r12 = s
FUNC check_parallel_for
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    cmp byte [r12 + Stmt.is_ref], 0
    je .go
    LOCLD rdi, esi, r12 + Stmt.loc
    STR rdx, {"`parallel for` cannot be `for ref`", 10, "help: change the list by position instead: `for i, x in xs { xs[i] = ...; }`"}
    xor eax, eax
    call error_at
    jmp .done
.go:
    mov rdi, rbx
    call push_scope
    mov rdi, rbx
    lea rsi, [r12 + Stmt.fv]
    mov rdx, [r12 + Stmt.iter]
    LOCLD rcx, r8d, r12 + Stmt.loc
    mov r9, [r12 + Stmt.reduces]
    sub rsp, 32
    mov eax, [r12 + Stmt.nreduces]
    mov [rsp], rax
    mov [rsp + 8], r12
    mov qword [rsp + 16], 0
    mov qword [rsp + 24], 0
    call par_loop
    add rsp, 32
    mov rdi, rbx
    call pop_scope
.done:
    FLEAVE

; CExpr *check_parallel_comp(FnCtx *ctx, Expr *e, Type *expected)
;   rdi = ctx, rsi = e, rdx = expected.   A `parallel [ ... for ... ]` comprehension.
;   rbx = ctx, r12 = e, r13 = the element type wanted, r14 = the outer output list,
;   r15 = the list variable; the statements go to [rsp] (a StmtVec)
FUNC check_parallel_comp
    FRAME_BEGIN pc
    LOCAL pc_loc, 16
    LOCAL pc_sv, 16
    LOCAL pc_nerr, 8
    FENTER_FRAME
    mov rbx, rdi
    mov r12, rsi
    mov rax, [r12 + Expr.loc]
    mov [rbp + pc_loc], rax
    mov eax, [r12 + Expr.loc + 8]
    mov [rbp + pc_loc + 8], eax
    xor r13d, r13d                  ; want = NULL
    test rdx, rdx
    jz .have_want
    cmp dword [rdx + Type.kind], TY_OPT
    jne .not_opt
    mov rdx, [rdx + Type.elem]
.not_opt:
    cmp dword [rdx + Type.kind], TY_LIST
    jne .have_want
    mov r13, [rdx + Type.elem]
.have_want:
    mov qword [rbp + pc_sv], 0
    mov qword [rbp + pc_sv + 8], 0
    mov r14, [rbx + FnCtx.out]
    mov eax, [error_count]
    mov [rbp + pc_nerr], eax
    lea rax, [rbp + pc_sv]
    mov [rbx + FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    mov rdi, rbx
    mov rax, [r12 + Expr.comps]
    lea rsi, [rax + CompClause.vars]
    mov rdx, [rax + CompClause.iter]
    VLOC rcx, r8d
    xor r9d, r9d
    sub rsp, 32
    mov qword [rsp], 0
    mov qword [rsp + 8], 0
    mov [rsp + 16], r12
    mov [rsp + 24], r13
    call par_loop
    add rsp, 32
    mov r15, rax
    mov rdi, rbx
    call pop_scope
    mov [rbx + FnCtx.out], r14
    test r15, r15
    jnz .have_res
    mov eax, [error_count]
    cmp eax, [rbp + pc_nerr]
    jne .error
    VLOC rdi, esi
    STR rdx, "cannot work out what this comprehension holds"
    xor eax, eax
    call error_at
.error:
    VLOC rdi, esi
    call ce_error
    jmp .out
.have_res:
    mov rdi, r15
    VLOC rsi, edx
    call ce_var
    mov rdx, rax
    mov rdi, [rbp + pc_sv]
    mov rsi, [rbp + pc_sv + 8]
    mov rcx, [r15 + CVar.type]
    VLOC r8, r9d
    call ce_block
.out:
    FLEAVE

; ---------------------------------------------------------------------------
; parallel { ... }
; ---------------------------------------------------------------------------

; void check_parallel_block(FnCtx *ctx, Stmt *s)            rdi = ctx, rsi = s
;   Every statement of the block becomes a task; the tasks start together. A variable
;   that a task always gives a value has one after the block.
;   rbx = ctx, r12 = the number of statements, r13d = k, r14 = the list expression,
;   r15 = the region's tasks
FUNC check_parallel_block
    FRAME_BEGIN pb
    LOCAL pb_loc, 16
    LOCAL pb_s, 8
    LOCAL pb_rg, Region_size
    LOCAL pb_pt, 24
    LOCAL pb_assigned, 16            ; VarVec
    LOCAL pb_t, TaskB_size
    FENTER_FRAME
    mov rbx, rdi
    mov [rbp + pb_s], rsi
    mov rax, [rsi + Stmt.loc]
    mov [rbp + pb_loc], rax
    mov eax, [rsi + Stmt.loc + 8]
    mov [rbp + pb_loc + 8], eax
    mov byte [program_uses_threads], 1
    mov rdi, rbx
    VLOC rsi, edx
    call par_allowed
    test al, al
    jz .done
    mov rax, [rbp + pb_s]
    mov rax, [rax + Stmt.body]
    mov r12d, [rax + Stmt.nstmts]
    test r12d, r12d
    jz .done
    lea rdi, [rbp + pb_rg]           ; Region rg = {0}
    xor eax, eax
    mov ecx, Region_size / 8
    rep stosq
    mov rax, [rbp + pb_loc]
    mov [rbp + pb_rg + Region.loc], rax
    mov eax, [rbp + pb_loc + 8]
    mov [rbp + pb_rg + Region.loc + 8], eax
    movsxd rdi, r12d
    shl rdi, 3
    call xalloc
    mov [rbp + pb_rg + Region.tasks], rax
    movsxd rdi, r12d
    shl rdi, 3
    call xalloc
    mov [rbp + pb_rg + Region.closures], rax
    mov [rbp + pb_rg + Region.ntasks], r12d
    mov rax, [t_int]                ; the type of the list of tasks: a list of functions (int, int, int) -> void
    mov [rbp + pb_pt], rax
    mov [rbp + pb_pt + 8], rax
    mov [rbp + pb_pt + 16], rax
    lea rdi, [rbp + pb_pt]
    mov esi, 3
    mov rdx, [t_void]
    call type_func
    mov rdi, rax
    call type_list
    mov rsi, rax
    mov edi, CE_LIST
    VLOC rdx, ecx
    call ce_new
    mov r14, rax
    mov [r14 + CExpr.nargs], r12d
    movsxd rdi, r12d
    shl rdi, 3
    call xalloc
    mov [r14 + CExpr.args], rax
    mov qword [rbp + pb_assigned], 0
    mov qword [rbp + pb_assigned + 8], 0
    xor r13d, r13d
.task:
    cmp r13d, r12d
    jge .tasks_done
    mov rdi, rbx
    lea rsi, [rbp + pb_t]
    call task_begin
    mov rax, [rbp + pb_s]
    mov rax, [rax + Stmt.body]
    mov rax, [rax + Stmt.stmts]
    mov rsi, [rax + r13*8]
    lea rdi, [rbp + pb_t + TaskB.tc]
    call check_stmt
    xor r15d, r15d                  ; a variable that the task always gives a value has one after the block
.cap:
    cmp r15d, [rbp + pb_t + TaskB.tc + FnCtx.cap_inner + VEC_len]
    jge .cap_done
    mov rax, [rbp + pb_t + TaskB.tc + FnCtx.cap_inner + VEC_data]
    mov rax, [rax + r15*8]          ; inner
    cmp byte [rax + CVar.is_ref], 0
    je .cap_next
    mov ecx, [rax + CVar.da]
    test ecx, ecx
    js .cap_next
    cmp byte [rbp + pb_t + TaskB.tc + FnCtx.flow + Flow.dead], 0
    jne .cap_next
    mov edx, ecx
    shr edx, 6
    mov rdx, [rbp + pb_t + TaskB.tc + FnCtx.flow + Flow.assigned + rdx*8]
    and ecx, 63
    bt rdx, rcx
    jnc .cap_next
    mov rax, [rbp + pb_t + TaskB.tc + FnCtx.cap_outer + VEC_data]
    mov rsi, [rax + r15*8]
    lea rdi, [rbp + pb_assigned]
    call vec_push8
.cap_next:
    inc r15d
    jmp .cap
.cap_done:
    mov rdi, rbx
    lea rsi, [rbp + pb_t]
    VLOC rdx, ecx
    call task_end
    mov rcx, [rbp + pb_t + TaskB.f]
    mov rdx, [rbp + pb_rg + Region.tasks]
    mov [rdx + r13*8], rcx
    mov rdx, [rbp + pb_rg + Region.closures]
    mov [rdx + r13*8], rax
    mov rdx, [r14 + CExpr.args]
    mov [rdx + r13*8], rax
    inc r13d
    jmp .task
.tasks_done:
    lea rdi, [regions]
    lea rsi, [rbp + pb_rg]
    mov edx, Region_size
    call vec_push_n
    mov r9, r14                     ; par_run(list)
    mov edi, I_PAR_RUN
    mov rsi, [t_void]
    VLOC rdx, ecx
    mov r8d, 1
    xor eax, eax
    call ce_intr
    mov rsi, rax
    mov rdi, rbx
    call emit_expr
    xor r13d, r13d
.assign:
    cmp r13d, [rbp + pb_assigned + VEC_len]
    jge .done
    mov rax, [rbp + pb_assigned + VEC_data]
    mov rsi, [rax + r13*8]
    mov rdi, rbx
    VLOC rdx, ecx
    call da_assign
    inc r13d
    jmp .assign
.done:
    FLEAVE

; ---------------------------------------------------------------------------
; lock
; ---------------------------------------------------------------------------

; void check_lock(FnCtx *ctx, Stmt *s)                  rdi = ctx, rsi = s
;   `lock m as v { ... }`: m must be a Mutex; inside the body v stands for what it holds.
;   rbx = ctx, r12 = s, r13 = the mutex expression, r14 = v, r15 = the statement
FUNC check_lock
    FRAME_BEGIN lk
    LOCAL lk_loc, 16
    LOCAL lk_body, 16                ; StmtVec
    LOCAL lk_save, 8
    FENTER_FRAME
    mov rbx, rdi
    mov r12, rsi
    mov rax, [r12 + Stmt.loc]
    mov [rbp + lk_loc], rax
    mov eax, [r12 + Stmt.loc + 8]
    mov [rbp + lk_loc + 8], eax
    mov rsi, [r12 + Stmt.expr]
    xor edx, edx
    call check_expr
    mov r13, rax
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_ERROR
    je .done
    cmp dword [rax + Type.kind], TY_MUTEX
    je .mutex
    mov rdi, rax
    call type_str
    mov rcx, rax
    mov rax, [r12 + Stmt.expr]
    LOCLD rdi, esi, rax + Expr.loc
    STR rdx, "`lock` needs a `Mutex`, but this is `%s`"
    xor eax, eax
    call error_at
    jmp .done
.mutex:
    mov rdi, rbx
    call push_scope
    mov rax, [r13 + CExpr.type]
    mov rdi, rbx
    mov rsi, [r12 + Stmt.name]
    mov rdx, [rax + Type.elem]
    VLOC rcx, r8d
    xor r9d, r9d
    sub rsp, 16
    mov qword [rsp], 1
    call declare_local
    add rsp, 16
    mov r14, rax
    mov byte [r14 + CVar.is_ref], 1
    mov byte [r14 + CVar.used], 1
    mov byte [r14 + CVar.mutated], 1
    mov qword [rbp + lk_body], 0
    mov qword [rbp + lk_body + 8], 0
    mov rax, [rbx + FnCtx.out]
    mov [rbp + lk_save], rax
    lea rax, [rbp + lk_body]
    mov [rbx + FnCtx.out], rax
    inc dword [rbx + FnCtx.lock_depth]
    xor r15d, r15d
.stmts:
    mov rax, [r12 + Stmt.body]
    cmp r15d, [rax + Stmt.nstmts]
    jge .stmts_done
    mov rax, [rax + Stmt.stmts]
    mov rsi, [rax + r15*8]
    mov rdi, rbx
    call check_stmt
    inc r15d
    jmp .stmts
.stmts_done:
    dec dword [rbx + FnCtx.lock_depth]
    mov rax, [rbp + lk_save]
    mov [rbx + FnCtx.out], rax
    mov rdi, rbx
    call pop_scope
    mov edi, CS_LOCK
    VLOC rsi, edx
    call cs_new
    mov [rax + CStmt.e], r13
    mov [rax + CStmt.var], r14
    mov rcx, [rbp + lk_body + VEC_data]
    mov [rax + CStmt.body], rcx
    mov ecx, [rbp + lk_body + VEC_len]
    mov [rax + CStmt.nbody], ecx
    mov rdi, rbx
    mov rsi, rax
    call emit
.done:
    FLEAVE

; ---------------------------------------------------------------------------
; What functions change
; ---------------------------------------------------------------------------

; static void eff_note(Func *f, int bit, Loc loc, const char *what)
;   rdi = f, esi = bit, rdx:rcx = loc (first eight bytes, last four), r8 = what
;   Records that f has this kind of effect. The description kept is of a change to a
;   global or an object if there is one, else of the first effect.
FUNC eff_note
    mov eax, [rdi + Func.effects]
    test eax, esi
    jnz .ret                        ; already known
    test eax, eax
    jz .set                         ; the first effect
    cmp esi, EFF_IO
    je .keep                        ; an I/O effect never replaces what is there
    test eax, EFF_GLOBAL | EFF_HEAP
    jnz .keep                       ; a change to a global or an object stays
.set:
    mov [rdi + Func.eff_loc], rdx
    mov [rdi + Func.eff_loc + 8], ecx
    mov [rdi + Func.eff_what], r8
.keep:
    or [rdi + Func.effects], esi
.ret:
    ret

; The ops that print, read, wait, ... : { int op; const char *text } pairs, ended by -1.
section .rodata
align 8
io_table:
    dq I_PRINT, io_prints
    dq I_WRITE, io_prints
    dq I_READ_LINE, io_reads
    dq I_EXIT, io_exits
    dq I_WRITE_FILE, io_file
    dq I_APPEND_FILE, io_file
    dq I_REMOVE_FILE, io_file
    dq I_SLEEP, io_waits
    dq I_RANDOM, io_random
    dq I_SEED, io_random
    dq I_CLOCK, io_clock
    dq I_NOW, io_clock
    dq I_FOREIGN, io_foreign
    dq I_PY_IMPORT, io_python
    dq I_PY_GETATTR, io_python
    dq I_PY_SETATTR, io_python
    dq I_PY_CALL, io_python
    dq I_PY_GETITEM, io_python
    dq I_PY_SETITEM, io_python
    dq I_PY_BINOP, io_python
    dq I_PY_CMP, io_python
    dq I_PY_LEN, io_python
    dq I_PY_ITER, io_python
    dq I_PY_NEXT, io_python
    dq I_PY_ATTEMPT, io_python
    dq -1, 0
io_prints:  db "prints", 0
io_reads:   db "reads input", 0
io_exits:   db "ends the program", 0
io_file:    db "changes a file", 0
io_waits:   db "waits", 0
io_random:  db "uses random numbers", 0
io_clock:   db "reads the clock", 0
io_foreign: db "calls foreign code", 0
io_python:  db "runs Python code", 0

; The ops that change the list, map or set they are given as first argument.
writes_table:
    dd I_LIST_PUSH, I_LIST_POP, I_LIST_INSERT, I_LIST_REMOVE_AT, I_LIST_CLEAR, I_LIST_EXTEND
    dd I_MAP_SET, I_MAP_REMOVE, I_MAP_CLEAR, I_SET_ADD
    dd -1
section .text

; static const char *intr_io(int op)       edi = op
;   How the intrinsic touches the outside world, or NULL (reading files, the
;   environment and the arguments only looks; starting tasks is not a change either).
FUNC intr_io
    lea rax, [io_table]
.next:
    mov rcx, [rax]
    cmp rcx, -1
    je .none
    cmp ecx, edi
    je .found
    add rax, 16
    jmp .next
.found:
    mov rax, [rax + 8]
    ret
.none:
    xor eax, eax
    ret

; static bool intr_writes(int op)          edi = op
;   Does the intrinsic change its first argument (a list, map or set)?
FUNC intr_writes
    lea rax, [writes_table]
.next:
    mov ecx, [rax]
    cmp ecx, -1
    je .no
    cmp ecx, edi
    je .yes
    add rax, 4
    jmp .next
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool call_writes_arg(CExpr *e, int i)      rdi = e, esi = i
;   Does the call change its i-th argument: a `ref` argument, or the struct a method that
;   changes `this` is called on?
FUNC call_writes_arg
    mov rax, [rdi + CExpr.refs]
    test rax, rax
    jz .method
    movsxd rcx, esi
    cmp byte [rax + rcx], 0
    jne .yes
.method:
    test esi, esi
    jnz .no
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_CALL
    je .kind_ok
    cmp eax, CE_CALL_VIRT
    jne .no
.kind_ok:
    mov rax, [rdi + CExpr.fn]
    test rax, rax
    jz .no
    cmp byte [rax + Func.is_method], 0
    je .no
    cmp byte [rax + Func.is_ctor], 0
    jne .no
    mov rcx, [rax + Func.owner]
    test rcx, rcx
    jz .no
    cmp dword [rcx + Type.kind], TY_STRUCT
    jne .no
    cmp byte [rax + Func.mutates_this], 0
    jne .yes
.no:
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret

; static void eff_write(CExpr *p)            rdi = p
;   Changing this place: does it change a global, or an object that others may hold?
;   rbx = the whole place (for its location), r12 = the part being looked at
FUNC eff_write
    FENTER 0
    mov rbx, rdi
    mov r12, rdi
.loop:
    mov eax, [r12 + CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .step
    cmp eax, CE_MAP_GET
    je .step
    cmp eax, CE_TUPLE_GET
    je .step
    cmp eax, CE_OPT_GET
    je .step
    cmp eax, CE_ENUM_GET
    je .step
    jmp .done
.step:
    mov r12, [r12 + CExpr.a]
    jmp .loop
.var:
    mov rax, [r12 + CExpr.var]
    cmp byte [rax + CVar.is_global], 0
    je .done
    STR rdi, "changes the global variable `%s`"
    mov rsi, [rax + CVar.name]
    xor eax, eax
    call xfmt
    mov r8, rax
    mov rdi, [cur]
    mov esi, EFF_GLOBAL
    LOCLD rdx, ecx, rbx + CExpr.loc
    call eff_note
    jmp .done
.field:
    mov rax, [r12 + CExpr.a]
    mov rcx, [rax + CExpr.type]
    cmp dword [rcx + Type.kind], TY_CLASS
    jne .step                       ; a field of a struct is part of the struct
    mov rdx, [cur]
    cmp byte [rdx + Func.is_ctor], 0
    je .shared
    cmp byte [rdx + Func.this_escapes], 0   ; a constructor that lets the object out is not alone with it
    jne .shared
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .shared
    mov rsi, [rax + CExpr.var]
    cmp rsi, [rdx + Func.this_var]
    je .done                        ; a constructor building its own object
.shared:
    mov rdi, rcx
    call type_info
    movsxd rcx, dword [r12 + CExpr.index]
    imul rcx, rcx, Field_size
    add rcx, [rax + TypeInfo.fields]
    mov r13, [rcx + Field.name]
    mov rax, [r12 + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call type_str
    STR rdi, "changes the field `%s` of a `%s`, which other code may share"
    mov rsi, r13
    mov rdx, rax
    xor eax, eax
    call xfmt
    mov r8, rax
    mov rdi, [cur]
    mov esi, EFF_HEAP
    LOCLD rdx, ecx, rbx + CExpr.loc
    call eff_note
.done:
    FLEAVE

; static void edge_direct(Edge *ed, CExpr *e)       rdi = ed, rsi = e
;   Edge ed = { cur, e->fn, 0, NULL, NULL, e->loc }
FUNC edge_direct
    mov rax, [cur]
    mov [rdi + Edge.from], rax
    mov rax, [rsi + CExpr.fn]
    mov [rdi + Edge.to], rax
    mov dword [rdi + Edge.kind], 0
    mov qword [rdi + Edge.name], 0
    mov qword [rdi + Edge.ftype], 0
    mov rax, [rsi + CExpr.loc]
    mov [rdi + Edge.loc], rax
    mov eax, [rsi + CExpr.loc + 8]
    mov [rdi + Edge.loc + 8], eax
    ret

; static void eff_expr(CExpr *e)             rdi = e
;   Notes what the expression's own operations change, and the calls it makes.
;   rbx = e, r12d = argument index; an Edge is built at [rsp]
FUNC eff_expr
    test rdi, rdi
    jz .nil
    FENTER Edge_size
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INTR
    je .intr
    JCALL eax, .call
    cmp eax, CE_CLOSURE
    je .closure
    cmp eax, CE_FUNCREF
    je .funcref
    cmp eax, CE_BLOCK
    je .block
    jmp .rec
.intr:
    mov edi, [rbx + CExpr.op]
    call intr_writes
    test al, al
    jz .stream
    cmp dword [rbx + CExpr.nargs], 0
    je .stream
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax]
    call eff_write
.stream:
    cmp dword [rbx + CExpr.op], I_STREAM_NEXT
    jne .io
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .shared_stream
    mov rax, [rax + CExpr.var]
    cmp byte [rax + CVar.fresh_stream], 0
    jne .io                         ; a stream made right here
.shared_stream:
    mov rdi, [cur]
    mov esi, EFF_HEAP
    LOCLD rdx, ecx, rbx + CExpr.loc
    STR r8, "takes a value from a stream that other code may share"
    call eff_note
.io:
    mov edi, [rbx + CExpr.op]
    call intr_io
    test rax, rax
    jz .rec
    mov r8, rax
    mov rdi, [cur]
    mov esi, EFF_IO
    LOCLD rdx, ecx, rbx + CExpr.loc
    call eff_note
    jmp .rec
.call:
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .edge
    mov rdi, rbx
    mov esi, r12d
    call call_writes_arg
    test al, al
    jz .args_next
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call eff_write
.args_next:
    inc r12d
    jmp .args
.edge:
    mov rdi, rsp
    mov rsi, rbx
    call edge_direct
    cmp dword [rbx + CExpr.kind], CE_CALL_VIRT
    jne .not_virt
    mov dword [rsp + Edge.kind], 1
.not_virt:
    cmp dword [rbx + CExpr.kind], CE_CALL_IFACE
    jne .not_iface
    mov dword [rsp + Edge.kind], 2  ; by method name
    mov qword [rsp + Edge.to], 0
    mov rdi, [rbx + CExpr.type2]
    call type_info
    movsxd rcx, dword [rbx + CExpr.index]
    imul rcx, rcx, Method_size
    add rcx, [rax + TypeInfo.methods]
    mov rcx, [rcx + Method.name]
    mov [rsp + Edge.name], rcx
.not_iface:
    cmp dword [rbx + CExpr.kind], CE_CALL_CLOSURE
    jne .push_edge
    mov dword [rsp + Edge.kind], 3  ; by function type
    mov qword [rsp + Edge.to], 0
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    mov [rsp + Edge.ftype], rax
.push_edge:
    lea rdi, [edges]
    mov rsi, rsp
    mov edx, Edge_size
    call vec_push_n
    jmp .rec
.closure:
    mov rax, [rbx + CExpr.fn]
    cmp byte [rax + Func.is_task], 0
    jne .task
    mov byte [rax + Func.address_taken], 1
    jmp .rec
.task:                              ; a task started here runs here
    mov rdi, rsp
    mov rsi, rbx
    call edge_direct
    lea rdi, [edges]
    mov rsi, rsp
    mov edx, Edge_size
    call vec_push_n
    jmp .rec
.funcref:
    mov rax, [rbx + CExpr.fn]
    mov byte [rax + Func.address_taken], 1
    jmp .rec
.block:
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call eff_stmts
.rec:
    mov rdi, [rbx + CExpr.a]
    call eff_expr
    mov rdi, [rbx + CExpr.b]
    call eff_expr
    cmp dword [rbx + CExpr.kind], CE_INDEX
    je .no_c
    mov rdi, [rbx + CExpr.c]
    call eff_expr
.no_c:
    xor r12d, r12d
.rec_args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call eff_expr
    inc r12d
    jmp .rec_args
.done:
    FLEAVE
.nil:
    ret

; static void eff_stmts(CStmt **ss, int n)        rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC eff_stmts
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_ASSIGN
    jne .not_assign
    mov rdi, [r14 + CStmt.target]
    call eff_write
.not_assign:
    mov rdi, [r14 + CStmt.e]
    call eff_expr
    mov rdi, [r14 + CStmt.target]
    call eff_expr
    mov rdi, [r14 + CStmt.msg]
    call eff_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call eff_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call eff_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call eff_stmts
    inc r13d
    jmp .loop
.done:
    FLEAVE

; static bool overrides(Func *g, Func *base)      rdi = g, rsi = base
;   Is `base` g or something g overrides?
FUNC overrides
.loop:
    test rdi, rdi
    jz .no
    cmp rdi, rsi
    je .yes
    mov rdi, [rdi + Func.overridden]
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool eff_flow(Func *from, Func *to, Loc loc)
;   rdi = from, rsi = to, rdx:rcx = loc
;   from takes over the effects of to that it does not have yet; true if there were any.
;   rbx = from, r12 = to, r13:r14d = loc, r15d = from's effects before; [rsp] = what is added
FUNC eff_flow
    FENTER 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov r15d, [rbx + Func.effects]
    mov eax, r15d
    not eax
    and eax, [r12 + Func.effects]   ; add = to->effects & ~from->effects
    jz .no
    cmp r12, rbx
    je .no
    mov [rsp], eax
    test r15d, r15d
    jnz .merge
    mov [rbx + Func.eff_loc], r13
    mov [rbx + Func.eff_loc + 8], r14d
    cmp byte [r12 + Func.is_task], 0
    je .not_task
    STR rsi, "a parallel task"
    jmp .named
.not_task:
    cmp byte [r12 + Func.is_lambda], 0
    je .plain
    STR rsi, "a lambda"
    jmp .named
.plain:
    STR rdi, "`%s`"
    mov rsi, [r12 + Func.name]
    xor eax, eax
    call xfmt
    mov rsi, rax
.named:
    STR rdi, "calls %s, which %s"
    mov rdx, [r12 + Func.eff_what]
    xor eax, eax
    call xfmt
    mov [rbx + Func.eff_what], rax
.merge:
    mov eax, [rsp]
    or [rbx + Func.effects], eax
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    FLEAVE

; static void compute_effects(void)
;   First every function's own effects and the calls it makes, then the effects passed
;   along the calls until nothing changes. A virtual call, a call through an interface
;   and a call of a function value reach every function that could be the target.
;   r12d = loop index, r13d = changed, r14d = k, r15 = g, rbx = the edge
FUNC compute_effects
    FENTER 0
    xor r12d, r12d
.pass1:                             ; every function, then the global initialiser
    cmp r12d, [all_funcs + VEC_len]
    jg .fix
    jne .from_vec
    mov rbx, [init_func]
    jmp .have
.from_vec:
    mov rax, [all_funcs + VEC_data]
    mov rbx, [rax + r12*8]
.have:
    test rbx, rbx
    jz .pass1_next
    cmp dword [rbx + Func.state], 2
    jne .pass1_next
    mov [cur], rbx
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    call eff_stmts
.pass1_next:
    inc r12d
    jmp .pass1
.fix:
    xor r13d, r13d
    xor r12d, r12d
.edge_loop:
    cmp r12d, [edges + VEC_len]
    jge .edges_done
    movsxd rax, r12d
    imul rax, rax, Edge_size
    add rax, [edges + VEC_data]
    mov rbx, rax
    cmp dword [rbx + Edge.kind], 0
    jne .indirect
    mov rdi, [rbx + Edge.from]
    mov rsi, [rbx + Edge.to]
    LOCLD rdx, ecx, rbx + Edge.loc
    call eff_flow
    movzx eax, al
    or r13d, eax
    jmp .edge_next
.indirect:
    xor r14d, r14d
.func_loop:
    cmp r14d, [all_funcs + VEC_len]
    jge .edge_next
    mov rax, [all_funcs + VEC_data]
    mov r15, [rax + r14*8]
    cmp dword [r15 + Func.state], 2
    jne .func_next
    cmp dword [r15 + Func.effects], 0
    je .func_next
    mov eax, [rbx + Edge.kind]
    cmp eax, 1
    je .by_virtual
    cmp eax, 2
    je .by_name
    cmp byte [r15 + Func.address_taken], 0      ; by function type
    je .func_next
    mov rax, [rbx + Edge.ftype]
    cmp [r15 + Func.ftype], rax
    jne .func_next
    jmp .hit
.by_virtual:
    mov rdi, r15
    mov rsi, [rbx + Edge.to]
    call overrides
    test al, al
    jz .func_next
    jmp .hit
.by_name:
    cmp byte [r15 + Func.is_method], 0
    je .func_next
    mov rax, [r15 + Func.decl]
    test rax, rax
    jz .func_next
    mov rax, [rax + FuncDecl.name]
    cmp rax, [rbx + Edge.name]
    jne .func_next
.hit:
    mov rdi, [rbx + Edge.from]
    mov rsi, r15
    LOCLD rdx, ecx, rbx + Edge.loc
    call eff_flow
    movzx eax, al
    or r13d, eax
.func_next:
    inc r14d
    jmp .func_loop
.edge_next:
    inc r12d
    jmp .edge_loop
.edges_done:
    test r13d, r13d
    jnz .fix
    FLEAVE

; ---------------------------------------------------------------------------
; How tasks use outer variables
; ---------------------------------------------------------------------------

; static bool is_dvar(CVar *v)               rdi = v
;   Does v hold a different value in every pass of the loop being analysed?
FUNC is_dvar
    mov rax, [reg]
    mov ecx, [rax + Region.ndvars]
    xor edx, edx
.loop:
    cmp edx, ecx
    jge .no
    cmp [rax + Region.dvars + rdx*8], rdi
    je .yes
    inc edx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool core_same(CExpr *a, CExpr *b)       rdi = a, rsi = b
;   The same number, variable or sum/difference/product of those?
FUNC core_same
    test rdi, rdi
    jz .null
    test rsi, rsi
    jz .null
    mov eax, [rdi + CExpr.kind]
    cmp eax, [rsi + CExpr.kind]
    jne .no
    cmp eax, CE_INT
    je .int
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_BINOP
    je .binop
.no:
    xor eax, eax
    ret
.null:                              ; both NULL
    cmp rdi, rsi
    sete al
    movzx eax, al
    ret
.int:
    mov rax, [rdi + CExpr.ival]
    cmp rax, [rsi + CExpr.ival]
    sete al
    movzx eax, al
    ret
.var:
    mov rax, [rdi + CExpr.var]
    cmp rax, [rsi + CExpr.var]
    sete al
    movzx eax, al
    ret
.binop:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx + CExpr.op]
    cmp eax, [r12 + CExpr.op]
    jne .binop_no
    mov rdi, [rbx + CExpr.a]
    mov rsi, [r12 + CExpr.a]
    call core_same
    test al, al
    jz .binop_no
    mov rdi, [rbx + CExpr.b]
    mov rsi, [r12 + CExpr.b]
    call core_same
    jmp .binop_out
.binop_no:
    xor eax, eax
.binop_out:
    pop r13
    pop r12
    pop rbx
    ret

; static bool is_invariant(CExpr *e)         rdi = e
;   Is e the same in every pass and free of effects? Only then can it be the width of a
;   stripe: a number, a variable the task captured, or sums, differences and products.
FUNC is_invariant
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_INT
    je .yes
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_BINOP
    je .binop
.no:
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret
.var:                               ; a capture of the task (checked again once writes are known)
    mov rcx, [rdi + CExpr.var]
    mov rax, [reg]
    movsxd rdx, dword [cur_task]
    mov rax, [rax + Region.tasks]
    mov rax, [rax + rdx*8]
    mov rsi, [rax + Func.captures]
    mov edx, [rax + Func.ncaptures]
    xor eax, eax
.cap:
    cmp eax, edx
    jge .no
    cmp [rsi + rax*8], rcx
    je .yes
    inc eax
    jmp .cap
.binop:
    mov eax, [rdi + CExpr.op]
    cmp eax, OP_ADD
    je .both
    cmp eax, OP_SUB
    je .both
    cmp eax, OP_MUL
    jne .no
.both:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov rdi, [rbx + CExpr.a]
    call is_invariant
    test al, al
    jz .both_out
    mov rdi, [rbx + CExpr.b]
    call is_invariant
.both_out:
    pop r13
    pop r12
    pop rbx
    ret

; static bool mul_of_dvar(CExpr *m, CVar **d, CExpr **w)     rdi = m, rsi = d, rdx = w
;   Is m `i * width` or `width * i`, with i a variable that differs between passes and
;   the width the same in every pass? Gives i in *d and the width in *w.
;   rbx = m, r12 = d, r13 = w
FUNC mul_of_dvar
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp dword [rbx + CExpr.kind], CE_BINOP
    jne .no
    cmp dword [rbx + CExpr.op], OP_MUL
    jne .no
    mov rax, [rbx + CExpr.a]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .second
    mov rdi, [rax + CExpr.var]
    call is_dvar
    test al, al
    jz .second
    mov rdi, [rbx + CExpr.b]
    call is_invariant
    test al, al
    jz .second
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.var]
    mov [r12], rax
    mov rax, [rbx + CExpr.b]
    mov [r13], rax
    jmp .yes
.second:
    mov rax, [rbx + CExpr.b]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .no
    mov rdi, [rax + CExpr.var]
    call is_dvar
    test al, al
    jz .no
    mov rdi, [rbx + CExpr.a]
    call is_invariant
    test al, al
    jz .no
    mov rax, [rbx + CExpr.b]
    mov rax, [rax + CExpr.var]
    mov [r12], rax
    mov rax, [rbx + CExpr.a]
    mov [r13], rax
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    FLEAVE

; static void own_index(CExpr *ix, Access *a)       rdi = ix, rsi = a
;   Is the index this pass's own: `i`, `i * w + k` or `k + i * w`? Then a->own is i and
;   a->width the width (NULL for `i` alone).
;   rbx = ix, r12 = a, r13 = the index expression
FUNC own_index
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    cmp dword [rbx + CExpr.index2], 0
    jne .done                       ; counted from the end
    mov r13, [rbx + CExpr.b]
    cmp dword [r13 + CExpr.kind], CE_VAR
    jne .sum
    mov rdi, [r13 + CExpr.var]
    call is_dvar
    test al, al
    jz .sum
    mov rax, [r13 + CExpr.var]
    mov [r12 + Access.own], rax
    jmp .done
.sum:
    cmp dword [r13 + CExpr.kind], CE_BINOP
    jne .done
    cmp dword [r13 + CExpr.op], OP_ADD
    jne .done
    mov rdi, [r13 + CExpr.a]
    lea rsi, [r12 + Access.own]
    lea rdx, [r12 + Access.width]
    call mul_of_dvar
    test al, al
    jnz .done
    mov rdi, [r13 + CExpr.b]
    lea rsi, [r12 + Access.own]
    lea rdx, [r12 + Access.width]
    call mul_of_dvar
.done:
    FLEAVE

; static bool is_static_step(CExpr *s)         rdi = s
;   A step into a part of the variable that is fixed: a field of a struct, a tuple
;   part, the value of an optional, a case's field.
FUNC is_static_step
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_TUPLE_GET
    je .yes
    cmp eax, CE_OPT_GET
    je .yes
    cmp eax, CE_ENUM_GET
    je .yes
    xor eax, eax
    ret
.field:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    setne al
    movzx eax, al
    ret
.yes:
    mov eax, 1
    ret

; static bool is_path_kind(CExpr *e)          rdi = e
FUNC is_path_kind
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_VAR
    je .yes
    cmp eax, CE_FIELD
    je .yes
    cmp eax, CE_TUPLE_GET
    je .yes
    cmp eax, CE_INDEX
    je .yes
    cmp eax, CE_OPT_GET
    je .yes
    cmp eax, CE_MAP_GET
    je .yes
    cmp eax, CE_ENUM_GET
    je .yes
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret

; static void an_path(CExpr *p, int kind)        rdi = p, esi = kind
;   p is a place (a variable with fields, indexes, ... after it) that a task uses: kind 0
;   reads it, 1 changes it, 2 asks its length. If the variable is one the task reaches in
;   place, an Access is recorded.
;   rbx = p, r12d = kind, r13 = q (the variable at the bottom), r14d = n (steps found)
;   [rsp + A_] = the Access, [rsp + CHAIN] = the steps from the outside inward
%define AN_A        0
%define AN_CHAIN    Access_size
FUNC an_path
    FENTER Access_size + MAXSTEPS*8
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdi
    xor r14d, r14d
.chain:
    cmp r14d, MAXSTEPS
    jge .chain_done
    mov eax, [r13 + CExpr.kind]
    cmp eax, CE_FIELD
    je .link
    cmp eax, CE_TUPLE_GET
    je .link
    cmp eax, CE_INDEX
    je .link
    cmp eax, CE_OPT_GET
    je .link
    cmp eax, CE_MAP_GET
    je .link
    cmp eax, CE_ENUM_GET
    jne .chain_done
.link:
    movsxd rax, r14d
    mov [rsp + AN_CHAIN + rax*8], r13
    inc r14d
    mov r13, [r13 + CExpr.a]
    jmp .chain
.chain_done:
    xor r15d, r15d                  ; the indexes and keys are uses of their own
.idx:
    cmp r15d, r14d
    jge .idx_done
    mov rax, [rsp + AN_CHAIN + r15*8]
    cmp dword [rax + CExpr.kind], CE_INDEX
    je .idx_use
    cmp dword [rax + CExpr.kind], CE_MAP_GET
    jne .idx_next
.idx_use:
    mov rdi, [rax + CExpr.b]
    call an_expr
.idx_next:
    inc r15d
    jmp .idx
.idx_done:
    cmp dword [r13 + CExpr.kind], CE_VAR
    je .is_var
    mov rdi, r13
    call an_expr
    jmp .done
.is_var:
    mov rcx, [r13 + CExpr.var]      ; ci = the capture of the task that is this variable
    mov rax, [reg]
    movsxd rdx, dword [cur_task]
    mov rax, [rax + Region.tasks]
    mov rax, [rax + rdx*8]          ; t = reg->tasks[cur_task]
    mov rsi, [rax + Func.captures]
    mov edx, [rax + Func.ncaptures]
    mov r8d, -1
    xor eax, eax
.ci:
    cmp eax, edx
    jge .ci_done
    cmp [rsi + rax*8], rcx
    jne .ci_next
    cmp byte [rcx + CVar.is_ref], 0
    je .ci_next
    mov r8d, eax
.ci_next:
    inc eax
    jmp .ci
.ci_done:
    test r8d, r8d
    js .done
    mov rax, [reg]
    movsxd rdx, dword [cur_task]
    mov rax, [rax + Region.closures]
    mov rax, [rax + rdx*8]          ; clo = reg->closures[cur_task]
    mov rax, [rax + CExpr.args]
    movsxd r8, r8d
    mov rax, [rax + r8*8]           ; clo->args[ci]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .done
    mov r15, [rax + CExpr.var]      ; the outer variable
    mov r8, [r13 + CExpr.var]       ; the task's own handle on it
    lea rdi, [rsp + AN_A]           ; Access a = {0}
    xor eax, eax
    mov ecx, Access_size / 8
    rep stosq
    mov [rsp + Access.inner], r8
    mov [rsp + Access.outer], r15
    mov eax, [cur_task]
    mov [rsp + Access.task], eax
    mov [rsp + Access.kind], r12d
    mov rax, [rbx + CExpr.loc]
    mov [rsp + Access.loc], rax
    mov eax, [rbx + CExpr.loc + 8]
    mov [rsp + Access.loc + 8], eax
    mov r15d, r14d                  ; the steps, from the variable outward
.steps:
    dec r15d
    js .steps_done
    mov rax, [rsp + AN_CHAIN + r15*8]
    cmp dword [rax + CExpr.kind], CE_FIELD
    jne .step_add
    mov rcx, [rax + CExpr.a]
    mov rcx, [rcx + CExpr.type]
    cmp dword [rcx + Type.kind], TY_CLASS
    jne .step_add
    mov dword [rsp + Access.kind], 0        ; from here on it is another object
    jmp .steps_done
.step_add:
    movsxd rcx, dword [rsp + Access.nsteps]
    mov [rsp + Access.steps + rcx*8], rax
    inc dword [rsp + Access.nsteps]
    jmp .steps
.steps_done:
.static:
    mov eax, [rsp + Access.nstatic]
    cmp eax, [rsp + Access.nsteps]
    jge .static_done
    mov rdi, [rsp + Access.steps + rax*8]
    call is_static_step
    test al, al
    jz .static_done
    inc dword [rsp + Access.nstatic]
    jmp .static
.static_done:
    mov rax, [reg]
    cmp byte [rax + Region.is_loop], 0
    je .no_own
    mov eax, [rsp + Access.nstatic]
    cmp eax, [rsp + Access.nsteps]
    jge .no_own
    mov rdi, [rsp + Access.steps + rax*8]
    cmp dword [rdi + CExpr.kind], CE_INDEX
    jne .no_own
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .no_own
    lea rsi, [rsp + AN_A]
    call own_index
.no_own:
    cmp dword [rsp + Access.kind], 1
    jne .record
    mov rax, [rsp + Access.inner]
    mov byte [rax + CVar.par_written], 1
.record:
    lea rdi, [accs]
    lea rsi, [rsp + AN_A]
    mov edx, Access_size
    call vec_push_n
.done:
    FLEAVE

; static void an_expr(CExpr *e)               rdi = e
;   Finds the uses of outer variables in an expression. rbx = e, r12d = i, r13 = argument
FUNC an_expr
    test rdi, rdi
    jz .nil
    FENTER 0
    mov rbx, rdi
    call is_path_kind
    test al, al
    jz .not_path
    mov rdi, rbx
    xor esi, esi
    call an_path
    jmp .done
.not_path:
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INTR
    je .intr
    JCALL eax, .call
    cmp eax, CE_CLOSURE
    je .closure
    cmp eax, CE_BLOCK
    je .block
    jmp .plain
.intr:
    xor r12d, r12d
.intr_loop:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov r13, [rax + r12*8]
    test r12d, r12d
    jnz .intr_other
    mov edi, [rbx + CExpr.op]
    call intr_writes
    test al, al
    jz .intr_len
    mov rdi, r13
    mov esi, 1
    call an_path
    jmp .intr_next
.intr_len:
    cmp dword [rbx + CExpr.op], I_LEN
    jne .intr_other
    mov rdi, r13
    call is_path_kind
    test al, al
    jz .intr_other
    mov rdi, r13
    mov esi, 2
    call an_path
    jmp .intr_next
.intr_other:
    mov rdi, r13
    call an_expr
.intr_next:
    inc r12d
    jmp .intr_loop
.call:
    mov rdi, [rbx + CExpr.a]
    call an_expr
    xor r12d, r12d
.call_loop:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov r13, [rax + r12*8]
    mov rdi, rbx
    mov esi, r12d
    call call_writes_arg
    test al, al
    jz .call_other
    mov rdi, r13
    call is_path_kind
    test al, al
    jz .call_other
    mov rdi, r13
    mov esi, 1
    call an_path
    jmp .call_next
.call_other:
    mov rdi, r13
    call an_expr
.call_next:
    inc r12d
    jmp .call_loop
.closure:                           ; a task started inside this one: what it changes, this one changes
    xor r12d, r12d
.clo_loop:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov r13, [rax + r12*8]
    mov rcx, [rbx + CExpr.refs]
    test rcx, rcx
    jz .clo_other
    cmp byte [rcx + r12], 0
    je .clo_other
    cmp dword [r13 + CExpr.kind], CE_VAR
    jne .clo_other
    mov rax, [rbx + CExpr.fn]
    mov rax, [rax + Func.captures]
    mov rax, [rax + r12*8]
    xor esi, esi
    cmp byte [rax + CVar.par_written], 0
    setne sil
    mov rdi, r13
    call an_path
    jmp .clo_next
.clo_other:
    mov rdi, r13
    call an_expr
.clo_next:
    inc r12d
    jmp .clo_loop
.block:
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call an_stmts
    mov rdi, [rbx + CExpr.a]
    call an_expr
    jmp .done
.plain:
    mov rdi, [rbx + CExpr.a]
    call an_expr
    mov rdi, [rbx + CExpr.b]
    call an_expr
    mov rdi, [rbx + CExpr.c]
    call an_expr
    xor r12d, r12d
.plain_args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call an_expr
    inc r12d
    jmp .plain_args
.done:
    FLEAVE
.nil:
    ret

; static void an_stmts(CStmt **ss, int n)        rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC an_stmts
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_ASSIGN
    jne .rest
    mov rdi, [r14 + CStmt.target]
    call is_path_kind
    test al, al
    jz .target_expr
    mov rdi, [r14 + CStmt.target]
    mov esi, 1
    call an_path
    jmp .rest
.target_expr:
    mov rdi, [r14 + CStmt.target]
    call an_expr
.rest:
    mov rdi, [r14 + CStmt.e]
    call an_expr
    mov rdi, [r14 + CStmt.msg]
    call an_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call an_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call an_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call an_stmts
    inc r13d
    jmp .loop
.done:
    FLEAVE

; static bool diverge(Access *a, Access *b)        rdi = a, rsi = b
;   Two uses that go into different fields of the variable cannot meet.
FUNC diverge
    mov ecx, [rdi + Access.nstatic]
    mov eax, [rsi + Access.nstatic]
    cmp ecx, eax
    cmovg ecx, eax                  ; n = the smaller
    xor edx, edx
.loop:
    cmp edx, ecx
    jge .no
    mov r8, [rdi + Access.steps + rdx*8]
    mov r9, [rsi + Access.steps + rdx*8]
    mov eax, [r8 + CExpr.kind]
    cmp eax, [r9 + CExpr.kind]
    jne .no
    cmp eax, CE_FIELD
    je .index
    cmp eax, CE_TUPLE_GET
    je .index
    cmp eax, CE_ENUM_GET
    jne .next
.index:
    mov eax, [r8 + CExpr.index]
    cmp eax, [r9 + CExpr.index]
    jne .yes
.next:
    inc edx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool same_own(Access *a, Access *b)       rdi = a, rsi = b
;   Both go to the element at this pass's own position, in the same part of the variable.
FUNC same_own
    mov rax, [rdi + Access.own]
    test rax, rax
    jz .no
    cmp rax, [rsi + Access.own]
    jne .no
    mov eax, [rdi + Access.nstatic]
    cmp eax, [rsi + Access.nstatic]
    jne .no
    mov rax, rdi
    mov rdi, [rax + Access.width]
    mov rsi, [rsi + Access.width]
    jmp core_same
.no:
    xor eax, eax
    ret

; static bool width_ok(CExpr *w)             rdi = w
;   May w be the width of a stripe: no variable that a task changes?
FUNC width_ok
    test rdi, rdi
    jz .yes
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_INT
    je .yes
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_BINOP
    je .binop
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret
.var:
    mov rax, [rdi + CExpr.var]
    cmp byte [rax + CVar.is_ref], 0
    je .yes
    cmp byte [rax + CVar.par_written], 0
    sete al
    movzx eax, al
    ret
.binop:
    push rbx
    mov rbx, rdi
    mov rdi, [rbx + CExpr.a]
    call width_ok
    test al, al
    jz .binop_out
    mov rdi, [rbx + CExpr.b]
    call width_ok
.binop_out:
    pop rbx
    ret

; static CExpr *outer_place(Access *a, CExpr *root)     rdi = a, rsi = root
;   The place the access goes to, as written out here: root with the fixed steps after it.
;   rbx = a, r12 = the place so far, r13d = i
FUNC outer_place
    FENTER 0
    mov rbx, rdi
    mov rdi, rsi
    call ce_copy
    mov r12, rax
    xor r13d, r13d
.loop:
    cmp r13d, [rbx + Access.nstatic]
    jge .done
    mov rdi, [rbx + Access.steps + r13*8]
    call ce_copy
    mov [rax + CExpr.a], r12
    mov r12, rax
    inc r13d
    jmp .loop
.done:
    mov rax, r12
    FLEAVE

; static void analyze_region(Region *r)           rdi = r
;   Looks at every use the tasks of a region make of the outer variables and reports the
;   first pair that could collide. A loop that passes the checks gets its lists made
;   private before the tasks start.
;   rbx = r, r12d = i, r13 = w (a use that changes), r14d = k, r15 = a (the other use)
;   [rsp] = error_count on entry, [rsp+4] = a flag, [rsp+8] = VEC(Access *) done
%define AR_NERR     0
%define AR_FLAG     4
%define AR_DONE     8
FUNC analyze_region
    FENTER 32
    mov rbx, rdi
    mov [reg], rdi
    mov dword [accs + VEC_len], 0
    xor r12d, r12d
.tasks:
    cmp r12d, [rbx + Region.ntasks]
    jge .tasks_done
    mov [cur_task], r12d
    mov rax, [rbx + Region.tasks]
    mov rax, [rax + r12*8]
    mov rdi, [rax + Func.body]
    mov esi, [rax + Func.nbody]
    call an_stmts
    inc r12d
    jmp .tasks
.tasks_done:
    mov eax, [error_count]
    mov [rsp + AR_NERR], eax
    cmp byte [rbx + Region.is_loop], 0
    je .block

    ; ---- a loop: every change must go to the pass's own element
    xor r12d, r12d
.own_loop:
    cmp r12d, [accs + VEC_len]
    jge .own_done
    movsxd r13, r12d
    imul r13, r13, Access_size
    add r13, [accs + VEC_data]
    cmp dword [r13 + Access.kind], 1
    jne .own_next
    cmp qword [r13 + Access.own], 0
    je .own_bad
    mov rdi, [r13 + Access.width]
    call width_ok
    test al, al
    jnz .own_next
.own_bad:
    mov rax, [r13 + Access.outer]
    mov rcx, [rax + CVar.name]
    mov r8, rcx
    LOCLD rdi, esi, r13 + Access.loc
    cmp dword [r13 + Access.nsteps], 0
    jne .own_part
    STR rdx, {"every pass of this parallel loop would change `%s`", 10, "note: the passes run at the same time, so they cannot share a variable that changes", 10, "help: give each pass its own variable inside the loop, or combine results with `reduce (%s: ...)`"}
    xor eax, eax
    call error_at
    mov rax, [r13 + Access.outer]   ; note_at(w->outer->loc, "... declared outside the loop, here", name)
    mov rcx, [rax + CVar.name]
    LOCLD rdi, esi, rax + CVar.loc
    STR rdx, "`%s` is declared outside the loop, here"
    xor eax, eax
    call note_at
    jmp .return
.own_part:
    mov eax, [r13 + Access.nstatic]
    cmp eax, [r13 + Access.nsteps]
    jge .own_same_part
    mov rax, [r13 + Access.steps + rax*8]
    cmp dword [rax + CExpr.kind], CE_MAP_GET
    jne .own_same_part
    STR rdx, {"two passes of this parallel loop could change the map `%s` at the same time", 10, "help: build a list by position instead, or keep the map in a `Mutex`"}
    jmp .report
.own_same_part:
    STR rdx, {"two passes of this parallel loop could change the same part of `%s`", 10, "note: a pass may change only the element at its own position, as in `%s[i]` with `for i, x in ...`"}
.report:
    xor eax, eax
    call error_at
    jmp .return
.own_next:
    inc r12d
    jmp .own_loop
.own_done:

    ; ---- ... and nothing may look at what other passes may be changing
    xor r12d, r12d
.w_loop:
    cmp r12d, [accs + VEC_len]
    jge .w_done
    movsxd r13, r12d
    imul r13, r13, Access_size
    add r13, [accs + VEC_data]
    cmp dword [r13 + Access.kind], 1
    jne .w_next
    xor r14d, r14d
.a_loop:
    cmp r14d, [accs + VEC_len]
    jge .w_next
    movsxd r15, r14d
    imul r15, r15, Access_size
    add r15, [accs + VEC_data]
    mov rax, [r15 + Access.outer]
    cmp rax, [r13 + Access.outer]
    jne .a_next
    mov rdi, r15
    mov rsi, r13
    call diverge
    test al, al
    jnz .a_next
    cmp dword [r15 + Access.kind], 2        ; the length does not change
    jne .a_check
    mov eax, [r15 + Access.nsteps]
    cmp eax, [r15 + Access.nstatic]
    jne .a_check
    cmp eax, [r13 + Access.nstatic]
    jle .a_next
.a_check:
    mov rdi, r15
    mov rsi, r13
    call same_own
    test al, al
    jnz .a_next
    mov rax, [r15 + Access.outer]
    mov rcx, [rax + CVar.name]
    LOCLD rdi, esi, r15 + Access.loc
    cmp dword [r15 + Access.kind], 1
    jne .a_use
    STR rdx, {"two passes of this parallel loop could change the same part of `%s`", 10, "note: it is reached here by a different index than in the other place"}
    jmp .a_report
.a_use:
    STR rdx, {"this uses `%s` while other passes of the parallel loop are changing it", 10, "note: a pass may only use the element at its own position"}
.a_report:
    xor eax, eax
    call error_at
    mov rax, [r15 + Access.outer]   ; note_at(w->loc, "`%s` is changed here", a->outer->name)
    mov rcx, [rax + CVar.name]
    LOCLD rdi, esi, r13 + Access.loc
    STR rdx, "`%s` is changed here"
    xor eax, eax
    call note_at
    jmp .return
.a_next:
    inc r14d
    jmp .a_loop
.w_next:
    inc r12d
    jmp .w_loop
.w_done:
    jmp .after

    ; ---- a block: what one statement changes, no other may use
.block:
    xor r12d, r12d
.b_w:
    cmp r12d, [accs + VEC_len]
    jge .return
    movsxd r13, r12d
    imul r13, r13, Access_size
    add r13, [accs + VEC_data]
    cmp dword [r13 + Access.kind], 1
    jne .b_w_next
    xor r14d, r14d
.b_a:
    cmp r14d, [accs + VEC_len]
    jge .b_w_next
    movsxd r15, r14d
    imul r15, r15, Access_size
    add r15, [accs + VEC_data]
    mov rax, [r15 + Access.outer]
    cmp rax, [r13 + Access.outer]
    jne .b_a_next
    mov eax, [r15 + Access.task]
    cmp eax, [r13 + Access.task]
    je .b_a_next
    mov rdi, r15
    mov rsi, r13
    call diverge
    test al, al
    jnz .b_a_next
    cmp dword [r15 + Access.kind], 1
    jne .b_report
    cmp r14d, r12d
    jl .b_a_next                    ; reported from the other side
.b_report:
    mov rax, [r15 + Access.outer]
    mov rcx, [rax + CVar.name]
    STR r8, "used"
    cmp dword [r15 + Access.kind], 1
    jne .b_say
    STR r8, "changed"
.b_say:
    LOCLD rdi, esi, r15 + Access.loc
    STR rdx, {"`%s` is changed by one statement of this `parallel` block and %s by another", 10, "note: the statements run at the same time, so they must use different variables"}
    xor eax, eax
    call error_at
    mov rax, [r15 + Access.outer]   ; note_at(w->loc, "`%s` is changed here", a->outer->name)
    mov rcx, [rax + CVar.name]
    LOCLD rdi, esi, r13 + Access.loc
    STR rdx, "`%s` is changed here"
    xor eax, eax
    call note_at
    jmp .return
.b_a_next:
    inc r14d
    jmp .b_a
.b_w_next:
    inc r12d
    jmp .b_w

    ; ---- the lists whose elements the passes change get private storage before the
    ; ---- passes start, and the passes then change them in place without asking whether
    ; ---- they are shared
.after:
    mov eax, [error_count]
    cmp eax, [rsp + AR_NERR]
    jne .return
    mov qword [rsp + AR_DONE + VEC_data], 0
    mov qword [rsp + AR_DONE + VEC_len], 0      ; len and cap
    xor r12d, r12d
.p_loop:
    cmp r12d, [accs + VEC_len]
    jge .return
    movsxd r13, r12d
    imul r13, r13, Access_size
    add r13, [accs + VEC_data]      ; a
    cmp qword [r13 + Access.own], 0
    je .p_next
    mov dword [rsp + AR_FLAG], 0    ; written: some change goes to the same own element
    xor r14d, r14d
.p_written:
    cmp r14d, [accs + VEC_len]
    jge .p_written_done
    movsxd r15, r14d
    imul r15, r15, Access_size
    add r15, [accs + VEC_data]
    cmp dword [r15 + Access.kind], 1
    jne .p_written_next
    mov rax, [r15 + Access.outer]
    cmp rax, [r13 + Access.outer]
    jne .p_written_next
    mov rdi, r13
    mov rsi, r15
    call same_own
    test al, al
    jz .p_written_next
    mov dword [rsp + AR_FLAG], 1
.p_written_next:
    inc r14d
    jmp .p_written
.p_written_done:
    cmp dword [rsp + AR_FLAG], 0
    je .p_next
    mov eax, [r13 + Access.nstatic]
    mov r14, [r13 + Access.steps + rax*8]       ; ix
    cmp qword [r13 + Access.width], 0
    je .p_no_width
    mov byte [r14 + CExpr.par_check], 1
    mov rax, [r13 + Access.width]
    mov [r14 + CExpr.c], rax
    mov rax, [r13 + Access.own]
    mov [r14 + CExpr.var], rax
.p_no_width:
    cmp dword [r13 + Access.kind], 1
    jne .p_next
    mov byte [r14 + CExpr.no_cow], 1
    mov dword [rsp + AR_FLAG], 0    ; seen
    xor r15d, r15d
.p_seen:
    cmp r15d, [rsp + AR_DONE + VEC_len]
    jge .p_seen_done
    mov rax, [rsp + AR_DONE + VEC_data]
    mov rdi, [rax + r15*8]
    mov rax, [rdi + Access.outer]
    cmp rax, [r13 + Access.outer]
    jne .p_seen_next
    mov eax, [rdi + Access.nstatic]
    cmp eax, [r13 + Access.nstatic]
    jne .p_seen_next
    mov rsi, r13
    call diverge
    test al, al
    jnz .p_seen_next
    mov dword [rsp + AR_FLAG], 1
.p_seen_next:
    inc r15d
    jmp .p_seen
.p_seen_done:
    cmp dword [rsp + AR_FLAG], 0
    jne .p_next
    lea rdi, [rsp + AR_DONE]
    mov rsi, r13
    call vec_push8
    movsxd rax, dword [r13 + Access.task]       ; root = the argument the task's capture was made from
    mov rcx, [rbx + Region.closures]
    mov r14, [rcx + rax*8]          ; clo
    xor eax, eax                    ; root
    xor ecx, ecx
    mov rsi, [r14 + CExpr.fn]
    mov rsi, [rsi + Func.captures]
    mov rdx, [r14 + CExpr.args]
.p_root:
    cmp ecx, [r14 + CExpr.nargs]
    jge .p_root_done
    mov rdi, [rsi + rcx*8]
    cmp rdi, [r13 + Access.inner]
    jne .p_root_next
    mov rax, [rdx + rcx*8]
.p_root_next:
    inc ecx
    jmp .p_root
.p_root_done:
    test rax, rax
    jz .p_next
    mov rdi, r13
    mov rsi, rax
    call outer_place
    mov r9, rax                     ; u = cs_expr(ce_intr(I_LIST_UNIQUE, t_void, r->loc, 1, place))
    mov edi, I_LIST_UNIQUE
    mov rsi, [t_void]
    LOCLD rdx, ecx, rbx + Region.loc
    mov r8d, 1
    xor eax, eax
    call ce_intr
    mov rdi, rax
    call cs_expr
    mov r14, rax                    ; u
    mov r15, [rbx + Region.prep]    ; the prep block gets one more statement
    movsxd rdi, dword [r15 + CStmt.nbody]
    inc rdi
    shl rdi, 3
    call xalloc
    mov r13, rax                    ; the new body
    mov rdi, rax
    mov rsi, [r15 + CStmt.body]
    movsxd rdx, dword [r15 + CStmt.nbody]
    shl rdx, 3
    ccall memcpy
    movsxd rax, dword [r15 + CStmt.nbody]
    mov [r13 + rax*8], r14
    inc dword [r15 + CStmt.nbody]
    mov [r15 + CStmt.body], r13
.p_next:
    inc r12d
    jmp .p_loop
.return:
    FLEAVE

; ---------------------------------------------------------------------------
; Contracts change nothing
;
; The prover drops a contract's test when it can prove the condition. That is only right
; if working the condition out has no effect of its own, so a contract may not change a
; variable or an object, print, or call anything that does.
; ---------------------------------------------------------------------------

; void note_contract_cond(CExpr *c, const char *what)      rdi = c, rsi = what
;   Remembers a condition to be tested once the effects of all functions are known.
FUNC note_contract_cond
    sub rsp, 24                     ; a Cond at [rsp]
    mov [rsp + Cond.c], rdi
    mov [rsp + Cond.what], rsi
    lea rdi, [conds]
    mov rsi, rsp
    mov edx, Cond_size
    call vec_push_n
    add rsp, 24
    ret

; static void cond_fail(Loc loc, const char *why)          rdi:rsi = loc, rdx = why
;   Reports the first problem of the condition (and only that one).
FUNC cond_fail
    cmp byte [cond_bad], 0
    jne .ret
    mov byte [cond_bad], 1
    mov rcx, rdx
    mov r8, [cond_kind]
    STR rdx, {"a contract must not change anything, but this %s", 10, "note: the compiler leaves a proved `%s` out of the program, so its condition must have no effect"}
    xor eax, eax
    sub rsp, 8
    call error_at
    add rsp, 8
.ret:
    ret

; static void cond_locals_expr(CExpr *e)              rdi = e
;   Collects the variables that statement blocks inside the condition declare.
;   rbx = e, r12d = i
FUNC cond_locals_expr
    test rdi, rdi
    jz .nil
    FENTER 0
    mov rbx, rdi
    cmp dword [rbx + CExpr.kind], CE_BLOCK
    jne .not_block
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call cond_locals_in
.not_block:
    mov rdi, [rbx + CExpr.a]
    call cond_locals_expr
    mov rdi, [rbx + CExpr.b]
    call cond_locals_expr
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call cond_locals_expr
    inc r12d
    jmp .args
.done:
    FLEAVE
.nil:
    ret

; static void cond_locals_in(CStmt **ss, int n)       rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC cond_locals_in
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_LET
    jne .not_let
    lea rdi, [cond_locals]
    mov rsi, [r14 + CStmt.var]
    call vec_push8
.not_let:
    mov rdi, [r14 + CStmt.e]
    call cond_locals_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call cond_locals_in
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call cond_locals_in
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call cond_locals_in
    inc r13d
    jmp .loop
.done:
    FLEAVE

; static bool cond_own_place(CExpr *p)                rdi = p
;   A place that the condition made for itself may be changed; anything else may not.
FUNC cond_own_place
.loop:
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .step
    cmp eax, CE_MAP_GET
    je .step
    cmp eax, CE_TUPLE_GET
    je .step
    cmp eax, CE_OPT_GET
    je .step
    mov eax, 1                      ; a temporary value
    ret
.field:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    je .no
.step:
    mov rdi, [rdi + CExpr.a]
    jmp .loop
.var:
    mov rsi, [rdi + CExpr.var]
    mov rcx, [cond_locals + VEC_data]
    mov edx, [cond_locals + VEC_len]
    xor eax, eax
.find:
    cmp eax, edx
    jge .no
    cmp [rcx + rax*8], rsi
    je .yes
    inc eax
    jmp .find
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static void cond_expr(CExpr *e)                     rdi = e
;   rbx = e, r12d = i / k, r13d = eff, r14 = what, r15 = who; [rsp] = g
FUNC cond_expr
    test rdi, rdi
    jz .nil
    cmp byte [cond_bad], 0
    jne .nil
    FENTER 16
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INTR
    je .intr
    JCALL eax, .call
    cmp eax, CE_BLOCK
    je .block
    jmp .rec
.intr:
    mov edi, [rbx + CExpr.op]
    call intr_writes
    test al, al
    jz .intr_io
    cmp dword [rbx + CExpr.nargs], 0
    je .intr_io
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax]
    call cond_own_place
    test al, al
    jnz .intr_io
    LOCLD rdi, esi, rbx + CExpr.loc
    STR rdx, "changes a list, map or set"
    call cond_fail
.intr_io:
    mov edi, [rbx + CExpr.op]
    call intr_io
    test rax, rax
    jz .intr_stream
    mov rdx, rax
    LOCLD rdi, esi, rbx + CExpr.loc
    call cond_fail
.intr_stream:
    cmp dword [rbx + CExpr.op], I_STREAM_NEXT
    jne .rec
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .stream_bad
    mov rax, [rax + CExpr.var]
    cmp byte [rax + CVar.fresh_stream], 0
    jne .rec
.stream_bad:
    LOCLD rdi, esi, rbx + CExpr.loc
    STR rdx, "takes a value from a stream"
    call cond_fail
    jmp .rec
.call:
    xor r12d, r12d
.call_args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .scan
    mov rdi, rbx
    mov esi, r12d
    call call_writes_arg
    test al, al
    jz .call_next
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call cond_own_place
    test al, al
    jnz .call_next
    LOCLD rdi, esi, rbx + CExpr.loc
    STR rdx, "calls a function that changes what it is given"
    call cond_fail
.call_next:
    inc r12d
    jmp .call_args
.scan:                              ; the first function that could be called and has effects
    xor r13d, r13d                  ; eff
    xor r14d, r14d                  ; what
    xor r15d, r15d                  ; who
    xor r12d, r12d
.func_loop:
    cmp r12d, [all_funcs + VEC_len]
    jge .scan_done
    mov rax, [all_funcs + VEC_data]
    mov rax, [rax + r12*8]
    mov [rsp], rax
    cmp dword [rax + Func.state], 2
    jne .func_next
    cmp dword [rax + Func.effects], 0
    je .func_next
    mov ecx, [rbx + CExpr.kind]
    cmp ecx, CE_CALL
    je .h_call
    cmp ecx, CE_CALL_VIRT
    je .h_virt
    cmp ecx, CE_CALL_IFACE
    je .h_iface
    cmp byte [rax + Func.address_taken], 0      ; a function value
    je .func_next
    mov rcx, [rbx + CExpr.a]
    mov rcx, [rcx + CExpr.type]
    cmp [rax + Func.ftype], rcx
    jne .func_next
    jmp .hit
.h_call:
    cmp rax, [rbx + CExpr.fn]
    jne .func_next
    jmp .hit
.h_virt:
    mov rdi, rax
    mov rsi, [rbx + CExpr.fn]
    call overrides
    test al, al
    jz .func_next
    jmp .hit
.h_iface:
    cmp byte [rax + Func.is_method], 0
    je .func_next
    mov rcx, [rax + Func.decl]
    test rcx, rcx
    jz .func_next
    mov rdi, [rbx + CExpr.type2]
    call type_info
    movsxd rcx, dword [rbx + CExpr.index]
    imul rcx, rcx, Method_size
    add rcx, [rax + TypeInfo.methods]
    mov rcx, [rcx + Method.name]
    mov rax, [rsp]
    mov rdx, [rax + Func.decl]
    cmp [rdx + FuncDecl.name], rcx
    jne .func_next
.hit:
    test r13d, r13d
    jnz .func_next
    mov rax, [rsp]
    mov r13d, [rax + Func.effects]
    mov r14, [rax + Func.eff_what]
    mov r15, rax
.func_next:
    inc r12d
    jmp .func_loop
.scan_done:
    test r13d, r13d
    jz .rec
    cmp byte [r15 + Func.is_lambda], 0
    jne .lambda
    STR rdi, "`%s`"
    mov rsi, [r15 + Func.name]
    xor eax, eax
    call xfmt
    mov rsi, rax
    jmp .say
.lambda:
    STR rsi, "a function value"
.say:
    STR rdi, "calls %s, which %s"
    mov rdx, r14
    xor eax, eax
    call xfmt
    mov rdx, rax
    LOCLD rdi, esi, rbx + CExpr.loc
    call cond_fail
    jmp .rec
.block:
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call cond_stmts
.rec:
    mov rdi, [rbx + CExpr.a]
    call cond_expr
    mov rdi, [rbx + CExpr.b]
    call cond_expr
    cmp dword [rbx + CExpr.kind], CE_INDEX
    je .no_c
    mov rdi, [rbx + CExpr.c]
    call cond_expr
.no_c:
    cmp dword [rbx + CExpr.kind], CE_BLOCK
    jne .rec_args
    cmp dword [rbx + CExpr.index], 0
    jne .done                       ; a quantifier's own parts are not looked at
.rec_args:
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call cond_expr
    inc r12d
    jmp .args
.done:
    FLEAVE
.nil:
    ret

; static void cond_stmts(CStmt **ss, int n)           rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC cond_stmts
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    cmp byte [cond_bad], 0
    jne .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_ASSIGN
    jne .rest
    mov rdi, [r14 + CStmt.target]
    call cond_own_place
    test al, al
    jnz .rest
    LOCLD rdi, esi, r14 + CStmt.loc
    STR rdx, "assigns to a variable"
    call cond_fail
.rest:
    mov rdi, [r14 + CStmt.e]
    call cond_expr
    mov rdi, [r14 + CStmt.target]
    call cond_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call cond_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call cond_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call cond_stmts
    inc r13d
    jmp .loop
.done:
    FLEAVE

; ---------------------------------------------------------------------------
; What working an expression out may change
;
; The prover asks this before it reads a condition a second time or leaves a proved test
; out of the program. The answer is a set of EFF_* bits.
; ---------------------------------------------------------------------------

; static void fx_expr(CExpr *e)                       rdi = e
;   Adds to fx_bits what the expression's own operations and calls may change.
;   rbx = e, r12d = i / k, [rsp] = g
FUNC fx_expr
    test rdi, rdi
    jz .nil
    FENTER 16
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INTR
    je .intr
    JCALL eax, .call
    cmp eax, CE_CLOSURE
    je .closure
    cmp eax, CE_BLOCK
    je .block
    jmp .rec
.intr:
    mov edi, [rbx + CExpr.op]
    call intr_writes
    test al, al
    jz .io
    cmp dword [rbx + CExpr.nargs], 0
    je .io
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax]
    call cond_own_place
    test al, al
    jnz .io
    or dword [fx_bits], EFF_LOCAL | EFF_HEAP
.io:
    mov edi, [rbx + CExpr.op]
    call intr_io
    test rax, rax
    jz .stream
    or dword [fx_bits], EFF_IO
.stream:
    cmp dword [rbx + CExpr.op], I_STREAM_NEXT
    jne .rec
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .shared_stream
    mov rax, [rax + CExpr.var]
    cmp byte [rax + CVar.fresh_stream], 0
    jne .rec
.shared_stream:
    or dword [fx_bits], EFF_HEAP
    jmp .rec
.call:
    xor r12d, r12d
.call_args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .scan
    mov rdi, rbx
    mov esi, r12d
    call call_writes_arg
    test al, al
    jz .call_next
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call cond_own_place
    test al, al
    jnz .call_next
    or dword [fx_bits], EFF_LOCAL | EFF_HEAP
.call_next:
    inc r12d
    jmp .call_args
.scan:                              ; every function that could be called adds its effects
    xor r12d, r12d
.func_loop:
    cmp r12d, [all_funcs + VEC_len]
    jge .rec
    mov rax, [all_funcs + VEC_data]
    mov rax, [rax + r12*8]
    mov [rsp], rax
    cmp dword [rax + Func.state], 2
    jne .func_next
    cmp dword [rax + Func.effects], 0
    je .func_next
    mov ecx, [rbx + CExpr.kind]
    cmp ecx, CE_CALL
    je .h_call
    cmp ecx, CE_CALL_VIRT
    je .h_virt
    cmp ecx, CE_CALL_IFACE
    je .h_iface
    cmp byte [rax + Func.address_taken], 0      ; a function value
    je .func_next
    mov rcx, [rbx + CExpr.a]
    mov rcx, [rcx + CExpr.type]
    cmp [rax + Func.ftype], rcx
    jne .func_next
    jmp .hit
.h_call:
    cmp rax, [rbx + CExpr.fn]
    jne .func_next
    jmp .hit
.h_virt:
    mov rdi, rax
    mov rsi, [rbx + CExpr.fn]
    call overrides
    test al, al
    jz .func_next
    jmp .hit
.h_iface:
    cmp byte [rax + Func.is_method], 0
    je .func_next
    mov rcx, [rax + Func.decl]
    test rcx, rcx
    jz .func_next
    mov rdi, [rbx + CExpr.type2]
    call type_info
    movsxd rcx, dword [rbx + CExpr.index]
    imul rcx, rcx, Method_size
    add rcx, [rax + TypeInfo.methods]
    mov rcx, [rcx + Method.name]
    mov rax, [rsp]
    mov rdx, [rax + Func.decl]
    cmp [rdx + FuncDecl.name], rcx
    jne .func_next
.hit:
    mov rax, [rsp]
    mov eax, [rax + Func.effects]
    or [fx_bits], eax
.func_next:
    inc r12d
    jmp .func_loop
.closure:                           ; a reference to a variable of this function; a task's own effects
    xor r12d, r12d
.clo_loop:
    cmp r12d, [rbx + CExpr.nargs]
    jge .clo_task
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    jz .clo_next
    cmp byte [rax + r12], 0
    je .clo_next
    or dword [fx_bits], EFF_LOCAL
.clo_next:
    inc r12d
    jmp .clo_loop
.clo_task:
    mov rax, [rbx + CExpr.fn]
    cmp byte [rax + Func.is_task], 0
    je .rec
    mov eax, [rax + Func.effects]
    or [fx_bits], eax
    jmp .rec
.block:
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call fx_stmts
.rec:
    mov rdi, [rbx + CExpr.a]
    call fx_expr
    mov rdi, [rbx + CExpr.b]
    call fx_expr
    cmp dword [rbx + CExpr.kind], CE_INDEX
    je .no_c
    mov rdi, [rbx + CExpr.c]
    call fx_expr
.no_c:
    cmp dword [rbx + CExpr.kind], CE_BLOCK
    jne .rec_args
    cmp dword [rbx + CExpr.index], 0
    jne .done                       ; a quantifier's own parts are not looked at
.rec_args:
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call fx_expr
    inc r12d
    jmp .args
.done:
    FLEAVE
.nil:
    ret

; static void fx_stmts(CStmt **ss, int n)             rdi = ss, esi = n
;   rbx = ss, r12d = n, r13d = i, r14 = the statement
FUNC fx_stmts
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13*8]
    cmp dword [r14 + CStmt.kind], CS_ASSIGN
    jne .not_assign
    mov rdi, [r14 + CStmt.target]
    call cond_own_place
    test al, al
    jnz .not_assign
    or dword [fx_bits], EFF_LOCAL | EFF_HEAP
.not_assign:
    cmp dword [r14 + CStmt.kind], CS_YIELD
    jne .rest
    or dword [fx_bits], EFF_HEAP
.rest:
    mov rdi, [r14 + CStmt.e]
    call fx_expr
    mov rdi, [r14 + CStmt.target]
    call fx_expr
    mov rdi, [r14 + CStmt.msg]
    call fx_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call fx_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call fx_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call fx_stmts
    inc r13d
    jmp .loop
.done:
    FLEAVE

; int expr_effects(CExpr *e)                          rdi = e
;   EFF_* bits: what working the expression out may change. The answers are remembered
;   in a table of 64 slots, picked by the address of the expression.
;   rbx = e, r12 = its slot in the table
FUNC expr_effects
    test rdi, rdi
    jz .zero
    mov rax, rdi
    shr rax, 4
    and eax, 63
    shl rax, 4                      ; sizeof(slot) = 16: { CExpr *e; int bits; }
    lea rcx, [fx_memo]
    add rcx, rax
    cmp [rcx], rdi
    jne .compute
    mov eax, [rcx + 8]
    ret
.compute:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rcx
    mov dword [cond_locals + VEC_len], 0
    call cond_locals_expr
    mov dword [fx_bits], 0
    mov rdi, rbx
    call fx_expr
    mov [r12], rbx
    mov eax, [fx_bits]
    mov [r12 + 8], eax
    pop r13
    pop r12
    pop rbx
    ret
.zero:
    xor eax, eax
    ret

; ---------------------------------------------------------------------------
; Constructors that use `this`
;
; A constructor of a class that is extended must not call the object's methods or hand
; the object on: the subclass's own fields have no values yet at that point, and a call
; could land in the subclass. Recorded while checking, settled when every class is known.
; ---------------------------------------------------------------------------

; void note_ctor_this_use(Type *cls, Loc loc)         rdi = cls, rsi:rdx = loc
FUNC note_ctor_this_use
    sub rsp, 24                     ; a ThisUse at [rsp]
    mov [rsp + ThisUse.cls], rdi
    mov [rsp + ThisUse.loc], rsi
    mov [rsp + ThisUse.loc + 8], edx
    lea rdi, [this_uses]
    mov rsi, rsp
    mov edx, ThisUse_size
    call vec_push_n
    add rsp, 24
    ret

; static void check_ctor_this_uses(void)
;   Every recorded use in a class that has subclasses is an error.
;   r12d = i, rbx = the use, r13 = the class's TypeInfo
FUNC check_ctor_this_uses
    FENTER 0
    xor r12d, r12d
.loop:
    cmp r12d, [this_uses + VEC_len]
    jge .done
    movsxd rbx, r12d
    imul rbx, rbx, ThisUse_size
    add rbx, [this_uses + VEC_data]
    mov rdi, [rbx + ThisUse.cls]
    call type_info
    mov r13, rax
    cmp dword [r13 + TypeInfo.nsubclasses], 0
    jle .next
    mov rdi, [rbx + ThisUse.cls]
    call type_str
    mov rcx, rax                    ; the class, twice
    mov r8, rax
    mov rax, [r13 + TypeInfo.subclasses]
    mov rdi, [rax]
    call type_str
    mov r9, rax
    LOCLD rdi, esi, rbx + ThisUse.loc
    STR rdx, "the constructor of `%s` cannot call the object's methods or hand the object on here: `%s` is extended by `%s`, whose own fields have no values yet at this point"
    xor eax, eax
    call error_at
.next:
    inc r12d
    jmp .loop
.done:
    FLEAVE

; static void check_contract_conditions(void)
;   Tests every condition noted, each with its own list of local variables.
;   r12d = i, rbx = the condition
FUNC check_contract_conditions
    FENTER 0
    xor r12d, r12d
.loop:
    cmp r12d, [conds + VEC_len]
    jge .done
    movsxd rbx, r12d
    imul rbx, rbx, Cond_size
    add rbx, [conds + VEC_data]
    mov dword [cond_locals + VEC_len], 0
    mov rdi, [rbx + Cond.c]
    call cond_locals_expr
    mov rax, [rbx + Cond.what]
    mov [cond_kind], rax
    mov byte [cond_bad], 0
    mov rdi, [rbx + Cond.c]
    call cond_expr
    inc r12d
    jmp .loop
.done:
    FLEAVE

; void check_parallel_regions(void)
;   After the whole program is checked: settle the uses of `this` in constructors, work
;   out what every function changes, test the contract conditions, and see whether the
;   tasks of each region could collide.
;   rbx = region, r12d = i, r13d = k, r14d = bad
FUNC check_parallel_regions
    FENTER 0
    call check_ctor_this_uses
    call compute_effects
    mov byte [effects_known], 1
    call check_contract_conditions
    xor r12d, r12d
.region:
    cmp r12d, [regions + VEC_len]
    jge .done
    movsxd rbx, r12d
    imul rbx, rbx, Region_size
    add rbx, [regions + VEC_data]
    xor r14d, r14d
    xor r13d, r13d
.task:
    test r14d, r14d
    jnz .tasks_done
    cmp r13d, [rbx + Region.ntasks]
    jge .tasks_done
    mov rax, [rbx + Region.tasks]
    mov rax, [rax + r13*8]
    test dword [rax + Func.effects], EFF_GLOBAL | EFF_HEAP
    jz .task_next
    LOCLD rdi, esi, rax + Func.eff_loc
    mov rcx, [rax + Func.eff_what]
    STR rdx, {"in parallel code, this %s", 10, "note: two tasks could do that at the same moment"}
    xor eax, eax
    call error_at
    mov r14d, 1
.task_next:
    inc r13d
    jmp .task
.tasks_done:
    test r14d, r14d
    jnz .next
    mov rdi, rbx
    call analyze_region
.next:
    inc r12d
    jmp .region
.done:
    FLEAVE

; ---------------------------------------------------------------------------
; Py.attempt
;
; Py.attempt(() => value) runs the function and gives Ok(value), or Err(text) if Python
; raised an error on the way. The function runs as a task-like body so that it can put
; its result straight into a variable out here.
; ---------------------------------------------------------------------------

; CExpr *py_attempt(FnCtx *ctx, Expr *call)             rdi = ctx, rsi = call
;   rbx = ctx, r12 = the call (later: the closure), r13 = f (the function given),
;   r14 = T (what it gives), r15 = Result<T, string>
FUNC py_attempt
    FRAME_BEGIN pa
    LOCAL pa_loc, 16
    LOCAL pa_sv, 16                 ; StmtVec: the statements that run the attempt
    LOCAL pa_save, 8
    LOCAL pa_targs, 16              ; Type *targs[2]
    LOCAL pa_ti, 8                  ; TypeInfo * of the Result type
    LOCAL pa_i, 8
    LOCAL pa_ok, 8                  ; index of the case Ok
    LOCAL pa_errcase, 8             ; index of the case Err
    LOCAL pa_fv, 8                  ; CVar *: holds the function
    LOCAL pa_slot, 8                ; CVar *: where its value goes
    LOCAL pa_err, 8                 ; CVar *: the text of the error, or none
    LOCAL pa_callx, 8
    LOCAL pa_okv, 8
    LOCAL pa_erv, 8
    LOCAL pa_t, TaskB_size
    FENTER_FRAME
    mov rbx, rdi
    mov r12, rsi
    mov rax, [r12 + Expr.loc]
    mov [rbp + pa_loc], rax
    mov eax, [r12 + Expr.loc + 8]
    mov [rbp + pa_loc + 8], eax
    cmp dword [r12 + Expr.nitems], 1
    je .one
    VLOC rdi, esi
    STR rdx, "`Py.attempt` takes one function with no parameters: `Py.attempt(() => ...)`"
    xor eax, eax
    call error_at
    jmp .error
.one:
    mov rax, [r12 + Expr.items]
    mov rsi, [rax]
    mov rdi, rbx
    xor edx, edx
    call check_expr
    mov r13, rax
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_ERROR
    je .return_f
    cmp dword [rax + Type.kind], TY_FUNC
    jne .bad_function
    cmp dword [rax + Type.nargs], 0
    jne .bad_function
    mov rcx, [rax + Type.ret]
    cmp rcx, [t_void]
    jne .function_ok
.bad_function:
    mov rax, [r12 + Expr.items]
    mov rax, [rax]
    LOCLD rdi, esi, rax + Expr.loc
    STR rdx, "`Py.attempt` takes a function with no parameters that gives a value: `Py.attempt(() => ...)`"
    xor eax, eax
    call error_at
    jmp .error
.function_ok:
    mov byte [program_uses_python], 1
    mov r14, [rax + Type.ret]
    mov rax, [prelude]
    test rax, rax
    jz .error
    STR rdi, "Result"
    call intern
    mov rsi, rax
    mov rdi, [prelude]
    call mod_lookup_own
    test rax, rax
    jz .error
    mov rdi, [rax + Sym.type]
    mov [rbp + pa_targs], r14
    mov rax, [t_string]
    mov [rbp + pa_targs + 8], rax
    lea rsi, [rbp + pa_targs]
    mov edx, 2
    call type_nominal
    mov r15, rax
    mov rdi, rax
    call type_info
    mov [rbp + pa_ti], rax
    mov qword [rbp + pa_ok], 0
    mov qword [rbp + pa_errcase], 1
    mov dword [rbp + pa_i], 0
.cases:
    mov rax, [rbp + pa_ti]
    mov ecx, [rbp + pa_i]
    cmp ecx, [rax + TypeInfo.ncases]
    jge .cases_done
    movsxd rcx, ecx
    imul rcx, rcx, Case_size
    add rcx, [rax + TypeInfo.cases]
    mov rdi, [rcx + Case.name]
    STR rsi, "Ok"
    ccall strcmp
    test eax, eax
    jnz .not_ok
    mov eax, [rbp + pa_i]
    mov [rbp + pa_ok], eax
.not_ok:
    mov rax, [rbp + pa_ti]
    movsxd rcx, dword [rbp + pa_i]
    imul rcx, rcx, Case_size
    add rcx, [rax + TypeInfo.cases]
    mov rdi, [rcx + Case.name]
    STR rsi, "Err"
    ccall strcmp
    test eax, eax
    jnz .not_err
    mov eax, [rbp + pa_i]
    mov [rbp + pa_errcase], eax
.not_err:
    inc dword [rbp + pa_i]
    jmp .cases
.cases_done:
    mov qword [rbp + pa_sv], 0
    mov qword [rbp + pa_sv + 8], 0
    mov rax, [rbx + FnCtx.out]
    mov [rbp + pa_save], rax
    lea rax, [rbp + pa_sv]
    mov [rbx + FnCtx.out], rax
    mov rdi, rbx                    ; the function, the place for its value, the place for the error
    mov rsi, [r13 + CExpr.type]
    call new_tmp
    mov [rbp + pa_fv], rax
    mov rdi, rbx
    mov rsi, r14
    call new_tmp
    mov [rbp + pa_slot], rax
    mov rdi, [t_string]
    call type_opt
    mov rdi, rbx
    mov rsi, rax
    call new_tmp
    mov [rbp + pa_err], rax
    mov rdi, rbx
    mov rsi, [rbp + pa_fv]
    mov rdx, r13
    VLOC rcx, r8d
    call emit_let
    mov rdi, rbx
    mov rsi, [rbp + pa_slot]
    xor edx, edx
    VLOC rcx, r8d
    call emit_let
    mov rdi, rbx
    lea rsi, [rbp + pa_t]
    call task_begin
    lea rdi, [rbp + pa_t + TaskB.tc]
    mov rsi, [rbp + pa_slot]
    mov rdx, rbx
    VLOC rcx, r8d
    call capture_by_ref
    mov r12, rax                    ; islot
    mov byte [r12 + CVar.mutated], 1
    mov edi, CE_CALL_CLOSURE
    mov rsi, r14
    VLOC rdx, ecx
    call ce_new
    mov [rbp + pa_callx], rax
    lea rdi, [rbp + pa_t + TaskB.tc]
    mov rsi, [rbp + pa_fv]
    mov rdx, rbx
    VLOC rcx, r8d
    call read_var
    mov rcx, [rbp + pa_callx]
    mov [rcx + CExpr.a], rax
    mov rdi, r12
    VLOC rsi, edx
    call ce_var
    mov rsi, rax
    lea rdi, [rbp + pa_t + TaskB.tc]
    mov rdx, [rbp + pa_callx]
    VLOC rcx, r8d
    call emit_assign
    mov rdi, rbx
    lea rsi, [rbp + pa_t]
    VLOC rdx, ecx
    call task_end
    mov r12, rax                    ; the closure
    mov rax, [rbp + pa_t + TaskB.f]
    mov byte [rax + Func.is_task], 0        ; it runs right here, on this thread
    mov rax, [rbp + pa_err]
    mov rsi, [rax + CVar.type]
    mov edi, I_PY_ATTEMPT
    VLOC rdx, ecx
    mov r8d, 1
    mov r9, r12
    xor eax, eax
    call ce_intr
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rbp + pa_err]
    VLOC rcx, r8d
    call emit_let
    mov rax, [rbp + pa_save]
    mov [rbx + FnCtx.out], rax
    mov edi, CE_ENUM                ; Ok(slot)
    mov rsi, r15
    VLOC rdx, ecx
    call ce_new
    mov [rbp + pa_okv], rax
    mov edi, CE_ENUM                ; Err(err!)
    mov rsi, r15
    VLOC rdx, ecx
    call ce_new
    mov [rbp + pa_erv], rax
    mov rcx, [rbp + pa_okv]
    mov edx, [rbp + pa_ok]
    mov [rcx + CExpr.index], edx
    mov dword [rcx + CExpr.nargs], 1
    mov edi, 8
    call xalloc
    mov rcx, [rbp + pa_okv]
    mov [rcx + CExpr.args], rax
    mov rdi, [rbp + pa_slot]
    VLOC rsi, edx
    call ce_var
    mov rcx, [rbp + pa_okv]
    mov rcx, [rcx + CExpr.args]
    mov [rcx], rax
    mov rcx, [rbp + pa_erv]
    mov edx, [rbp + pa_errcase]
    mov [rcx + CExpr.index], edx
    mov dword [rcx + CExpr.nargs], 1
    mov edi, 8
    call xalloc
    mov rcx, [rbp + pa_erv]
    mov [rcx + CExpr.args], rax
    mov edi, CE_OPT_GET
    mov rsi, [t_string]
    VLOC rdx, ecx
    call ce_new
    mov rcx, [rbp + pa_erv]
    mov rcx, [rcx + CExpr.args]
    mov [rcx], rax
    mov r12, rax
    mov rdi, [rbp + pa_err]
    VLOC rsi, edx
    call ce_var
    mov [r12 + CExpr.a], rax
    mov edi, CE_OPT_HAS
    mov rsi, [t_bool]
    VLOC rdx, ecx
    call ce_new
    mov r12, rax
    mov rdi, [rbp + pa_err]
    VLOC rsi, edx
    call ce_var
    mov [r12 + CExpr.a], rax
    mov edi, CE_COND
    mov rsi, r15
    VLOC rdx, ecx
    call ce_new
    mov [rax + CExpr.a], r12
    mov rcx, [rbp + pa_erv]
    mov [rax + CExpr.b], rcx
    mov rcx, [rbp + pa_okv]
    mov [rax + CExpr.c], rcx
    mov rdx, rax                    ; ce_block(sv, pick, RT, loc)
    mov rdi, [rbp + pa_sv]
    mov rsi, [rbp + pa_sv + 8]
    mov rcx, r15
    VLOC r8, r9d
    call ce_block
    jmp .out
.return_f:
    mov rax, r13
    jmp .out
.error:
    VLOC rdi, esi
    call ce_error
.out:
    FLEAVE

section .note.GNU-stack noalloc noexec nowrite progbits
