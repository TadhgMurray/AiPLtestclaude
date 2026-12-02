; Macros and layouts private to check_stmt.asm.
;
; layouts.inc has the structures of the C headers, but not yet FnCtx and Scope (both are
; declared in check.h and only used by the checker). They are given here, in exactly the
; layout the C compiler gives them (unit tests: see the offsetof check in the work notes);
; they stand behind %ifndef so that this file keeps working once layouts.inc has them.

%ifndef FnCtx_size
%define FnCtx_size 320
%define FnCtx.outer 0
%define FnCtx.fn 8
%define FnCtx.mod 16
%define FnCtx.scope 24
%define FnCtx.tbinds 32
%define FnCtx.this_type 40
%define FnCtx.this_var 48
%define FnCtx.ret_type 56
%define FnCtx.ret_unknown 64
%define FnCtx.out 72
%define FnCtx.flow 80
%define FnCtx.nda 152
%define FnCtx.narrows 160
%define FnCtx.loop_depth 176
%define FnCtx.break_seen 180
%define FnCtx.in_ctor 181
%define FnCtx.in_contract 182
%define FnCtx.in_global_init 183
%define FnCtx.result_var 184
%define FnCtx.cap_outer 192
%define FnCtx.cap_inner 208
%define FnCtx.cap_init 224
%define FnCtx.field_proxy 240
%define FnCtx.nfield_proxy 248
%define FnCtx.is_task 252
%define FnCtx.task_loop_depth 256
%define FnCtx.lock_depth 260
%define FnCtx.allow_quant 264
%define FnCtx.old_exprs 272
%define FnCtx.old_vars 280
%define FnCtx.nold 288
%define FnCtx.dec0 296
%define FnCtx.class_inv 304
%define FnCtx.nclass_inv 312
%endif

%ifndef Scope_size
%define Scope_size 32
%define Scope.parent 0
%define Scope.vars 8
%define Scope.narrow_mark 24
%endif

; VEC(T) { T *data; int len; int cap; }
%define Vec.data 0
%define Vec.len 8
%define Vec.cap 12
%define Vec_size 16

; ---------------------------------------------------------------------------
; Stack frames. A function declares its locals first, then enters:
;
;       LOCALS_BEGIN
;       LOCAL .v_loc, 16         ; name (a local label), size in bytes
;       LOCAL .v_body, 16
;       ENTER
;       ...
;       LEAVE_RET
;
; ENTER saves rbp, rbx, r12-r15 and reserves the locals so that rsp is 16-byte aligned for
; calls. A local is a local label whose value is its (negative) offset from rbp, so
; `[rbp+.v_loc]` and `[rbp+.v_loc+8]` are memory operands and `lea rdi, [rbp+.v_loc]` its
; address. The first stack argument of the function is at [rbp+16].
; ---------------------------------------------------------------------------
%macro LOCALS_BEGIN 0
    %assign _lo 40                  ; the five saved registers live at rbp-8 .. rbp-40
%endmacro

%macro LOCAL 2
    %assign _lo _lo + (%2)
    %assign _lo ((_lo + 7) & ~7)
    %1 equ -_lo
%endmacro

%macro ENTER 0
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, (((_lo - 40) + 15) & ~15) + 8
%endmacro

%macro LEAVE_RET 0
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
%endmacro

; ---------------------------------------------------------------------------
; A Loc (12 bytes: file, line, col) travels in two integer registers.
;   LDLOC lo64, hi32, mem     lo64 = first 8 bytes, hi32 = last 4 of the Loc at [mem]
;   STLOC mem, lo64, hi32     the opposite
;   ERRAT mem, fmt            error_at(*(Loc *)mem, fmt, ...): the arguments for the format
;                             must be in rcx, r8, r9 already
;   WARNAT mem, fmt           the same with warn_at
; ---------------------------------------------------------------------------
%macro LDLOC 3
    mov %1, [%3]
    mov %2, [%3+8]
%endmacro

%macro STLOC 3
    mov [%1], %2
    mov [%1+8], %3
%endmacro

%macro ERRAT 2
    mov rdi, [%1]
    mov esi, [%1+8]
    lea rdx, [rel %2]
    xor eax, eax
    call error_at
%endmacro

%macro WARNAT 2
    mov rdi, [%1]
    mov esi, [%1+8]
    lea rdx, [rel %2]
    xor eax, eax
    call warn_at
%endmacro

; COPYFLOW: copy a Flow, rdi = destination, rsi = source (clobbers rcx, rsi, rdi)
%macro COPYFLOW 0
    mov ecx, Flow_size / 8
    rep movsq
%endmacro

; ZEROVEC mem: an empty vector {0, 0, 0} at [mem]
%macro ZEROVEC 1
    mov qword [%1], 0
    mov qword [%1+8], 0
%endmacro

; CEVAR mem: rax = ce_var(*(CVar **)mem, &.v_loc) -- the function has a local Loc named .v_loc
%macro CEVAR 1
    mov rdi, %1
    lea rsi, [rbp+.v_loc]
    call ce_var_p
%endmacro

; STORE_VEC reg, field, nfield, vec: reg->field = vec.data; reg->nfield = vec.len
; (a CStmt's body / els / step with their counts)
%macro STORE_VEC 4
    mov rax, [%4]
    mov [%1+%2], rax
    mov eax, [%4+Vec.len]
    mov [%1+%3], eax
%endmacro
