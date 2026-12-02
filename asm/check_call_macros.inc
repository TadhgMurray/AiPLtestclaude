; check_call_macros.inc: layouts and macros private to check_call.asm.
;
; Frames. Every function of check_call.asm keeps its arguments and temporaries in named
; slots of its own stack frame (addressed from rbp), so that nothing but scratch values
; lives in registers across a call:
;
;     FRAME fn                    start describing the frame of function `fn`
;     LOCAL name [, bytes]        a slot (8 bytes unless said otherwise); V(name) is [rbp+..]
;     ARGSTK name, k              the k-th stack-passed argument (8 bytes each): V(name)
;     ENTER [outgoing]            the prologue; `outgoing` bytes at [rsp] hold stack arguments
;                                 of the calls the function makes
;     LEAVE                       the epilogue (the result is in rax)
;
; V(x) is the memory operand of slot x of the current function, VA(x) the same address
; without the brackets (for the Loc macros below). A slot that holds a C `int` is read
; and written with 32-bit instructions; a `bool` with byte instructions.

%ifndef FnCtx_size
; FnCtx and Scope are declared in src/check.h (not in layouts.inc).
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
%define FnCtx.old_exprs 272
%define FnCtx.old_vars 280
%define FnCtx.nold 288
%define FnCtx.dec0 296
%endif
%ifndef Scope_size
%define Scope_size 32
%define Scope.parent 0
%define Scope.vars 8
%define Scope.narrow_mark 24
%endif

; VEC(T) { T *data; int len; int cap; }
%define VEC_data 0
%define VEC_len  8
%define VEC_cap  12

%macro FRAME 1
    %define _fp %1
    %assign _foff 0
%endmacro

%macro LOCAL 1-2 8
    %assign _foff _foff+%2
    %assign %[_fp].%1 -_foff
%endmacro

%macro ARGSTK 2
    %assign %[_fp].%1 16+8*%2
%endmacro

%define V(x)  [rbp+%[_fp]%+.%+x]
%define VA(x) rbp+%[_fp]%+.%+x

%macro ENTER 0-1 0
    push rbp
    mov rbp, rsp
    %assign _fsz ((_foff + %1 + 15) & ~15)
    %if _fsz > 0
        sub rsp, _fsz
    %endif
%endmacro

%macro LEAVE 0
    leave
    ret
%endmacro

; A Loc is 12 bytes: file and line in the first eight, column in the last four. It
; travels in two registers. LOC_xxx loads the Loc stored at the address `addr`
; (an address expression without brackets) into the register pair that starts at argument xxx.
%macro LOC_RDI 1
    mov rdi, [%1]
    mov esi, [%1+8]
%endmacro
%macro LOC_RSI 1
    mov rsi, [%1]
    mov edx, [%1+8]
%endmacro
%macro LOC_RDX 1
    mov rdx, [%1]
    mov ecx, [%1+8]
%endmacro
%macro LOC_RCX 1
    mov rcx, [%1]
    mov r8d, [%1+8]
%endmacro
%macro LOC_R8 1
    mov r8, [%1]
    mov r9d, [%1+8]
%endmacro

; COPY_LOC dst, src: copy a Loc between two addresses (clobbers rax)
%macro COPY_LOC 2
    mov rax, [%2]
    mov [%1], rax
    mov eax, [%2+8]
    mov [%1+8], eax
%endmacro

; LSTR reg, "text": reg = address of a NUL-terminated string kept in .rodata
%macro LSTR 2+
    section .rodata
%%s: db %2, 0
    section .text
    lea %1, [%%s]
%endmacro

; ERR_AT addr, "format": error_at(*(Loc *)addr, format, ...). The variable arguments must
; already be in rcx, r8, r9 and [rsp], [rsp+8] ...; rdi, rsi, rdx and rax are changed.
%macro ERR_AT 2+
    LOC_RDI %1
    LSTR rdx, %2
    xor eax, eax
    call error_at
%endmacro

; ERR_AT_LOC loc8, loc4, "format": the same with the Loc already in two registers other
; than rdi, rsi, rdx
%macro ERR_AT_RAW 3+
    mov rdi, %1
    mov esi, %2
    LSTR rdx, %3
    xor eax, eax
    call error_at
%endmacro

; plurals: dst = (count == 1) ? "" : "s" and dst = (count == 1) ? "was" : "were".
; count is a 32-bit register; tmp is a scratch register
%macro SEL_S 3
    lea %1, [s_empty]
    lea %3, [s_s]
    cmp %2, 1
    cmovne %1, %3
%endmacro
%macro SEL_WAS 3
    lea %1, [s_was]
    lea %3, [s_were]
    cmp %2, 1
    cmovne %1, %3
%endmacro

; CE_ERROR addr: rax = ce_error(*(Loc *)addr), a CE_INT of type t_error
%macro CE_ERROR 1
    LOC_RDI %1
    call ce_error
%endmacro
