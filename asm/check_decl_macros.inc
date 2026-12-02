; Macros used only by check_decl.asm.
;
; Every non-trivial function of that file uses one frame layout, made by FRAME and
; undone by UNFRAME:
;
;     rbp+8     return address
;     rbp       saved rbp
;     rbp-8     saved rbx
;     rbp-16    saved r12
;     rbp-24    saved r13
;     rbp-32    saved r14
;     rbp-40    saved r15
;     rbp-48 .. locals: the function names them with %define (slot n is at rbp-48-8*n)
;
; rsp is 16-byte aligned at every call inside such a function.

; FRAME n: prologue of a function with n bytes of locals (n is rounded up so that the
; stack ends up 16-aligned: rbp is 0 mod 16, the five pushes leave 8 mod 16).
%macro FRAME 1
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, (((%1) + 7) & ~15) + 8
%endmacro

; UNFRAME: restore the registers and return (the result is in rax / al).
%macro UNFRAME 0
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
%endmacro

; LOADLOC base, offset: a Loc (12 bytes) stored at [base+offset], put into the two
; argument registers the System V convention uses for a Loc parameter: rdi = file and
; line, esi = column. `base` must not be rdi or rsi.
%macro LOADLOC 2
    mov rdi, [%1+%2]
    mov esi, [%1+%2+8]
%endmacro

; ERRFMT label: rdi:esi already hold a Loc; call error_at with the format string `label`
; and no further arguments.
%macro ERRFMT 1
    lea rdx, [%1]
    xor eax, eax
    call error_at
%endmacro

; Layout of a VEC(T): { T *data; int len; int cap; }
%define Vec_data    0
%define Vec_len     8
%define Vec_cap     12
%define Vec_size    16

; ModScope is private to the checker: { VEC(Sym) syms; }
%define ModScope_syms   0
%define ModScope_size   16

; CLEAR_SYM addr: zero a Sym (56 bytes) at [addr]; clobbers eax.
%macro CLEAR_SYM 1
    xor eax, eax
    mov [%1], rax
    mov [%1+8], rax
    mov [%1+16], rax
    mov [%1+24], rax
    mov [%1+32], rax
    mov [%1+40], rax
    mov [%1+48], rax
%endmacro
