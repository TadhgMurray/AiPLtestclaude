; Helpers shared by the assembly sources: calls into the C library and the register
; save area that variadic functions need. Constants for structures and enumerations
; are in layouts.inc, not here.
;
; Conventions used throughout asm/*.asm:
;   - System V AMD64 calling convention everywhere, also between our own functions.
;   - Every file starts with `default rel`, so data is addressed relative to rip.
;   - On entry rsp is 8 mod 16. An odd number of pushes (and nothing else on the
;     stack) therefore leaves it 16-byte aligned for calls.

; ccall fn: call a C library function (through the PLT, harmless for static links).
%macro ccall 1
    call %1 wrt ..plt
%endmacro

; Variadic functions. VA_SAVE n runs at the very start of a function whose first n
; arguments are fixed integer-class registers (a Loc counts as two). It builds the
; frame used by the variadic convention:
;
;     rbp-176 .. rbp-1    register save area: rdi,rsi,rdx,rcx,r8,r9 at rbp-176 .. rbp-129,
;                         xmm0..xmm7 at rbp-128 .. rbp-1 (16 bytes each)
;     rbp-200 .. rbp-177  va_list ap: gp_offset (dword), fp_offset (dword),
;                         overflow_arg_area (qword), reg_save_area (qword)
;     rbp-224 .. rbp-201  a second va_list, free for the function (va_copy target)
;     rbp-256 .. rbp-225  free locals
;
; On return rsp is 16-aligned, rbp the frame pointer; the function ends with
; `leave` / `ret`. rdi .. r9 still hold the arguments (they are also in the save area).
VA_FRAME   equ 256
VA_REGS    equ -176        ; save area, relative to rbp
VA_AP      equ -200        ; first va_list
VA_AP2     equ -224        ; second va_list
VA_LOCAL1  equ -232
VA_LOCAL2  equ -240

%macro VA_SAVE 1
    push rbp
    mov rbp, rsp
    sub rsp, VA_FRAME
    mov [rbp+VA_REGS+0], rdi
    mov [rbp+VA_REGS+8], rsi
    mov [rbp+VA_REGS+16], rdx
    mov [rbp+VA_REGS+24], rcx
    mov [rbp+VA_REGS+32], r8
    mov [rbp+VA_REGS+40], r9
    test al, al                       ; al = number of vector registers used by the caller
    je %%no_vector
    movaps [rbp+VA_REGS+48], xmm0
    movaps [rbp+VA_REGS+64], xmm1
    movaps [rbp+VA_REGS+80], xmm2
    movaps [rbp+VA_REGS+96], xmm3
    movaps [rbp+VA_REGS+112], xmm4
    movaps [rbp+VA_REGS+128], xmm5
    movaps [rbp+VA_REGS+144], xmm6
    movaps [rbp+VA_REGS+160], xmm7
%%no_vector:
    mov dword [rbp+VA_AP], (%1)*8     ; gp_offset: first unnamed integer argument
    mov dword [rbp+VA_AP+4], 48       ; fp_offset: first vector slot in the save area
    lea rax, [rbp+16]
    mov [rbp+VA_AP+8], rax            ; overflow_arg_area: arguments passed on the stack
    lea rax, [rbp+VA_REGS]
    mov [rbp+VA_AP+16], rax           ; reg_save_area
%endmacro

; VA_COPY: copy the va_list at VA_AP to VA_AP2 (va_copy).
%macro VA_COPY 0
    mov rax, [rbp+VA_AP]
    mov [rbp+VA_AP2], rax
    mov rax, [rbp+VA_AP+8]
    mov [rbp+VA_AP2+8], rax
    mov rax, [rbp+VA_AP+16]
    mov [rbp+VA_AP2+16], rax
%endmacro
