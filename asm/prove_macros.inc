; Macros used by asm/prove.asm only.

; ---------------------------------------------------------------- frames
; PENTER n: standard prologue. Saves rbp and the five callee-saved registers rbx,
; r12-r15, and reserves at least n bytes of locals at [rsp], keeping rsp 16-byte
; aligned so that the body may call anything directly.
%macro PENTER 1
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, ((%1 + 8 + 15) & ~15) - 8
%endmacro

; PLEAVE: the matching epilogue, including the `ret`.
%macro PLEAVE 0
    lea rsp, [rbp - 40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
%endmacro

; ---------------------------------------------------------------- blocks of memory
; COPYB dst, src, n: copy n bytes (a multiple of 16) from [src] to [dst] through
; xmm0. dst and src are address expressions (`rsp+32`, `rbx`, ...). The two blocks
; must not overlap. No general register changes.
%macro COPYB 3
%assign %%o 0
%rep (%3) / 16
    movdqu xmm0, [%2 + %%o]
    movdqu [%1 + %%o], xmm0
%assign %%o %%o + 16
%endrep
%endmacro

; ZEROB dst, n: clear n bytes (a multiple of 16) at [dst]. Changes xmm0 only.
%macro ZEROB 2
    pxor xmm0, xmm0
%assign %%o 0
%rep (%2) / 16
    movdqu [%1 + %%o], xmm0
%assign %%o %%o + 16
%endrep
%endmacro

; ---------------------------------------------------------------- strings
; STRLIT reg, "text": reg = address of a NUL-terminated copy of "text" in .rodata
%macro STRLIT 2
    [section .rodata]
    %%s: db %2, 0
    __SECT__
    lea %1, [%%s]
%endmacro

; ---------------------------------------------------------------- 128-bit constants
; Lin.c and the other whole numbers of the prover are signed 128-bit values, held
; as two quadwords (low first). LDC128 lo, hi, value: load a constant that fits in
; 64 signed bits, sign-extended.
%macro LDC128 3
    mov %1, %3
    mov %2, %1
    sar %2, 63
%endmacro
