; Macros used by asm/emit_c.asm only.
;
; Almost all of the code generator is formatted output (xfmt, sb_printf, line). The
; macros here make one such call readable: every argument is written as an operand
; and the macro loads it into the right register or stack slot.
;
; Conventions in emit_c.asm:
;   - Functions that call others build a frame with FRAME n: rbp is the frame
;     pointer, rbx and r12-r15 are saved at rbp-8 .. rbp-40, and n bytes of locals
;     lie below them (rbp-41 and down), with rsp 16-byte aligned. Locals are
;     named with local labels: `.x equ -48` and then [rbp+.x].
;   - Because locals are addressed through rbp, the stack may be pushed freely
;     between calls (INVOKE relies on that).

; ---------------------------------------------------------------- frames
; FRAME n: prologue with n bytes of locals below the five saved registers.
%macro FRAME 1
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, ((%1 + 8 + 15) & ~15) - 8
%endmacro

; UNFRAME: the matching epilogue, including the `ret`.
%macro UNFRAME 0
    lea rsp, [rbp - 40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
%endmacro

; ZERO off, n: clears n bytes (a multiple of 8) of the frame at [rbp+off].
%macro ZERO 2
    %assign %%i 0
    %rep (%2) / 8
        mov qword [rbp + (%1) + %%i], 0
        %assign %%i %%i + 8
    %endrep
%endmacro

; ---------------------------------------------------------------- calls
; PUSHARG x: pushes one argument of INVOKE as a quadword.
;   "text" or `text`   the address of a NUL-terminated copy of the text in .rodata
;   register or label  its value (a label's address)
;   number             itself
;   anything else      a quadword memory operand, e.g. [rbp+.x] or [rbx+Type.id]
;                      (for an int, the upper half is junk that %d never looks at)
%macro PUSHARG 1
    %ifstr %1
        [section .rodata]
        %%s: db %1, 0
        __SECT__
        push %%s
    %elifid %1
        push %1
    %elifnum %1
        push %1
    %else
        push qword %1
    %endif
%endmacro

; INVOKE fn, a1, a2, ...: calls fn(a1, a2, ...) with integer-class arguments.
; All arguments are pushed first (last to first) and the first six are then popped
; into rdi, rsi, rdx, rcx, r8, r9, so an argument may name any register, including
; the argument registers themselves. The seventh and later arguments stay on the
; stack, where the callee expects them; a padding slot below them keeps rsp
; 16-byte aligned at the call (rsp must be aligned when INVOKE starts). al = 0,
; so variadic functions know that no vector registers carry arguments.
; Clobbers every caller-saved register; the result is in rax.
%macro INVOKE 1-*
    %xdefine %%fn %1
    %assign %%n %0 - 1
    %assign %%ns %%n - 6
    %if %%ns < 0
        %assign %%ns 0
    %endif
    %assign %%pad (%%ns % 2) * 8
    %if %%pad
        sub rsp, 8
    %endif
    %rep %%n
        %rotate -1
        PUSHARG %1
    %endrep
    %assign %%i 0
    %rep %%n
        %if %%i == 0
            pop rdi
        %elif %%i == 1
            pop rsi
        %elif %%i == 2
            pop rdx
        %elif %%i == 3
            pop rcx
        %elif %%i == 4
            pop r8
        %elif %%i == 5
            pop r9
        %endif
        %assign %%i %%i + 1
    %endrep
    xor eax, eax
    call %%fn
    %if %%ns * 8 + %%pad
        add rsp, %%ns * 8 + %%pad
    %endif
%endmacro

; XFMT fmt, args...: rax = xfmt(fmt, args...)
%macro XFMT 1-*
    INVOKE xfmt, %{1:-1}
%endmacro

; SBPF sb, fmt, args...: sb_printf(sb, fmt, args...)
%macro SBPF 2-*
    INVOKE sb_printf, %{1:-1}
%endmacro

; SBPUTS sb, s: sb_puts(sb, s)
%macro SBPUTS 2
    INVOKE sb_puts, %1, %2
%endmacro

; LINE fmt, args...: line(fmt, args...): one line of output to *o
%macro LINE 1-*
    INVOKE line, %{1:-1}
%endmacro

; CALL1 fn, a: fn(a), a single argument loaded into rdi
%macro CALL1 2
    mov rdi, %2
    call %1
%endmacro

; ---------------------------------------------------------------- vectors
; VEC(T) from util.h: { T *data; int len; int cap; }
%define VEC_DATA    0
%define VEC_LEN     8
%define VEC_CAP     12
%define VEC_SIZE    16

; SB_ZERO off: clears an SB in the frame at [rbp+off]
%macro SB_ZERO 1
    ZERO %1, SB_size
%endmacro

; LSBPF off, fmt, args...: sb_printf(&<SB at [rbp+off]>, fmt, args...) (uses r11)
%macro LSBPF 2-*
    lea r11, [rbp + %1]
    INVOKE sb_printf, r11, %{2:-1}
%endmacro

; LSBPUTS off, s: sb_puts(&<SB at [rbp+off]>, s) (uses r11)
%macro LSBPUTS 2
    lea r11, [rbp + %1]
    INVOKE sb_puts, r11, %2
%endmacro

; LSBSTR off: rax = sb_str(&<SB at [rbp+off]>)
%macro LSBSTR 1
    lea rdi, [rbp + %1]
    call sb_str
%endmacro
