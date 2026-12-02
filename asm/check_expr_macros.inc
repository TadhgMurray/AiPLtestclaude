; Macros and layouts private to check_expr.asm.
;
; (FnCtx and Scope, the checker's own structures, are in layouts.inc.)

; VEC(T) { T *data; int len; int cap; }, and StmtVec is a VEC(CStmt *).
%define Vec_data    0
%define Vec_len     8
%define Vec_cap     12
%define Vec_size    16

; PROLOGUE n, bytes: save the first n of rbx, r12, r13, r14, r15 and reserve `bytes` of
; locals at [rsp+0 .. bytes), padded so that rsp is 16-byte aligned for calls. The
; matching EPILOGUE (any number of them per function) undoes it and returns.
%macro PROLOGUE 2
    %assign _nsave %1
    %if _nsave >= 1
        push rbx
    %endif
    %if _nsave >= 2
        push r12
    %endif
    %if _nsave >= 3
        push r13
    %endif
    %if _nsave >= 4
        push r14
    %endif
    %if _nsave >= 5
        push r15
    %endif
    %assign _frame %2
    %if (((_nsave + 1) * 8 + _frame) % 16) != 0
        %assign _frame _frame + 8
    %endif
    %if _frame > 0
        sub rsp, _frame
    %endif
%endmacro

%macro EPILOGUE 0
    %if _frame > 0
        add rsp, _frame
    %endif
    %if _nsave >= 5
        pop r15
    %endif
    %if _nsave >= 4
        pop r14
    %endif
    %if _nsave >= 3
        pop r13
    %endif
    %if _nsave >= 2
        pop r12
    %endif
    %if _nsave >= 1
        pop rbx
    %endif
    ret
%endmacro

; JE_ANY reg, label, v1, v2, ...: jump to label if reg equals any of the values.
%macro JE_ANY 3-*
    %xdefine _jreg %1
    %xdefine _jlab %2
    %rotate 2
    %rep %0-2
        cmp _jreg, %1
        je _jlab
        %rotate 1
    %endrep
%endmacro

; Loc <-> registers. A Loc is 12 bytes: file | line << 32, then col. Passed by value it
; takes two integer registers. LOC_xy loads the Loc stored at address %1 into
; (x-th, y-th) argument positions.
%macro LOC_DI 1                     ; rdi, esi  <- Loc at %1
    mov rdi, [%1]
    mov esi, [%1+8]
%endmacro
%macro LOC_SI 1                     ; rsi, edx
    mov rsi, [%1]
    mov edx, [%1+8]
%endmacro
%macro LOC_DX 1                     ; rdx, ecx
    mov rdx, [%1]
    mov ecx, [%1+8]
%endmacro
%macro LOC_CX 1                     ; rcx, r8d
    mov rcx, [%1]
    mov r8d, [%1+8]
%endmacro
%macro LOC_R8 1                     ; r8, r9d
    mov r8, [%1]
    mov r9d, [%1+8]
%endmacro
