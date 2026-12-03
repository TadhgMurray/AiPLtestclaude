; Macros used by asm/parser.asm only.
;
; Conventions in parser.asm: every parsing function keeps the Parser pointer in rbx
; (callee-saved), so the macros below that talk about "the parser" use rbx.

; ---------------------------------------------------------------- the parser state
; struct Parser, as parser.c declares it (it is private to the parser, so it is not
; in layouts.inc):
;   Token *toks; int ntoks; int pos; int spec; jmp_buf *spec_jmp;
;   VEC(int) splits; bool no_struct_lit; Module *mod;
; and, for going on after a syntax error (see guarded in parser.asm):
;   jmp_buf *rec, *member_rec, *top_rec; int quiet, resume, item_start;
;   bool eof_err; FuncDecl *cur_fn;
%define P.toks          0
%define P.ntoks         8
%define P.pos           12
%define P.spec          16
%define P.spec_jmp      24
%define P.splits        32          ; a Vec (see below)
%define P.no_struct_lit 48
%define P.mod           56
%define P.rec           64          ; the statement, arm, member or declaration being read
%define P.member_rec    72          ; the member of a type being read, if any
%define P.top_rec       80          ; the declaration of the file being read
%define P.quiet         88          ; 1 or 2: errors in the next members / declarations are not reported
%define P.resume        92          ; for a jump with the value 2: the token to go on at
%define P.item_start    96          ; the first token of the member or declaration being read
%define P.eof_err       100         ; an error at the end of the file was reported already
%define P.cur_fn        104         ; the function whose body is being read
%define P_size          112

; VEC(T) from util.h: { T *data; int len; int cap; }
%define V.data          0
%define V.len           8
%define V.cap           12
%define V_size          16

; room for a glibc jmp_buf (200 bytes), rounded up to keep 16-byte alignment
%define JMPBUF_SIZE     208

; ---------------------------------------------------------------- frames
; FENTER n: standard prologue. Saves rbp and all five callee-saved registers and
; reserves at least n bytes of locals at [rsp], keeping rsp 16-byte aligned, so
; that the function body may call anything directly.
%macro FENTER 1
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, ((%1 + 8 + 15) & ~15) - 8
%endmacro

; FLEAVE: the matching epilogue, including the `ret`.
%macro FLEAVE 0
    lea rsp, [rbp - 40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
%endmacro

; ---------------------------------------------------------------- strings
; STRLIT reg, "text": reg = address of a NUL-terminated copy of "text" in .rodata
%macro STRLIT 2
    [section .rodata]
    %%s: db %2, 0
    __SECT__
    mov %1, %%s
%endmacro

; ---------------------------------------------------------------- tokens
; CUR preg: rax = cur(p) = &toks[min(pos, ntoks - 1)], p in register preg.
; Clobbers rcx.
%macro CUR 1
    mov eax, [%1 + P.pos]
    mov ecx, [%1 + P.ntoks]
    dec ecx
    cmp eax, ecx
    cmovg eax, ecx
    imul rax, rax, Token_size
    add rax, [%1 + P.toks]
%endmacro

; PEEKN preg, n: rax = peekn(p, n) = &toks[min(pos + n, ntoks - 1)]. Clobbers rcx.
%macro PEEKN 2
    mov eax, [%1 + P.pos]
    add eax, %2
    mov ecx, [%1 + P.ntoks]
    dec ecx
    cmp eax, ecx
    cmovg eax, ecx
    imul rax, rax, Token_size
    add rax, [%1 + P.toks]
%endmacro

; AT k: flags of `cur(p)->kind == k` (je = at). rax = cur(p). Clobbers rcx.
%macro AT 1
    CUR rbx
    cmp dword [rax + Token.kind], %1
%endmacro

; PEEKKIND n: eax = peekn(p, n)->kind. Clobbers rcx.
%macro PEEKKIND 1
    PEEKN rbx, %1
    mov eax, [rax + Token.kind]
%endmacro

; CURKIND: eax = cur(p)->kind. Clobbers rcx.
%macro CURKIND 0
    CUR rbx
    mov eax, [rax + Token.kind]
%endmacro

; LOC_HERE: rsi:rdx = cur(p)->loc (the two halves of a Loc passed by value).
%macro LOC_HERE 0
    CUR rbx
    mov rsi, [rax + Token.loc]
    mov edx, [rax + Token.loc + 8]
%endmacro

; NEXT: p->pos++
%macro NEXT 0
    inc dword [rbx + P.pos]
%endmacro

; ACCEPT k: eax = accept(p, k), flags set by `test eax, eax` (jnz = accepted).
%macro ACCEPT 1
    mov rdi, rbx
    mov esi, %1
    call accept
    test eax, eax
%endmacro

; EXPECT k, "where": rax = expect(p, k, "where").
%macro EXPECT 2
    mov rdi, rbx
    mov esi, %1
    STRLIT rdx, %2
    call expect
%endmacro

; PERR "fmt": perr(p, loc, fmt, ...) with loc already in rsi:rdx and the format
; arguments already in r8, r9, r10, r11. Does not return.
%macro PERR 1
    STRLIT rcx, %1
    mov rdi, rbx
    call perr
%endmacro

; PERR_HERE "fmt": the same at the current token's location.
%macro PERR_HERE 1
    LOC_HERE
    PERR %1
%endmacro

; VPUSH vec, value: vec_push8(&vec, value) for a Vec of 8-byte elements.
; vec is a memory operand inside the frame (e.g. rsp+16); value any operand that
; is not rdi.
%macro VPUSH 2
    mov rsi, %2
    lea rdi, [%1]
    call vec_push8
%endmacro
