; prove.asm: the prover, written by hand in x86-64 assembly (NASM). It replaces
; src/prove.c as a whole. Its global entry points are
;     void prove_program(void);
;     void prove_report(void);
;     bool opt_strict, opt_checked, opt_no_prove;
; It walks each function keeping a set of facts known to be true (linear
; inequalities over whole-number values and lengths) and uses them to show that
; obligations always hold; see SPEC.md section 11 and the comments in prove.c.
;
; Conventions used throughout this file
; - System V AMD64 calling convention for every function. Where the C passes or
;   returns a structure by value, the functions here take a pointer instead:
;   a function that gives back a Lin, Val or State writes it to a buffer whose
;   address comes in rdi (and returns that address in rax), just as the C
;   compiler does for large results; a Lin, Val or Key argument is passed by
;   address.
; - Whole numbers of the prover are signed 128-bit (C `__int128`). In registers
;   they travel as two quadwords, low then high (rcx:r8 means rcx = low, r8 = high),
;   and they wrap around on overflow exactly as the C compiler's code does.
; - PENTER (prove_macros.inc) saves rbp, rbx, r12-r15 and keeps rsp 16-byte
;   aligned; PLEAVE undoes it. Locals live at [rsp + offset].
; - A Loc passed by value travels in two registers: bytes 0-7 (file, line), then
;   bytes 8-11 (col).

%include "layouts.inc"
%include "macros.inc"
%include "prove_macros.inc"

default rel
bits 64

; ---------------------------------------------------------------- private structures
; They are private to the prover; the layouts are those the C version uses.

; Lin: sum(coef[i] * sym[i]) + c, with at most MAXT terms, sorted by symbol.
;   struct { int n; int sym[8]; int64_t coef[8]; __int128 c; }
%define MAXT            8
%define Lin.n           0
%define Lin.sym         4
%define Lin.coef        40
%define Lin.c           112
%define Lin_size        128

; LinVec: { Lin *v; int n, cap; }
%define LV.v            0
%define LV.n            8
%define LV.cap          12
%define LV_size         16

; FactNode: { Lin l; FactNode *next; int depth; }   a persistent list of facts
%define FN.l            0
%define FN.next         128
%define FN.depth        136
%define FN_size         144

; Key: { CVar *root; int nf; int f[3]; }   a place: a variable and up to 3 steps
%define Key.root        0
%define Key.nf          8
%define Key.f           12
%define Key_size        24

; Bind: { Key key; Lin val; bool is_len; bool heap; }
%define Bind.key        0
%define Bind.val        32
%define Bind.is_len     160
%define Bind.heap       161
%define Bind_size       176

; State: { FactNode *facts; FactNode *diseq; Bind *env; int nenv, capenv; bool dead; }
%define St.facts        0
%define St.diseq        8
%define St.env          16
%define St.nenv         24
%define St.capenv       28
%define St.dead         32
%define St_size         40
%define St_room         48          ; a State's slot in a frame, rounded up to 16

; Val: { bool has; Lin lin; }
%define Val.has         0
%define Val.lin         16
%define Val_size        144

; Prod: { Lin a, b; int sym; }   a product of two unknowns, named by a symbol
%define Prod.a          0
%define Prod.b          128
%define Prod.sym        256
%define Prod_size       272

; Left: { Loc loc; const char *what; }   an obligation left to run time
%define Left.loc        0
%define Left.what       16
%define Left_size       24

; FnReport: { Func *fn; int total, proved; Left *left; int nleft; int order; }
%define FR.fn           0
%define FR.total        8
%define FR.proved       12
%define FR.left         16
%define FR.nleft        24
%define FR.order        28
%define FR_size         32

; NeedDep: { Func *fn; int idx; }
%define ND.fn           0
%define ND.idx          8
%define ND_size         16

; Need: { Lin g[2]; int ng; CExpr *node; Loc loc; const char *what, *detail;
;         int left_idx; bool failed, strict; VEC(NeedDep) deps; }
%define Need.g          0
%define Need.ng         256
%define Need.node       264
%define Need.loc        272
%define Need.what       288
%define Need.detail     296
%define Need.left_idx   304
%define Need.failed     308
%define Need.strict     309
%define Need.deps       312
%define Need_size       336

; LoopCtx: { State *breaks; int nbreaks; State *conts; int nconts; }
%define LC.breaks       0
%define LC.nbreaks      8
%define LC.conts        16
%define LC.nconts       24
%define LC_size         32

; ModSet: { VarVec roots; bool clobber; }
%define MS.roots        0
%define MS.clobber      16
%define MS_size         24

; MK: { Key key; Lin entry; int head; bool is_len, heap; }   a value a loop changes
%define MK.key          0
%define MK.entry        32
%define MK.head         160
%define MK.is_len       164
%define MK.heap         165
%define MK_size         176

; Diff (inside join): { int sym; Lin va, vb; }
%define Diff.sym        0
%define Diff.va         16
%define Diff.vb         144
%define Diff_size       272

; Missing: { bool set, ne; Lin goal; State *st; }   the last question the facts
; could not answer: goal >= 0, or (ne) goal != 0, asked in state st
%define Missing.set     0
%define Missing.ne      1
%define Missing.goal    16
%define Missing.st      144
%define Missing_size    160

; VEC(T) from util.h: { T *data; int len; int cap; }
%define V.data          0
%define V.len           8
%define V.cap           12

; Limits of the C version.
%define CMAX_BITS       60          ; a coefficient must stay within +-2^60
%define KMAX_HI         (1 << 36)   ; a constant must stay within +-2^100 (2^100 = hi 2^36)
%define LEN_MAX         (1 << 48)   ; upper bound of every length
%define EX_SYMS         5           ; an example is only looked for among this many values
%define EX_COEF         (1 << 30)   ; ... whose coefficients stay within +-(CMAX >> 30)
%define EX_NTRIES       19          ; how many values are tried for each (ex_tries)
%define TEXT_BIG        (1 << 40)   ; a number this large is not worth showing in a message

extern xalloc, xgrow, xfmt, fatal, error_at, warn_at, note_at
extern sb_puts, sb_printf, sb_str
extern malloc, calloc, realloc, free, memcpy, printf, qsort, exit, strcmp
extern type_is_int, type_is_signed, type_bits, type_str, type_info, type_has_param
extern class_is_subclass, expr_effects
extern effects_known, error_count, all_funcs, all_types, modules, main_func
extern foreign_imports, init_func, t_int, t_string

global prove_program, prove_report
global opt_strict, opt_checked, opt_no_prove

section .data
align 4
nsyms:          dd 1                ; the next symbol to hand out

section .bss
opt_strict:     resb 1
opt_checked:    resb 1
opt_no_prove:   resb 1
alignb 8
nqueries:       resq 1              ; how many questions were asked (statistics only)
prods:          resq 2              ; VEC(Prod): products met in the current function
reports:        resq 2              ; VEC(FnReport)
cur_left:       resq 2              ; VEC(Left) of the current function
proving:        resq 2              ; VEC(Func *): functions whose callees are being worked through
cur_fn:         resq 1
cur_entry:      resq 1              ; int *: each parameter's symbol on entry, or NULL
cur_total:      resd 1
cur_proved:     resd 1
recording_off:  resd 1
cur_strict:     resb 1
alignb 16
cond_scratch:   resb CVar_size      ; `static CVar scratch` of ev's CE_COND: only its address is used
alignb 16
missing:        resb Missing_size   ; the last question the facts could not answer. It is kept
                                    ; from the question to the obligation it was asked for, so
                                    ; that a message about the obligation can say what was
                                    ; missing. Finishing any expression forgets it.

section .text

; ======================================================================== 128-bit helpers

; __int128 mul128(__int128 a, __int128 b)
;   rdi:rsi = a, rdx:rcx = b. Returns rax:rdx = the low 128 bits of a * b (the
;   product wraps around like the C compiler's 128-bit multiplication).
mul128:
    mov r8, rdx                       ; r8 = b.lo
    imul rsi, r8                      ; a.hi * b.lo
    imul rcx, rdi                     ; b.hi * a.lo
    mov rax, rdi
    mul r8                            ; rdx:rax = a.lo * b.lo
    add rdx, rsi
    add rdx, rcx
    ret

; __int128 floordiv128(__int128 a, int64_t g)      g > 0
;   rdi:rsi = a, rdx = g. Returns rax:rdx = floor(a / g)  (prove.c: floordiv).
;   r8 = g, r9 = 1 when a was negative
floordiv128:
    mov r8, rdx
    xor r9d, r9d
    test rsi, rsi
    jns .pos
    mov r9d, 1                        ; work on |a|
    neg rdi
    adc rsi, 0
    neg rsi
.pos:
    mov rax, rsi                      ; high half first
    xor edx, edx
    div r8
    mov rsi, rax                      ; rsi = quotient high
    mov rax, rdi
    div r8                            ; rax = quotient low, rdx = remainder
    test r9d, r9d
    je .done_pos
    test rdx, rdx                     ; a < 0: floor = -ceil(|a| / g)
    je .negate
    add rax, 1
    adc rsi, 0
.negate:
    neg rax
    adc rsi, 0
    neg rsi
.done_pos:
    mov rdx, rsi
    ret

; ======================================================================== linear expressions

; Lin lin_const(__int128 c)          rdi = out, rsi:rdx = c
lin_const:
    ZEROB rdi, Lin_size
    mov [rdi+Lin.c], rsi
    mov [rdi+Lin.c+8], rdx
    mov rax, rdi
    ret

; Lin lin_sym(int s)                 rdi = out, esi = s: the symbol itself
lin_sym:
    ZEROB rdi, Lin_size
    mov dword [rdi+Lin.n], 1
    mov [rdi+Lin.sym], esi
    mov qword [rdi+Lin.coef], 1
    mov rax, rdi
    ret

; static int fresh_sym(void)         eax = a new symbol
fresh_sym:
    mov eax, [nsyms]
    lea ecx, [rax+1]
    mov [nsyms], ecx
    ret

; bool lin_addmul(Lin *out, const Lin *a, const Lin *b, __int128 k)
;   out = a + k*b. False (and *out untouched) if the result does not fit: too many
;   terms, a coefficient beyond 2^60, or a constant beyond 2^100. out may be a or b.
;   rdi = out, rsi = a, rdx = b, rcx:r8 = k
;   rbx = a, r12 = b, r13d = i (in a), r14d = j (in b), r15d = r.n
;   frame: [rsp] r (Lin being built), [rsp+128] out, [rsp+136] k.lo, [rsp+144] k.hi,
;          [rsp+152] s (symbol of the term being made)
LA_OUT  equ 128
LA_KLO  equ 136
LA_KHI  equ 144
LA_S    equ 152
lin_addmul:
    PENTER 160
    mov [rsp+LA_OUT], rdi
    mov [rsp+LA_KLO], rcx
    mov [rsp+LA_KHI], r8
    mov rbx, rsi
    mov r12, rdx
    xor r13d, r13d
    xor r14d, r14d
    xor r15d, r15d
    ZEROB rsp, Lin_size
.loop:
    mov eax, [rbx+Lin.n]
    mov ecx, [r12+Lin.n]
    cmp r13d, eax
    jl .some
    cmp r14d, ecx
    jge .terms_done                   ; both used up
.some:
    cmp r14d, ecx
    jge .take_a                       ; j >= b->n
    cmp r13d, eax
    jge .take_b                       ; i >= a->n
    mov edx, [rbx+Lin.sym+r13*4]
    mov esi, [r12+Lin.sym+r14*4]
    cmp edx, esi
    jl .take_a
    jg .take_b
    ; the same symbol in both: c = a->coef[i] + k * b->coef[j]
    mov [rsp+LA_S], edx
    mov rdi, [rsp+LA_KLO]
    mov rsi, [rsp+LA_KHI]
    mov rdx, [r12+Lin.coef+r14*8]
    mov rcx, rdx
    sar rcx, 63
    call mul128
    mov rcx, [rbx+Lin.coef+r13*8]
    mov rsi, rcx
    sar rsi, 63
    add rax, rcx
    adc rdx, rsi
    inc r13d
    inc r14d
    jmp .have_c
.take_a:                              ; c = a->coef[i]
    mov edx, [rbx+Lin.sym+r13*4]
    mov [rsp+LA_S], edx
    mov rax, [rbx+Lin.coef+r13*8]
    cqo
    inc r13d
    jmp .have_c
.take_b:                              ; c = k * b->coef[j]
    mov esi, [r12+Lin.sym+r14*4]
    mov [rsp+LA_S], esi
    mov rdi, [rsp+LA_KLO]
    mov rsi, [rsp+LA_KHI]
    mov rdx, [r12+Lin.coef+r14*8]
    mov rcx, rdx
    sar rcx, 63
    call mul128
    inc r14d
.have_c:                              ; rax:rdx = c
    mov rcx, rax
    or rcx, rdx
    je .loop                          ; a zero coefficient drops the term
    ; -2^60 <= c <= 2^60  <=>  c + 2^60 (unsigned) <= 2^61
    mov rcx, rax
    mov rsi, rdx
    mov rdi, 1 << CMAX_BITS
    add rcx, rdi
    adc rsi, 0
    jne .fail
    mov rdi, 1 << (CMAX_BITS + 1)
    cmp rcx, rdi
    ja .fail
    cmp r15d, MAXT
    jge .fail
    mov ecx, [rsp+LA_S]
    mov [rsp+Lin.sym+r15*4], ecx
    mov [rsp+Lin.coef+r15*8], rax
    inc r15d
    jmp .loop
.terms_done:
    mov [rsp+Lin.n], r15d
    ; r.c = a->c + k * b->c
    mov rdi, [rsp+LA_KLO]
    mov rsi, [rsp+LA_KHI]
    mov rdx, [r12+Lin.c]
    mov rcx, [r12+Lin.c+8]
    call mul128
    add rax, [rbx+Lin.c]
    adc rdx, [rbx+Lin.c+8]
    mov [rsp+Lin.c], rax
    mov [rsp+Lin.c+8], rdx
    ; -2^100 <= c <= 2^100  <=>  c + 2^100 (unsigned) <= 2^101
    mov rcx, KMAX_HI
    add rdx, rcx
    mov rcx, KMAX_HI * 2
    cmp rdx, rcx
    jb .fits
    jne .fail
    test rax, rax
    jne .fail
.fits:
    mov rdi, [rsp+LA_OUT]
    COPYB rdi, rsp, Lin_size
    mov eax, 1
    PLEAVE
.fail:
    xor eax, eax
    PLEAVE

; bool lin_scale(Lin *out, const Lin *a, __int128 k)
;   out = k*a, by way of lin_addmul from zero.   rdi = out, rsi = a, rdx:rcx = k
;   frame: [rsp] the zero Lin
lin_scale:
    push rbp
    mov rbp, rsp
    sub rsp, Lin_size
    mov r8, rcx                       ; k in rcx:r8 for lin_addmul
    mov rcx, rdx
    mov rdx, rsi                      ; b = a
    ZEROB rsp, Lin_size
    mov rsi, rsp                      ; a = 0
    call lin_addmul
    leave
    ret

; bool lin_neg(Lin *out, const Lin *a)      out = -a: lin_scale(out, a, -1)
lin_neg:
    mov rdx, -1
    mov rcx, -1
    jmp lin_scale

; bool lin_same(const Lin *a, const Lin *b)       rdi = a, rsi = b; ecx = i
lin_same:
    mov eax, [rdi+Lin.n]
    cmp eax, [rsi+Lin.n]
    jne .no
    mov rdx, [rdi+Lin.c]
    cmp rdx, [rsi+Lin.c]
    jne .no
    mov rdx, [rdi+Lin.c+8]
    cmp rdx, [rsi+Lin.c+8]
    jne .no
    xor ecx, ecx
.loop:
    cmp ecx, eax
    jge .yes
    mov edx, [rdi+Lin.sym+rcx*4]
    cmp edx, [rsi+Lin.sym+rcx*4]
    jne .no
    mov rdx, [rdi+Lin.coef+rcx*8]
    cmp rdx, [rsi+Lin.coef+rcx*8]
    jne .no
    inc ecx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; bool lin_has_sym(const Lin *a, int s)        rdi = a, esi = s; ecx = i
lin_has_sym:
    mov edx, [rdi+Lin.n]
    xor ecx, ecx
.loop:
    cmp ecx, edx
    jge .no
    cmp [rdi+Lin.sym+rcx*4], esi
    je .yes
    inc ecx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; bool int_in(const int *arr, int n, int s)    is s among arr[0..n)?
;   rdi = arr, esi = n, edx = s; ecx = index
int_in:
    xor ecx, ecx
.loop:
    cmp ecx, esi
    jge .no
    cmp [rdi+rcx*4], edx
    je .yes
    inc ecx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; ======================================================================== deciding: do these inequalities contradict?

; void lv_push(LinVec *v, const Lin *l)
;   Appends a copy of *l; the array starts at 32 and doubles, with realloc.
;   rbx = v, r12 = l
lv_push:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx+LV.n]
    cmp eax, [rbx+LV.cap]
    jne .room
    mov eax, [rbx+LV.cap]
    add eax, eax
    jne .sized
    mov eax, 32
.sized:
    mov [rbx+LV.cap], eax
    mov rdi, [rbx+LV.v]
    mov esi, eax
    shl rsi, 7                        ; * sizeof(Lin)
    call realloc
    mov [rbx+LV.v], rax
    test rax, rax
    jne .room
    STRLIT rdi, "out of memory"
    xor eax, eax
    call fatal
.room:
    movsxd rax, dword [rbx+LV.n]
    shl rax, 7
    add rax, [rbx+LV.v]
    COPYB rax, r12, Lin_size
    inc dword [rbx+LV.n]
    pop r13
    pop r12
    pop rbx
    ret

; bool fm_unsat(LinVec *w)
;   Each row means row >= 0 over whole numbers. Fourier-Motzkin elimination with
;   rounding (each row is divided by the gcd of its coefficients, the constant
;   rounded down); true only when the rows certainly cannot all hold.
;   rbx = w, r12d = round / scratch, r13d = i, r14d = j / k, r15d = m
;   frame:
FM_L      equ 0          ; Lin l: the row being normalised
FM_A      equ 128        ; Lin a: scaled positive row
FM_R      equ 256        ; Lin r: combined row
FM_NW     equ 384        ; LinVec nw
FM_SYMS   equ 400        ; int syms[512]
FM_POS    equ 2448       ; int pos[512]
FM_NEG    equ 4496       ; int neg[512]
FM_ROUND  equ 6544       ; int round
FM_NS     equ 6548       ; int ns
FM_BEST   equ 6552       ; int best
FM_CP     equ 6560       ; int64_t cp
FM_COST   equ 6568       ; long bestcost
FM_G      equ 6576       ; gcd of the row's coefficients
FM_SIZE   equ 6592
fm_unsat:
    PENTER FM_SIZE
    mov rbx, rdi
    mov dword [rsp+FM_ROUND], 0
.round:
    cmp dword [rsp+FM_ROUND], 80
    jge .false
    ; ---- normalise the rows and merge those that differ only in the constant
    xor r15d, r15d                    ; m = 0
    xor r13d, r13d                    ; i = 0
.norm_loop:
    cmp r13d, [rbx+LV.n]
    jge .norm_done
    movsxd rax, r13d
    shl rax, 7
    add rax, [rbx+LV.v]
    lea rdi, [rsp+FM_L]
    COPYB rdi, rax, Lin_size          ; l = w->v[i]
    cmp dword [rsp+FM_L+Lin.n], 0
    jne .has_terms
    cmp qword [rsp+FM_L+Lin.c+8], 0
    jl .true                          ; a constant row below zero
    jmp .norm_next
.has_terms:
    ; g = gcd of |coef[k]|, worked in 64 bits (coefficients stay within 2^60)
    xor ecx, ecx                      ; g
    xor r14d, r14d
.gcd_terms:
    cmp r14d, [rsp+FM_L+Lin.n]
    jge .gcd_done
    mov rax, [rsp+FM_L+Lin.coef+r14*8]
    mov rdx, rax                      ; b = |coef|
    neg rdx
    cmovs rdx, rax
    mov rax, rcx                      ; a = g
.euclid:
    test rdx, rdx
    je .euclid_done
    mov rsi, rdx
    xor edx, edx
    div rsi                           ; rdx = a % b
    mov rax, rsi                      ; a = b, b = remainder
    jmp .euclid
.euclid_done:
    mov rcx, rax
    inc r14d
    jmp .gcd_terms
.gcd_done:
    mov [rsp+FM_G], rcx
    cmp rcx, 1
    jle .no_divide
    xor r14d, r14d
.div_terms:
    cmp r14d, [rsp+FM_L+Lin.n]
    jge .div_c
    mov rax, [rsp+FM_L+Lin.coef+r14*8]
    cqo
    idiv qword [rsp+FM_G]
    mov [rsp+FM_L+Lin.coef+r14*8], rax
    inc r14d
    jmp .div_terms
.div_c:
    mov rdi, [rsp+FM_L+Lin.c]
    mov rsi, [rsp+FM_L+Lin.c+8]
    mov rdx, [rsp+FM_G]
    call floordiv128
    mov [rsp+FM_L+Lin.c], rax
    mov [rsp+FM_L+Lin.c+8], rdx
.no_divide:
    ; a row among the first m with the same terms keeps the smaller constant
    xor r14d, r14d                    ; j
.dup_loop:
    cmp r14d, r15d
    jge .not_dup
    movsxd rax, r14d
    shl rax, 7
    add rax, [rbx+LV.v]               ; o = &w->v[j]
    mov ecx, [rax+Lin.n]
    cmp ecx, [rsp+FM_L+Lin.n]
    jne .dup_next
    xor edx, edx
.dup_cmp:
    cmp edx, ecx
    jge .dup_same
    mov esi, [rax+Lin.sym+rdx*4]
    cmp esi, [rsp+FM_L+Lin.sym+rdx*4]
    jne .dup_next
    mov rsi, [rax+Lin.coef+rdx*8]
    cmp rsi, [rsp+FM_L+Lin.coef+rdx*8]
    jne .dup_next
    inc edx
    jmp .dup_cmp
.dup_same:
    ; if (l.c < o->c) o->c = l.c
    mov rcx, [rsp+FM_L+Lin.c]
    mov rdx, [rsp+FM_L+Lin.c+8]
    cmp rcx, [rax+Lin.c]
    mov rsi, rdx
    sbb rsi, [rax+Lin.c+8]
    jge .norm_next
    mov [rax+Lin.c], rcx
    mov [rax+Lin.c+8], rdx
    jmp .norm_next
.dup_next:
    inc r14d
    jmp .dup_loop
.not_dup:
    movsxd rax, r15d
    shl rax, 7
    add rax, [rbx+LV.v]
    lea rcx, [rsp+FM_L]
    COPYB rax, rcx, Lin_size          ; w->v[m++] = l
    inc r15d
.norm_next:
    inc r13d
    jmp .norm_loop
.norm_done:
    mov [rbx+LV.n], r15d
    test r15d, r15d
    je .false
    ; ---- choose the symbol that creates the fewest new rows
    mov dword [rsp+FM_NS], 0
    xor r13d, r13d                    ; i
.cnt_rows:
    cmp r13d, r15d
    jge .cnt_done
    movsxd r12, r13d
    shl r12, 7
    add r12, [rbx+LV.v]               ; r12 = &w->v[i]
    xor r14d, r14d                    ; k
.cnt_terms:
    cmp r14d, [r12+Lin.n]
    jge .cnt_next_row
    mov edx, [r12+Lin.sym+r14*4]      ; s
    xor ecx, ecx                      ; q
.cnt_find:
    cmp ecx, [rsp+FM_NS]
    jge .cnt_new
    cmp [rsp+FM_SYMS+rcx*4], edx
    je .cnt_have
    inc ecx
    jmp .cnt_find
.cnt_new:
    cmp ecx, 512
    je .cnt_next_term                 ; no room left: the symbol is not counted
    inc dword [rsp+FM_NS]
    mov [rsp+FM_SYMS+rcx*4], edx
    mov dword [rsp+FM_POS+rcx*4], 0
    mov dword [rsp+FM_NEG+rcx*4], 0
.cnt_have:
    cmp qword [r12+Lin.coef+r14*8], 0
    jle .cnt_neg
    inc dword [rsp+FM_POS+rcx*4]
    jmp .cnt_next_term
.cnt_neg:
    inc dword [rsp+FM_NEG+rcx*4]
.cnt_next_term:
    inc r14d
    jmp .cnt_terms
.cnt_next_row:
    inc r13d
    jmp .cnt_rows
.cnt_done:
    mov dword [rsp+FM_BEST], -1
    xor ecx, ecx
.cost_loop:
    cmp ecx, [rsp+FM_NS]
    jge .cost_done
    movsxd rax, dword [rsp+FM_POS+rcx*4]
    movsxd rdx, dword [rsp+FM_NEG+rcx*4]
    mov rsi, rax
    imul rsi, rdx
    sub rsi, rax
    sub rsi, rdx                      ; cost = pos*neg - pos - neg
    cmp dword [rsp+FM_BEST], 0
    jl .cost_take
    cmp rsi, [rsp+FM_COST]
    jge .cost_next
.cost_take:
    mov eax, [rsp+FM_SYMS+rcx*4]
    mov [rsp+FM_BEST], eax
    mov [rsp+FM_COST], rsi
.cost_next:
    inc ecx
    jmp .cost_loop
.cost_done:
    cmp dword [rsp+FM_BEST], 0
    jl .false
    ; ---- the rows without the symbol, then every positive/negative pair combined
    mov qword [rsp+FM_NW+LV.v], 0
    mov qword [rsp+FM_NW+LV.n], 0
    xor r13d, r13d
.keep_loop:
    cmp r13d, r15d
    jge .keep_done
    movsxd r12, r13d
    shl r12, 7
    add r12, [rbx+LV.v]
    mov rdi, r12
    mov esi, [rsp+FM_BEST]
    call lin_has_sym
    test al, al
    jne .keep_next
    lea rdi, [rsp+FM_NW]
    mov rsi, r12
    call lv_push
.keep_next:
    inc r13d
    jmp .keep_loop
.keep_done:
    xor r13d, r13d                    ; i: rows where best has a positive coefficient
.pos_loop:
    cmp r13d, r15d
    jge .pairs_done
    movsxd r12, r13d
    shl r12, 7
    add r12, [rbx+LV.v]               ; p
    mov rdi, r12
    mov esi, [rsp+FM_BEST]
    call best_coef
    mov [rsp+FM_CP], rax
    test rax, rax
    jle .pos_next
    xor r14d, r14d                    ; j: rows where it is negative
.neg_loop:
    cmp r14d, r15d
    jge .pos_next
    movsxd rdi, r14d
    shl rdi, 7
    add rdi, [rbx+LV.v]               ; ng
    mov esi, [rsp+FM_BEST]
    call best_coef
    test rax, rax
    jns .neg_next
    ; a = p * -cn;  r = a + cp * ng
    neg rax
    mov rdx, rax
    xor ecx, ecx                      ; -cn > 0
    lea rdi, [rsp+FM_A]
    mov rsi, r12
    call lin_scale
    test al, al
    je .neg_next
    movsxd rdx, r14d
    shl rdx, 7
    add rdx, [rbx+LV.v]
    lea rdi, [rsp+FM_R]
    lea rsi, [rsp+FM_A]
    mov rcx, [rsp+FM_CP]
    xor r8d, r8d                      ; cp > 0
    call lin_addmul
    test al, al
    je .neg_next
    lea rdi, [rsp+FM_NW]
    lea rsi, [rsp+FM_R]
    call lv_push
    cmp dword [rsp+FM_NW+LV.n], 900
    jle .neg_next
    mov rdi, [rsp+FM_NW+LV.v]         ; too many rows: give up
    call free
    jmp .false
.neg_next:
    inc r14d
    jmp .neg_loop
.pos_next:
    inc r13d
    jmp .pos_loop
.pairs_done:
    mov rdi, [rbx+LV.v]
    call free
    mov rax, [rsp+FM_NW+LV.v]
    mov [rbx+LV.v], rax
    mov rax, [rsp+FM_NW+LV.n]
    mov [rbx+LV.n], rax               ; n and cap together
    inc dword [rsp+FM_ROUND]
    jmp .round
.true:
    mov eax, 1
    PLEAVE
.false:
    xor eax, eax
    PLEAVE

; int64_t best_coef(const Lin *row, int best)
;   fm_unsat's helper: the coefficient of symbol `best` in the row (0 if absent;
;   the last one found, as in the C).   rdi = row, esi = best, ecx = q
best_coef:
    xor eax, eax
    xor ecx, ecx
.loop:
    cmp ecx, [rdi+Lin.n]
    jge .done
    cmp [rdi+Lin.sym+rcx*4], esi
    jne .next
    mov rax, [rdi+Lin.coef+rcx*8]
.next:
    inc ecx
    jmp .loop
.done:
    ret

; ======================================================================== what is known at a point in the program

; State st_copy(const State *s)
;   A copy that shares the fact lists (they are persistent) and has its own
;   bindings, with room for 8 more.   rdi = out, rsi = s
;   rbx = out, r12 = s->env, r13d = s->nenv
st_copy:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov rax, [rsi+St.facts]
    mov [rbx+St.facts], rax
    mov rax, [rsi+St.diseq]
    mov [rbx+St.diseq], rax
    mov rax, [rsi+St.dead]
    mov [rbx+St.dead], rax
    mov r12, [rsi+St.env]
    mov r13d, [rsi+St.nenv]
    mov [rbx+St.nenv], r13d
    lea eax, [r13+8]
    mov [rbx+St.capenv], eax
    imul rdi, rax, Bind_size
    call xalloc
    mov [rbx+St.env], rax
    test r13d, r13d
    je .done
    mov rdi, rax
    mov rsi, r12
    imul rdx, r13, Bind_size
    call memcpy
.done:
    mov rax, rbx
    pop r13
    pop r12
    pop rbx
    ret

; void push_node(FactNode **head, const Lin *l)
;   Puts a new node holding *l in front of the list *head, one deeper than it.
;   rbx = head, r12 = l
push_node:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov edi, FN_size
    call xalloc
    COPYB rax, r12, Lin_size
    mov rcx, [rbx]
    mov [rax+FN.next], rcx
    mov edx, 1
    test rcx, rcx
    je .depth
    mov edx, [rcx+FN.depth]
    inc edx
.depth:
    mov [rax+FN.depth], edx
    mov [rbx], rax
    pop r13
    pop r12
    pop rbx
    ret

; void add_fact(State *st, const Lin *l)       records l >= 0
;   A constant row is not kept: below zero it makes the point unreachable.
;   rdi = st, rsi = l
add_fact:
    cmp dword [rsi+Lin.n], 0
    jne .keep
    cmp qword [rsi+Lin.c+8], 0
    jge .ret
    mov byte [rdi+St.dead], 1
.ret:
    ret
.keep:
    lea rdi, [rdi+St.facts]
    jmp push_node

; void add_diseq(State *st, const Lin *l)      records l != 0
;   rdi = st, rsi = l
add_diseq:
    cmp dword [rsi+Lin.n], 0
    jne .keep
    mov rax, [rsi+Lin.c]
    or rax, [rsi+Lin.c+8]
    jne .ret
    mov byte [rdi+St.dead], 1
.ret:
    ret
.keep:
    lea rdi, [rdi+St.diseq]
    jmp push_node

; void add_ge(State *st, const Lin *a, const Lin *b, __int128 k)     records a - b >= k
;   rdi = st, rsi = a, rdx = b, rcx:r8 = k
;   rbx = st; frame: [rsp] d, [rsp+128] k
add_ge:
    PENTER 144
    mov rbx, rdi
    mov [rsp+128], rcx
    mov [rsp+136], r8
    lea rdi, [rsp]
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    test al, al
    je .done
    mov rax, [rsp+128]
    sub [rsp+Lin.c], rax
    mov rax, [rsp+136]
    sbb [rsp+Lin.c+8], rax
    mov rdi, rbx
    lea rsi, [rsp]
    call add_fact
.done:
    PLEAVE

; bool key_same(const Key *a, const Key *b)     rdi = a, rsi = b; ecx = i
key_same:
    mov rax, [rdi+Key.root]
    cmp rax, [rsi+Key.root]
    jne .no
    mov edx, [rdi+Key.nf]
    cmp edx, [rsi+Key.nf]
    jne .no
.cmp:                                 ; edx = how many steps to compare
    xor ecx, ecx
.loop:
    cmp ecx, edx
    jge .yes
    mov eax, [rdi+Key.f+rcx*4]
    cmp eax, [rsi+Key.f+rcx*4]
    jne .no
    inc ecx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; bool key_under(const Key *k, const Key *prefix)   does k start with prefix?
;   rdi = k, rsi = prefix
key_under:
    mov rax, [rdi+Key.root]
    cmp rax, [rsi+Key.root]
    jne key_same.no
    mov edx, [rsi+Key.nf]
    cmp [rdi+Key.nf], edx
    jl key_same.no
    jmp key_same.cmp

; Bind *bind_find(State *st, const Key *k)
;   rdi = st, rsi = k.   rbx = st, r12 = k, r13d = i
bind_find:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    xor r13d, r13d
.loop:
    cmp r13d, [rbx+St.nenv]
    jge .none
    imul rdi, r13, Bind_size
    add rdi, [rbx+St.env]
    mov rsi, r12
    call key_same
    test al, al
    jne .found
    inc r13d
    jmp .loop
.found:
    imul rax, r13, Bind_size
    add rax, [rbx+St.env]
    jmp .done
.none:
    xor eax, eax
.done:
    pop r13
    pop r12
    pop rbx
    ret

; void bind_set(State *st, const Key *k, const Lin *val, bool is_len, bool heap)
;   rdi = st, rsi = k, rdx = val, ecx = is_len, r8d = heap
;   rbx = st, r12 = k, r13 = val, r14d = is_len, r15d = heap; [rsp] = new capacity
bind_set:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    movzx r14d, cl
    movzx r15d, r8b
    call bind_find
    test rax, rax
    jne .set
    mov eax, [rbx+St.nenv]
    cmp eax, [rbx+St.capenv]
    jne .room
    mov eax, [rbx+St.capenv]          ; nc = capenv ? capenv * 2 : 16
    add eax, eax
    jne .grow
    mov eax, 16
.grow:
    mov [rsp], eax
    imul rdi, rax, Bind_size
    call xalloc
    movsxd rdx, dword [rbx+St.nenv]
    mov rsi, [rbx+St.env]
    mov [rbx+St.env], rax
    test edx, edx
    je .grown
    mov rdi, rax
    imul rdx, rdx, Bind_size
    call memcpy
.grown:
    mov eax, [rsp]
    mov [rbx+St.capenv], eax
.room:
    movsxd rax, dword [rbx+St.nenv]
    inc dword [rbx+St.nenv]
    imul rax, rax, Bind_size
    add rax, [rbx+St.env]
    movdqu xmm0, [r12]
    movdqu [rax+Bind.key], xmm0
    mov rcx, [r12+16]
    mov [rax+Bind.key+16], rcx
.set:
    lea rcx, [rax+Bind.val]
    COPYB rcx, r13, Lin_size
    mov [rax+Bind.is_len], r14b
    mov [rax+Bind.heap], r15b
    PLEAVE

; The bindings are filtered in place by keep_binds: it keeps, in order, those for
; which a test says "keep". The tests take (Bind *b, void *arg) and return al.
;
; void keep_binds(State *st, bool (*keep)(Bind *, void *), void *arg)
;   rdi = st, rsi = keep, rdx = arg
;   rbx = st, r12 = keep, r13 = arg, r14d = i, r15d = m
keep_binds:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    xor r14d, r14d
    xor r15d, r15d
.loop:
    cmp r14d, [rbx+St.nenv]
    jge .done
    imul rdi, r14, Bind_size
    add rdi, [rbx+St.env]
    mov rsi, r13
    call r12
    test al, al
    je .next
    cmp r15d, r14d
    je .same_place
    imul rsi, r14, Bind_size
    add rsi, [rbx+St.env]
    imul rdi, r15, Bind_size
    add rdi, [rbx+St.env]
    COPYB rdi, rsi, Bind_size
.same_place:
    inc r15d
.next:
    inc r14d
    jmp .loop
.done:
    mov [rbx+St.nenv], r15d
    PLEAVE

; keep test of forget_under: the key is not under the prefix (arg = Key *)
;   rdi = b (its key is at offset 0), rsi = prefix
keep_not_under:
    call key_under
    xor eax, 1
    ret

; keep test of forget_root: the key's root is not arg (a CVar *)
keep_not_root:
    xor eax, eax
    cmp [rdi+Bind.key+Key.root], rsi
    setne al
    ret

; keep test of clobber_heap: the binding is not reached through an object
keep_not_heap:
    movzx eax, byte [rdi+Bind.heap]
    xor eax, 1
    ret

; void forget_under(State *st, const Key *prefix)    rdi = st, rsi = prefix
forget_under:
    mov rdx, rsi
    lea rsi, [keep_not_under]
    jmp keep_binds

; void forget_root(State *st, CVar *root)            rdi = st, rsi = root
forget_root:
    mov rdx, rsi
    lea rsi, [keep_not_root]
    jmp keep_binds

; void clobber_heap(State *st)
;   Anything reachable through an object may have been changed by code we did not
;   follow.   rdi = st
clobber_heap:
    xor edx, edx
    lea rsi, [keep_not_heap]
    jmp keep_binds

; bool key_mentions_field(const Key *k, Type *cls, int idx)
;   Does this path go through field `idx` of an object that could be of class cls?
;   rdi = k, rsi = cls, edx = idx
;   rbx = k, r12 = cls, r13d = idx, r14d = i, r15 = t
key_mentions_field:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov rax, [rbx+Key.root]
    mov r15, [rax+CVar.type]
    xor r14d, r14d
.loop:
    cmp r14d, [rbx+Key.nf]
    jge .no
    test r15, r15
    je .yes
    mov ecx, [rbx+Key.f+r14*4]        ; f
    cmp ecx, -2
    jne .not_opt_step
    cmp dword [r15+Type.kind], TY_OPT
    jne .next
    mov r15, [r15+Type.elem]
    jmp .next
.not_opt_step:
.unwrap:
    cmp dword [r15+Type.kind], TY_OPT
    jne .unwrapped
    mov r15, [r15+Type.elem]
    jmp .unwrap
.unwrapped:
    cmp ecx, 1000
    jl .field
    cmp dword [r15+Type.kind], TY_TUPLE
    jne .yes
    sub ecx, 1000
    cmp ecx, [r15+Type.nargs]
    jge .yes
    mov rax, [r15+Type.args]
    mov r15, [rax+rcx*8]
    jmp .next
.field:
    mov eax, [r15+Type.kind]
    cmp eax, TY_CLASS
    je .class
    cmp eax, TY_STRUCT
    jne .yes
    jmp .info
.class:
    cmp ecx, r13d
    jne .info
    mov rdi, r15
    mov rsi, r12
    call class_is_subclass
    test al, al
    jne .yes
    mov rdi, r12
    mov rsi, r15
    call class_is_subclass
    test al, al
    jne .yes
.info:
    mov rdi, r15
    call type_info
    mov ecx, [rbx+Key.f+r14*4]
    test ecx, ecx
    js .yes
    cmp ecx, [rax+TypeInfo.nfields]
    jge .yes
    imul rcx, rcx, Field_size
    add rcx, [rax+TypeInfo.fields]
    mov r15, [rcx+Field.type]
.next:
    inc r14d
    jmp .loop
.yes:
    mov eax, 1
    PLEAVE
.no:
    xor eax, eax
    PLEAVE

; keep test of clobber_written: not (heap and mentions the field)
;   arg = the CE_FIELD expression written through
keep_field_untouched:
    push rbx
    cmp byte [rdi+Bind.heap], 0
    je .keep
    mov rax, [rsi+CExpr.a]
    mov edx, [rsi+CExpr.index]
    mov rsi, [rax+CExpr.type]
    call key_mentions_field           ; rdi = &b->key
    xor eax, 1
    pop rbx
    ret
.keep:
    mov eax, 1
    pop rbx
    ret

; void clobber_written(State *st, CExpr *place)
;   A place reached through an object was changed. Other names for the same object
;   now read differently, but only in that field.   rdi = st, rsi = place
;   rbx = st, r12 = q
clobber_written:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
.walk:
    test r12, r12
    je .all
    mov eax, [r12+CExpr.kind]
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .down
    cmp eax, CE_MAP_GET
    je .down
    cmp eax, CE_TUPLE_GET
    je .down
    cmp eax, CE_OPT_GET
    je .down
    cmp eax, CE_UPCAST
    je .down
    cmp eax, CE_DOWNCAST
    je .down
    jmp .all
.field:
    mov rax, [r12+CExpr.a]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_CLASS
    jne .down
    mov rdi, rbx
    lea rsi, [keep_field_untouched]
    mov rdx, r12
    call keep_binds
    jmp .done
.down:
    mov r12, [r12+CExpr.a]
    jmp .walk
.all:
    mov rdi, rbx
    call clobber_heap
.done:
    pop r13
    pop r12
    pop rbx
    ret

; bool call_changes_objects(CExpr *e)
;   Can running this call change a field of any object?   rdi = e
call_changes_objects:
    mov eax, 1
    cmp byte [effects_known], 0
    je .ret
    mov rcx, [rdi+CExpr.fn]
    test rcx, rcx
    je .ret
    cmp dword [rdi+CExpr.kind], CE_CALL
    jne .ret
    test dword [rcx+Func.effects], EFF_HEAP
    setne al
.ret:
    ret

; bool int_like(Type *t)      a whole number or a char      rdi = t
int_like:
    push rbx
    mov rbx, rdi
    call type_is_int
    test al, al
    jne .yes
    cmp dword [rbx+Type.kind], TY_CHAR
    sete al
    pop rbx
    ret
.yes:
    mov eax, 1
    pop rbx
    ret

; bool seq_like(Type *t)      a list or a string: has a length      rdi = t
seq_like:
    mov ecx, [rdi+Type.kind]
    xor eax, eax
    cmp ecx, TY_LIST
    je .yes
    cmp ecx, TY_STRING
    jne .ret
.yes:
    mov eax, 1
.ret:
    ret

; bool type_range(Type *t, __int128 out[2])
;   The smallest and largest value of a whole-number type (out[0] = lo, out[1] = hi).
;   rdi = t, rsi = out
type_range:
    mov ecx, [rdi+Type.kind]
    cmp ecx, TY_I8
    je .i8
    cmp ecx, TY_I16
    je .i16
    cmp ecx, TY_I32
    je .i32
    cmp ecx, TY_U8
    je .u8
    cmp ecx, TY_U16
    je .u16
    cmp ecx, TY_U32
    je .u32
    cmp ecx, TY_U64
    je .u64
    cmp ecx, TY_CHAR
    je .char
    cmp ecx, TY_INT
    je .int
    xor eax, eax
    ret
.i8:
    mov rax, -128
    mov rdx, 127
    jmp .store
.i16:
    mov rax, -32768
    mov rdx, 32767
    jmp .store
.i32:
    mov rax, -2147483648
    mov rdx, 2147483647
    jmp .store
.u8:
    xor eax, eax
    mov edx, 255
    jmp .store
.u16:
    xor eax, eax
    mov edx, 65535
    jmp .store
.u32:
    xor eax, eax
    mov edx, 0xFFFFFFFF
    jmp .store
.char:
    xor eax, eax
    mov edx, 0x10FFFF
    jmp .store
.int:
    mov rax, 0x8000000000000000
    mov rdx, 0x7FFFFFFFFFFFFFFF
.store:                               ; rax = lo, rdx = hi, both fit 64 signed bits
    mov [rsi], rax
    sar rax, 63
    mov [rsi+8], rax
    mov [rsi+16], rdx
    sar rdx, 63
    mov [rsi+24], rdx
    mov eax, 1
    ret
.u64:                                 ; 0 .. 2^64 - 1
    xor eax, eax
    mov [rsi], rax
    mov [rsi+8], rax
    mov qword [rsi+16], -1
    mov [rsi+24], rax
    mov eax, 1
    ret

; Val fresh_val(State *st, Type *t)
;   A new unknown value of type t, with what its type alone guarantees.
;   rdi = out (Val), rsi = st, rdx = t
;   rbx = out, r12 = st, r13 = t; frame: [rsp] Lin a/b, [rsp+128] lo, hi
fresh_val:
    PENTER 160
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    ZEROB rbx, Val_size
    mov rdi, r13
    call int_like
    test al, al
    jne .int
    mov rdi, r13
    call seq_like
    test al, al
    jne .seq
    jmp .done
.int:
    call .new_sym
    mov rdi, r13
    lea rsi, [rsp+128]
    call type_range
    test al, al
    je .done
    ; a = v - lo >= 0
    lea rdi, [rsp]
    lea rsi, [rbx+Val.lin]
    COPYB rdi, rsi, Lin_size
    mov rax, [rsp+128]
    sub [rsp+Lin.c], rax
    mov rax, [rsp+136]
    sbb [rsp+Lin.c+8], rax
    mov rdi, r12
    lea rsi, [rsp]
    call add_fact
    ; b = hi - v >= 0
    lea rdi, [rsp]
    lea rsi, [rbx+Val.lin]
    call lin_neg
    mov rax, [rsp+144]
    add [rsp+Lin.c], rax
    mov rax, [rsp+152]
    adc [rsp+Lin.c+8], rax
    mov rdi, r12
    lea rsi, [rsp]
    call add_fact
    jmp .done
.seq:
    call .new_sym
    mov rdi, r12                      ; v >= 0
    lea rsi, [rbx+Val.lin]
    call add_fact
    lea rdi, [rsp]                    ; LEN_MAX - v >= 0
    lea rsi, [rbx+Val.lin]
    call lin_neg
    mov rax, LEN_MAX
    add [rsp+Lin.c], rax
    adc qword [rsp+Lin.c+8], 0
    mov rdi, r12
    lea rsi, [rsp]
    call add_fact
.done:
    mov rax, rbx
    PLEAVE
.new_sym:                             ; v.has = true; v.lin = lin_sym(fresh_sym())
    mov byte [rbx+Val.has], 1
    call fresh_sym
    lea rdi, [rbx+Val.lin]
    mov esi, eax
    jmp lin_sym

; ======================================================================== asking: does the state guarantee g >= 0 ?

; bool lin_hits(const Lin *l, const int *rel, int nrel)
;   Does l mention one of the symbols rel[0..nrel)?
;   rdi = l, rsi = rel, edx = nrel;  rbx = l, r12 = rel, r13d = nrel, r14d = k
lin_hits:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    xor r14d, r14d
.loop:
    cmp r14d, [rbx+Lin.n]
    jge .no
    mov rdi, r12
    mov esi, r13d
    mov edx, [rbx+Lin.sym+r14*4]
    call int_in
    test al, al
    jne .yes
    inc r14d
    jmp .loop
.yes:
    mov eax, 1
    PLEAVE
.no:
    xor eax, eax
    PLEAVE

; bool entails_raw(State *st, const Lin *goal, bool use_diseq)
;   Is goal >= 0 certain here? Adds the negation goal <= -1 to the facts connected
;   to the goal through shared symbols and asks fm_unsat whether that contradicts.
;   With use_diseq, a fact t != 0 is used too where t >= 0 or t <= 0 is known.
;   rdi = st, rsi = goal, edx = use_diseq
;   rbx = st, r12 = fact node, r13d = idx / tried, r14 = used, r15d = nrel
ER_NEG    equ 0           ; Lin neg
ER_M      equ 128         ; Lin m
ER_T      equ 256         ; Lin t
ER_W      equ 384         ; LinVec w
ER_REL    equ 400         ; int rel[256]
ER_DIS    equ 1424        ; use_diseq
ER_PASS   equ 1428        ; pass
ER_GREW   equ 1432        ; grew
ER_K      equ 1436        ; k
ER_GOAL   equ 1440
ER_SIZE   equ 1448
entails_raw:
    PENTER ER_SIZE
    mov rbx, rdi
    mov [rsp+ER_GOAL], rsi
    mov [rsp+ER_DIS], edx
    cmp byte [rbx+St.dead], 0
    jne .true
    cmp dword [rsi+Lin.n], 0
    jne .terms
    cmp qword [rsi+Lin.c+8], 0        ; a constant: goal->c >= 0
    jge .true
    jmp .false
.terms:
    inc qword [nqueries]
    lea rdi, [rsp+ER_NEG]
    call lin_neg
    test al, al
    je .false
    sub qword [rsp+ER_NEG+Lin.c], 1
    sbb qword [rsp+ER_NEG+Lin.c+8], 0
    ; rel = the goal's symbols
    xor r15d, r15d
.rel_init:
    cmp r15d, [rsp+ER_NEG+Lin.n]
    jge .rel_done
    mov eax, [rsp+ER_NEG+Lin.sym+r15*4]
    mov [rsp+ER_REL+r15*4], eax
    inc r15d
    jmp .rel_init
.rel_done:
    mov qword [rsp+ER_W+LV.v], 0
    mov qword [rsp+ER_W+LV.n], 0
    lea rdi, [rsp+ER_W]
    lea rsi, [rsp+ER_NEG]
    call lv_push
    ; used = calloc(nf + 1, 1)
    xor edi, edi
    mov rax, [rbx+St.facts]
.count:
    test rax, rax
    je .counted
    inc edi
    mov rax, [rax+FN.next]
    jmp .count
.counted:
    inc edi
    mov esi, 1
    call calloc
    mov r14, rax
    mov dword [rsp+ER_PASS], 0
.pass:
    cmp dword [rsp+ER_PASS], 5
    jge .gathered
    mov dword [rsp+ER_GREW], 0
    xor r13d, r13d                    ; idx
    mov r12, [rbx+St.facts]
.fact:
    test r12, r12
    je .pass_done
    cmp byte [r14+r13], 0
    jne .fact_next
    cmp dword [rsp+ER_W+LV.n], 220
    jg .fact_next
    mov rdi, r12
    lea rsi, [rsp+ER_REL]
    mov edx, r15d
    call lin_hits
    test al, al
    je .fact_next
    mov byte [r14+r13], 1
    lea rdi, [rsp+ER_W]
    mov rsi, r12
    call lv_push
    mov dword [rsp+ER_GREW], 1
    ; its other symbols are connected too
    mov dword [rsp+ER_K], 0
.add_rel:
    mov ecx, [rsp+ER_K]
    cmp ecx, [r12+Lin.n]
    jge .fact_next
    lea rdi, [rsp+ER_REL]
    mov esi, r15d
    mov edx, [r12+Lin.sym+rcx*4]
    call int_in
    test al, al
    jne .add_rel_next
    cmp r15d, 256
    jge .add_rel_next
    mov ecx, [rsp+ER_K]
    mov eax, [r12+Lin.sym+rcx*4]
    mov [rsp+ER_REL+r15*4], eax
    inc r15d
.add_rel_next:
    inc dword [rsp+ER_K]
    jmp .add_rel
.fact_next:
    mov r12, [r12+FN.next]
    inc r13d
    jmp .fact
.pass_done:
    cmp dword [rsp+ER_GREW], 0
    je .gathered
    inc dword [rsp+ER_PASS]
    jmp .pass
.gathered:
    mov rdi, r14
    call free
    cmp dword [rsp+ER_DIS], 0
    je .decide
    xor r13d, r13d                    ; tried
    mov r12, [rbx+St.diseq]
.diseq:
    test r12, r12
    je .decide
    cmp r13d, 6
    jge .decide
    mov rdi, r12
    lea rsi, [rsp+ER_REL]
    mov edx, r15d
    call lin_hits
    test al, al
    je .diseq_next
    inc r13d
    ; t != 0 together with t >= 0 gives t >= 1 (and likewise below zero)
    lea rdi, [rsp+ER_M]
    mov rsi, r12
    call lin_neg
    mov rdi, rbx
    mov rsi, r12
    xor edx, edx
    call entails_raw
    test al, al
    je .try_below
    lea rdi, [rsp+ER_T]
    COPYB rdi, r12, Lin_size
    sub qword [rsp+ER_T+Lin.c], 1
    sbb qword [rsp+ER_T+Lin.c+8], 0
    lea rdi, [rsp+ER_W]
    lea rsi, [rsp+ER_T]
    call lv_push
    jmp .diseq_next
.try_below:
    mov rdi, rbx
    lea rsi, [rsp+ER_M]
    xor edx, edx
    call entails_raw
    test al, al
    je .diseq_next
    sub qword [rsp+ER_M+Lin.c], 1
    sbb qword [rsp+ER_M+Lin.c+8], 0
    lea rdi, [rsp+ER_W]
    lea rsi, [rsp+ER_M]
    call lv_push
.diseq_next:
    mov r12, [r12+FN.next]
    jmp .diseq
.decide:
    lea rdi, [rsp+ER_W]
    call fm_unsat
    movzx r12d, al
    mov rdi, [rsp+ER_W+LV.v]
    call free
    mov eax, r12d
    PLEAVE
.true:
    mov eax, 1
    PLEAVE
.false:
    xor eax, eax
    PLEAVE

; bool entails(State *st, const Lin *goal)
;   Is goal >= 0 certain here? A question the facts cannot answer is remembered
;   in `missing`.   rdi = st, rsi = goal;  rbx = st, r12 = goal
entails:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov edx, 1
    call entails_raw
    test al, al
    jne .ret
    mov word [missing+Missing.set], 0x0001      ; set = true, ne = false
    COPYB missing+Missing.goal, r12, Lin_size
    mov [missing+Missing.st], rbx
    xor eax, eax
.ret:
    add rsp, 8
    pop r12
    pop rbx
    ret

; bool ent_ge(State *st, const Lin *a, const Lin *b, __int128 k)     a - b >= k ?
;   rdi = st, rsi = a, rdx = b, rcx:r8 = k
;   rbx = st; frame: [rsp] d, [rsp+128] k
ent_ge:
    PENTER 144
    mov rbx, rdi
    mov [rsp+128], rcx
    mov [rsp+136], r8
    lea rdi, [rsp]
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    test al, al
    je .false
    mov rax, [rsp+128]
    sub [rsp+Lin.c], rax
    mov rax, [rsp+136]
    sbb [rsp+Lin.c+8], rax
    mov rdi, rbx
    lea rsi, [rsp]
    call entails
    PLEAVE
.false:
    xor eax, eax
    PLEAVE

; bool ent_ge_c(State *st, const Lin *a, __int128 k)      a >= k ?
;   rdi = st, rsi = a, rdx:rcx = k;  frame: [rsp] the zero Lin
ent_ge_c:
    push rbp
    mov rbp, rsp
    sub rsp, Lin_size
    mov r8, rcx
    mov rcx, rdx
    ZEROB rsp, Lin_size
    mov rdx, rsp
    call ent_ge
    leave
    ret

; bool ent_le_c(State *st, const Lin *a, __int128 k)      a <= k ?   (k - a >= 0)
;   rdi = st, rsi = a, rdx:rcx = k;  frame: [rsp] the Lin k
ent_le_c:
    push rbp
    mov rbp, rsp
    sub rsp, Lin_size
    ZEROB rsp, Lin_size
    mov [rsp+Lin.c], rdx
    mov [rsp+Lin.c+8], rcx
    mov rdx, rsi
    mov rsi, rsp
    xor ecx, ecx
    xor r8d, r8d
    call ent_ge
    leave
    ret

; bool prove_ne0(State *st, const Lin *d)       d != 0 ?
;   A question left open is remembered in `missing`, as d != 0.
;   rdi = st, rsi = d;  rbx = st, r12 = d, r13 = diseq node; frame: [rsp] m = -d
prove_ne0:
    PENTER 128
    mov rbx, rdi
    mov r12, rsi
    cmp byte [rbx+St.dead], 0
    jne .true
    cmp dword [r12+Lin.n], 0
    jne .terms
    mov rax, [r12+Lin.c]
    or rax, [r12+Lin.c+8]
    setne al
    PLEAVE
.terms:
    lea rdi, [rsp]
    mov rsi, r12
    call lin_neg
    test al, al
    je .false
    mov r13, [rbx+St.diseq]
.known:
    test r13, r13
    je .ask
    mov rdi, r13
    mov rsi, r12
    call lin_same
    test al, al
    jne .true
    mov rdi, r13
    lea rsi, [rsp]
    call lin_same
    test al, al
    jne .true
    mov r13, [r13+FN.next]
    jmp .known
.ask:
    mov rdi, rbx
    mov rsi, r12
    mov edx, 1
    xor ecx, ecx
    call ent_ge_c
    test al, al
    jne .true
    mov rdi, rbx
    lea rsi, [rsp]
    mov edx, 1
    xor ecx, ecx
    call ent_ge_c
    test al, al
    jne .true
    mov word [missing+Missing.set], 0x0101      ; set = true, ne = true
    COPYB missing+Missing.goal, r12, Lin_size
    mov [missing+Missing.st], rbx
.false:
    xor eax, eax
    PLEAVE
.true:
    mov eax, 1
    PLEAVE

; ======================================================================== joining two ways of getting here

; FactNode *common_tail(FactNode *a, FactNode *b)
;   The part of the two lists they share (both grew from it), or NULL.
;   rdi = a, rsi = b
common_tail:
.loop:
    test rdi, rdi
    je .end
    test rsi, rsi
    je .end
    cmp rdi, rsi
    je .end
    mov eax, [rdi+FN.depth]
    mov ecx, [rsi+FN.depth]
    cmp eax, ecx
    jg .step_a
    jl .step_b
    mov rdi, [rdi+FN.next]
.step_b:
    mov rsi, [rsi+FN.next]
    jmp .loop
.step_a:
    mov rdi, [rdi+FN.next]
    jmp .loop
.end:
    xor eax, eax
    cmp rdi, rsi
    cmove rax, rdi
    ret

; void join(State *out, State *a, State *b)
;   What is known after either of two ways of getting here.
;   rdi = out, rsi = a, rdx = b
;   rbx = a, r12 = b, r13d / r14 / r15 = loop counters and pointers (see below)
JN_R       equ 0                     ; State r (48)
JN_S       equ 48                    ; Lin s
JN_U       equ 176                   ; Lin u
JN_OUT     equ 304
JN_NDIFF   equ 312
JN_NOTH    equ 316
JN_BUDGET  equ 320
JN_SIDE    equ 324
JN_CT      equ 328                   ; common tail of the lists being walked
JN_HEAP    equ 336
JN_OTHERS  equ 352                   ; Lin others[14]   (1792)
JN_DIFFS   equ 2144                  ; Diff diffs[24]   (6528)
JN_SIZE    equ 8672
join:
    PENTER JN_SIZE
    mov [rsp+JN_OUT], rdi
    mov rbx, rsi
    mov r12, rdx
    cmp byte [rbx+St.dead], 0
    je .a_live
    mov rsi, r12                      ; *out = st_copy(b)
    call st_copy
    PLEAVE
.a_live:
    cmp byte [r12+St.dead], 0
    je .both_live
    mov rsi, rbx                      ; *out = st_copy(a)
    call st_copy
    PLEAVE
.both_live:
    ZEROB rsp+JN_R, St_room
    mov dword [rsp+JN_NDIFF], 0
    ; ---- bindings: keep what agrees; give a new symbol to what differs
    xor r13d, r13d                    ; i over a->env
.bind_loop:
    cmp r13d, [rbx+St.nenv]
    jge .binds_done
    imul r14, r13, Bind_size
    add r14, [rbx+St.env]             ; r14 = ba
    mov rdi, r12
    mov rsi, r14
    call bind_find
    test rax, rax
    je .bind_next
    mov r15, rax                      ; r15 = bb
    mov al, [r15+Bind.is_len]
    cmp al, [r14+Bind.is_len]
    jne .bind_next
    mov al, [r14+Bind.heap]
    or al, [r15+Bind.heap]
    movzx eax, al
    mov [rsp+JN_HEAP], eax
    lea rdi, [r14+Bind.val]
    lea rsi, [r15+Bind.val]
    call lin_same
    test al, al
    je .differs
    lea rdi, [rsp+JN_R]
    mov rsi, r14
    lea rdx, [r14+Bind.val]
    movzx ecx, byte [r14+Bind.is_len]
    mov r8d, [rsp+JN_HEAP]
    call bind_set
    jmp .bind_next
.differs:
    cmp dword [rsp+JN_NDIFF], 24
    jge .bind_next
    call fresh_sym
    movsxd rcx, dword [rsp+JN_NDIFF]
    inc dword [rsp+JN_NDIFF]
    imul rcx, rcx, Diff_size
    lea rcx, [rsp+JN_DIFFS+rcx]
    mov [rcx+Diff.sym], eax
    lea rdi, [rcx+Diff.va]
    lea rsi, [r14+Bind.val]
    COPYB rdi, rsi, Lin_size
    lea rdi, [rcx+Diff.vb]
    lea rsi, [r15+Bind.val]
    COPYB rdi, rsi, Lin_size
    lea rdi, [rsp+JN_S]
    mov esi, eax
    call lin_sym
    lea rdi, [rsp+JN_R]
    mov rsi, r14
    lea rdx, [rsp+JN_S]
    movzx ecx, byte [r14+Bind.is_len]
    mov r8d, [rsp+JN_HEAP]
    call bind_set
.bind_next:
    inc r13d
    jmp .bind_loop
.binds_done:
    ; ---- facts: everything from before the split, plus whatever each side learned
    ; that the other also guarantees
    mov rdi, [rbx+St.facts]
    mov rsi, [r12+St.facts]
    call common_tail
    mov [rsp+JN_R+St.facts], rax
    mov [rsp+JN_CT], rax
    mov r14, [rbx+St.facts]
    mov r15, r12
    call .side_facts
    mov r14, [r12+St.facts]
    mov r15, rbx
    call .side_facts
    ; disequalities that both sides learned
    mov rdi, [rbx+St.diseq]
    mov rsi, [r12+St.diseq]
    call common_tail
    mov [rsp+JN_R+St.diseq], rax
    mov [rsp+JN_CT], rax
    mov r14, [rbx+St.diseq]
.dis_a:
    test r14, r14
    je .dis_done
    cmp r14, [rsp+JN_CT]
    je .dis_done
    mov r15, [r12+St.diseq]
.dis_b:
    test r15, r15
    je .dis_a_next
    cmp r15, [rsp+JN_CT]
    je .dis_a_next
    mov rdi, r14
    mov rsi, r15
    call lin_same
    test al, al
    je .dis_b_next
    lea rdi, [rsp+JN_R]
    mov rsi, r14
    call add_diseq
    jmp .dis_a_next
.dis_b_next:
    mov r15, [r15+FN.next]
    jmp .dis_b
.dis_a_next:
    mov r14, [r14+FN.next]
    jmp .dis_a
.dis_done:
    ; ---- the values that agree, to compare each differing one with
    lea rdi, [rsp+JN_OTHERS]
    ZEROB rdi, Lin_size               ; others[0] = 0
    mov dword [rsp+JN_NOTH], 1
    xor r13d, r13d                    ; i over r.env
.oth_loop:
    cmp r13d, [rsp+JN_R+St.nenv]
    jge .oth_done
    cmp dword [rsp+JN_NOTH], 14
    jge .oth_done
    imul r14, r13, Bind_size
    add r14, [rsp+JN_R+St.env]        ; r14 = &r.env[i]
    xor ecx, ecx                      ; k over diffs
    xor edx, edx                      ; is_diff
.oth_k:
    cmp ecx, [rsp+JN_NDIFF]
    jge .oth_k_done
    cmp dword [r14+Bind.val+Lin.n], 1
    jne .oth_k_next
    imul rax, rcx, Diff_size
    mov eax, [rsp+JN_DIFFS+rax+Diff.sym]
    cmp [r14+Bind.val+Lin.sym], eax
    jne .oth_k_next
    mov edx, 1
.oth_k_next:
    inc ecx
    jmp .oth_k
.oth_k_done:
    test edx, edx
    jne .oth_next
    movsxd rax, dword [rsp+JN_NOTH]
    inc dword [rsp+JN_NOTH]
    shl rax, 7
    lea rdi, [rsp+JN_OTHERS+rax]
    lea rsi, [r14+Bind.val]
    COPYB rdi, rsi, Lin_size
.oth_next:
    inc r13d
    jmp .oth_loop
.oth_done:
    ; ---- for each differing value s: bounds that hold on both sides
    xor r13d, r13d                    ; k
.diff_loop:
    cmp r13d, [rsp+JN_NDIFF]
    jge .finish
    imul r14, r13, Diff_size
    lea r14, [rsp+JN_DIFFS+r14]       ; r14 = &diffs[k]
    lea rdi, [rsp+JN_S]
    mov esi, [r14+Diff.sym]
    call lin_sym
    mov dword [rsp+JN_SIDE], 0
.side_loop:
    mov eax, [rsp+JN_NOTH]
    add eax, 2
    cmp [rsp+JN_SIDE], eax
    jge .diff_next
    ; u = side 0: va, side 1: vb, else others[side - 2]
    mov eax, [rsp+JN_SIDE]
    lea rsi, [r14+Diff.va]
    cmp eax, 0
    je .have_u
    lea rsi, [r14+Diff.vb]
    cmp eax, 1
    je .have_u
    sub eax, 2
    shl rax, 7
    lea rsi, [rsp+JN_OTHERS+rax]
.have_u:
    lea rdi, [rsp+JN_U]
    COPYB rdi, rsi, Lin_size
    xor r15d, r15d                    ; strict: 0, then 1 for the others
.strict_loop:
    ; s >= u + strict ?
    mov rdi, rbx
    lea rsi, [r14+Diff.va]
    lea rdx, [rsp+JN_U]
    mov rcx, r15
    xor r8d, r8d
    call ent_ge
    test al, al
    je .not_ge
    mov rdi, r12
    lea rsi, [r14+Diff.vb]
    lea rdx, [rsp+JN_U]
    mov rcx, r15
    xor r8d, r8d
    call ent_ge
    test al, al
    je .not_ge
    lea rdi, [rsp+JN_R]
    lea rsi, [rsp+JN_S]
    lea rdx, [rsp+JN_U]
    mov rcx, r15
    xor r8d, r8d
    call add_ge
.not_ge:
    ; s <= u - strict ?
    mov rdi, rbx
    lea rsi, [rsp+JN_U]
    lea rdx, [r14+Diff.va]
    mov rcx, r15
    xor r8d, r8d
    call ent_ge
    test al, al
    je .not_le
    mov rdi, r12
    lea rsi, [rsp+JN_U]
    lea rdx, [r14+Diff.vb]
    mov rcx, r15
    xor r8d, r8d
    call ent_ge
    test al, al
    je .not_le
    lea rdi, [rsp+JN_R]
    lea rsi, [rsp+JN_U]
    lea rdx, [rsp+JN_S]
    mov rcx, r15
    xor r8d, r8d
    call add_ge
.not_le:
    test r15d, r15d
    jne .side_next
    cmp dword [rsp+JN_SIDE], 2
    jl .side_next
    mov r15d, 1
    jmp .strict_loop
.side_next:
    inc dword [rsp+JN_SIDE]
    jmp .side_loop
.diff_next:
    inc r13d
    jmp .diff_loop
.finish:
    mov rdi, [rsp+JN_OUT]
    lea rsi, [rsp+JN_R]
    COPYB rdi, rsi, 32
    mov rax, [rsi+32]
    mov [rdi+32], rax
    PLEAVE

; join's helper: walk the facts r14 of one side, at most 30 of them, up to the
; common tail [JN_CT]; keep each one the other side r15 also guarantees.
;   Runs in join's frame (its rsp is join's rsp - 8).
.side_facts:
    mov r13d, 30                      ; budget
.sf_loop:
    test r14, r14
    je .sf_done
    cmp r14, [rsp+8+JN_CT]
    je .sf_done
    test r13d, r13d
    jle .sf_done
    mov rdi, r15
    mov rsi, r14
    sub rsp, 8
    call entails
    add rsp, 8
    test al, al
    je .sf_next
    lea rdi, [rsp+8+JN_R]
    mov rsi, r14
    sub rsp, 8
    call add_fact
    add rsp, 8
.sf_next:
    mov r14, [r14+FN.next]
    dec r13d
    jmp .sf_loop
.sf_done:
    ret

; ======================================================================== products of two unknown values

; void *vec_slot(void *vec, int size)
;   vec_push without the copy: makes room for one more element of `size` bytes in
;   a VEC (capacity 8, then doubling, grown with xgrow) and returns its address.
;   rdi = vec, esi = size;  rbx = vec, r12 = size, r13d = new capacity
vec_slot:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    movsxd r12, esi
    mov eax, [rbx+V.len]
    cmp eax, [rbx+V.cap]
    jne .room
    mov r13d, [rbx+V.cap]
    add r13d, r13d
    jne .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx+V.data]
    movsxd rsi, dword [rbx+V.cap]
    imul rsi, r12
    movsxd rdx, r13d
    imul rdx, r12
    call xgrow
    mov [rbx+V.data], rax
    mov [rbx+V.cap], r13d
.room:
    movsxd rax, dword [rbx+V.len]
    inc dword [rbx+V.len]
    imul rax, r12
    add rax, [rbx+V.data]
    pop r13
    pop r12
    pop rbx
    ret

; Val product(State *st, const Lin *a, const Lin *b)
;   x*y is not linear, so each distinct product gets a symbol of its own. What makes
;   that useful is comparing products that share a factor: if x <= y and c >= 0 then
;   x*c <= y*c.
;   rdi = out, rsi = st, rdx = a, rcx = b
;   rbx = st, r12 = a, r13 = b, r14 = q (another product), r15d = at / i
PR_ME     equ 0             ; Prod me
PR_P      equ 272           ; Lin p
PR_QS     equ 400           ; Lin qs
PR_D      equ 528           ; Lin d
PR_OUT    equ 656
PR_AT     equ 664
PR_MINE   equ 668
PR_THEIRS equ 672
PR_C      equ 680           ; const Lin *c, *x, *c2 (unused after the test), *y
PR_X      equ 688
PR_Y      equ 696
PR_SIZE   equ 704
product:
    PENTER PR_SIZE
    mov [rsp+PR_OUT], rdi
    mov rbx, rsi
    mov r12, rdx
    mov r13, rcx
    ; is this product known already (either way round)?
    xor r15d, r15d
.find:
    cmp r15d, [prods+V.len]
    jge .new
    imul r14, r15, Prod_size
    add r14, [prods+V.data]
    lea rdi, [r14+Prod.a]
    mov rsi, r12
    call lin_same
    test al, al
    je .swapped
    lea rdi, [r14+Prod.b]
    mov rsi, r13
    call lin_same
    test al, al
    jne .found
.swapped:
    lea rdi, [r14+Prod.a]
    mov rsi, r13
    call lin_same
    test al, al
    je .find_next
    lea rdi, [r14+Prod.b]
    mov rsi, r12
    call lin_same
    test al, al
    jne .found
.find_next:
    inc r15d
    jmp .find
.new:
    cmp dword [prods+V.len], 24
    jl .record
    ; too many products: just an unknown
    call fresh_sym
    mov rdi, [rsp+PR_OUT]
    mov byte [rdi+Val.has], 1
    add rdi, Val.lin
    mov esi, eax
    call lin_sym
    jmp .done
.record:
    call fresh_sym
    mov r15d, eax                     ; the new product's symbol
    lea rdi, [prods]
    mov esi, Prod_size
    call vec_slot
    COPYB rax, r12, Lin_size
    lea rdi, [rax+Prod.b]
    COPYB rdi, r13, Lin_size
    mov [rax+Prod.sym], r15d
    mov r15d, [prods+V.len]
    dec r15d
.found:
    mov [rsp+PR_AT], r15d
    imul rax, r15, Prod_size
    add rax, [prods+V.data]
    lea rdi, [rsp+PR_ME]
    COPYB rdi, rax, Prod_size - 16
    mov ecx, [rax+Prod.sym]
    mov [rsp+PR_ME+Prod.sym], ecx
    lea rdi, [rsp+PR_P]
    mov esi, ecx
    call lin_sym
    ; both factors at least 0: so is the product
    mov rdi, rbx
    mov rsi, r12
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    test al, al
    je .compare
    mov rdi, rbx
    mov rsi, r13
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    test al, al
    je .compare
    mov rdi, rbx
    lea rsi, [rsp+PR_P]
    call add_fact
.compare:
    xor r15d, r15d                    ; i
.other:
    cmp r15d, [prods+V.len]
    jge .result
    cmp r15d, [rsp+PR_AT]
    je .other_next
    imul r14, r15, Prod_size
    add r14, [prods+V.data]           ; q
    lea rdi, [rsp+PR_QS]
    mov esi, [r14+Prod.sym]
    call lin_sym
    mov dword [rsp+PR_MINE], 0
.mine:
    cmp dword [rsp+PR_MINE], 2
    jge .other_next
    mov dword [rsp+PR_THEIRS], 0
.theirs:
    cmp dword [rsp+PR_THEIRS], 2
    jge .mine_next
    ; c = mine ? me.b : me.a, x = the other; c2 = theirs ? q.b : q.a, y = the other
    lea rax, [rsp+PR_ME+Prod.a]
    lea rcx, [rsp+PR_ME+Prod.b]
    cmp dword [rsp+PR_MINE], 0
    je .mine_a
    xchg rax, rcx
.mine_a:
    mov [rsp+PR_C], rax
    mov [rsp+PR_X], rcx
    lea rsi, [r14+Prod.a]
    lea rdx, [r14+Prod.b]
    cmp dword [rsp+PR_THEIRS], 0
    je .theirs_a
    xchg rsi, rdx
.theirs_a:
    mov [rsp+PR_Y], rdx
    mov rdi, rax
    call lin_same                     ; c and c2 the same factor?
    test al, al
    je .theirs_next
    mov rdi, rbx
    mov rsi, [rsp+PR_C]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    test al, al
    je .theirs_next
    ; p = x*c and q = y*c with c >= 0
    mov rdi, rbx                      ; y >= x + 1: q - p - c >= 0
    mov rsi, [rsp+PR_Y]
    mov rdx, [rsp+PR_X]
    mov ecx, 1
    xor r8d, r8d
    call ent_ge
    test al, al
    je .q_ge_p
    lea rsi, [rsp+PR_QS]
    lea rdx, [rsp+PR_P]
    call .diff_minus_c
    jmp .second
.q_ge_p:
    mov rdi, rbx                      ; y >= x: q >= p
    mov rsi, [rsp+PR_Y]
    mov rdx, [rsp+PR_X]
    xor ecx, ecx
    xor r8d, r8d
    call ent_ge
    test al, al
    je .second
    mov rdi, rbx
    lea rsi, [rsp+PR_QS]
    lea rdx, [rsp+PR_P]
    xor ecx, ecx
    xor r8d, r8d
    call add_ge
.second:
    mov rdi, rbx                      ; x >= y + 1: p - q - c >= 0
    mov rsi, [rsp+PR_X]
    mov rdx, [rsp+PR_Y]
    mov ecx, 1
    xor r8d, r8d
    call ent_ge
    test al, al
    je .p_ge_q
    lea rsi, [rsp+PR_P]
    lea rdx, [rsp+PR_QS]
    call .diff_minus_c
    jmp .theirs_next
.p_ge_q:
    mov rdi, rbx                      ; x >= y: p >= q
    mov rsi, [rsp+PR_X]
    mov rdx, [rsp+PR_Y]
    xor ecx, ecx
    xor r8d, r8d
    call ent_ge
    test al, al
    je .theirs_next
    mov rdi, rbx
    lea rsi, [rsp+PR_P]
    lea rdx, [rsp+PR_QS]
    xor ecx, ecx
    xor r8d, r8d
    call add_ge
.theirs_next:
    inc dword [rsp+PR_THEIRS]
    jmp .theirs
.mine_next:
    inc dword [rsp+PR_MINE]
    jmp .mine
.other_next:
    inc r15d
    jmp .other
.result:
    mov rdi, [rsp+PR_OUT]
    mov byte [rdi+Val.has], 1
    add rdi, Val.lin
    lea rsi, [rsp+PR_P]
    COPYB rdi, rsi, Lin_size
.done:
    mov rax, [rsp+PR_OUT]
    PLEAVE

; product's helper: d = u - v - c, recorded as d >= 0 when it fits.
;   rsi = u, rdx = v. Runs in product's frame (rsp = product's rsp - 8).
.diff_minus_c:
    sub rsp, 8
    lea rdi, [rsp+16+PR_D]
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    test al, al
    je .dmc_done
    lea rdi, [rsp+16+PR_D]
    mov rsi, rdi
    mov rdx, [rsp+16+PR_C]
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    test al, al
    je .dmc_done
    mov rdi, rbx
    lea rsi, [rsp+16+PR_D]
    call add_fact
.dmc_done:
    add rsp, 8
    ret

; ======================================================================== bookkeeping for the report

; const char *owner_name(Func *f)
;   The name of the function a lambda (or a lambda in a lambda) was written in.
;   rdi = f
owner_name:
.loop:
    cmp byte [rdi+Func.is_lambda], 0
    je .done
    mov rax, [rdi+Func.outer]
    test rax, rax
    je .done
    mov rdi, rax
    jmp .loop
.done:
    mov rax, [rdi+Func.name]
    ret

; ======================================================================== saying what was missing

; Bind *sym_bind(State *st, int sym)
;   The entry of the state that holds exactly this value under a name the
;   programmer wrote, or NULL.   rdi = st, esi = sym
;   rax = b, ecx = i, rdx = the variable / its name, r8d = the name's first letter
sym_bind:
    mov rax, [rdi+St.env]
    xor ecx, ecx
.loop:
    cmp ecx, [rdi+St.nenv]
    jge .none
    cmp dword [rax+Bind.val+Lin.n], 1 ; the value is the symbol itself: 1 * sym + 0
    jne .next
    cmp [rax+Bind.val+Lin.sym], esi
    jne .next
    cmp qword [rax+Bind.val+Lin.coef], 1
    jne .next
    mov rdx, [rax+Bind.val+Lin.c]
    or rdx, [rax+Bind.val+Lin.c+8]
    jne .next
    mov rdx, [rax+Bind.key+Key.root]
    cmp byte [rdx+CVar.is_tmp], 0
    jne .next
    mov rdx, [rdx+CVar.name]
    test rdx, rdx
    je .next
    movzx r8d, byte [rdx]             ; a name starts with a letter
    lea r9d, [r8-'a']
    cmp r9d, 'z' - 'a'
    jbe .found
    lea r9d, [r8-'A']
    cmp r9d, 'Z' - 'A'
    ja .next
.found:
    ret
.next:
    add rax, Bind_size
    inc ecx
    jmp .loop
.none:
    xor eax, eax
    ret

; const char *sym_text(State *st, int sym)
;   How the source writes a value the prover follows: `i`, `p.x`, `len(xs)`.
;   NULL if it has no name here.   rdi = st, esi = sym
;   rbx = b, r12 = s (the text so far, NULL for `this`), r13 = t (the type reached),
;   r14d = i, r15d = f (the step)
sym_text:
    PENTER 8
    call sym_bind
    test rax, rax
    je .null
    mov rbx, rax
    mov rax, [rbx+Bind.key+Key.root]  ; v
    xor r12d, r12d
    cmp byte [rax+CVar.is_this], 0
    jne .typed
    mov r12, [rax+CVar.name]
.typed:
    mov r13, [rax+CVar.type]
    xor r14d, r14d
.loop:
    cmp r14d, [rbx+Bind.key+Key.nf]
    jge .named
    mov r15d, [rbx+Bind.key+Key.f+r14*4]
    test r13, r13
    je .null
    cmp r15d, -2
    jne .unwrap
    cmp dword [r13+Type.kind], TY_OPT ; the value inside an optional
    jne .next
    mov r13, [r13+Type.elem]
    jmp .next
.unwrap:
    cmp dword [r13+Type.kind], TY_OPT
    jne .unwrapped
    mov r13, [r13+Type.elem]
    jmp .unwrap
.unwrapped:
    cmp r15d, 1000
    jl .field
    cmp dword [r13+Type.kind], TY_TUPLE
    jne .null
    sub r15d, 1000                    ; a tuple's part: s.N
    cmp r15d, [r13+Type.nargs]
    jge .null
    lea rdi, [fmt_tuple_part]
    mov rsi, r12
    test rsi, rsi
    jne .part
    lea rsi, [str_this]
.part:
    mov edx, r15d
    xor eax, eax
    call xfmt
    mov r12, rax
    mov rax, [r13+Type.args]
    mov r13, [rax+r15*8]
    jmp .next
.field:
    mov eax, [r13+Type.kind]
    cmp eax, TY_CLASS
    je .info
    cmp eax, TY_STRUCT
    jne .null
.info:
    mov rdi, r13
    call type_info
    test r15d, r15d
    js .null
    cmp r15d, [rax+TypeInfo.nfields]
    jge .null
    movsxd rcx, r15d
    imul rcx, rcx, Field_size
    add rcx, [rax+TypeInfo.fields]
    mov r13, [rcx+Field.type]
    mov rdx, [rcx+Field.name]
    test r12, r12
    jne .dotted
    mov r12, rdx                      ; a field of `this` is written by its name alone
    jmp .next
.dotted:
    lea rdi, [fmt_field]
    mov rsi, r12
    xor eax, eax
    call xfmt
    mov r12, rax
.next:
    inc r14d
    jmp .loop
.named:
    test r12, r12
    jne .has_name
    lea r12, [str_this]
.has_name:
    mov rax, r12
    cmp byte [rbx+Bind.is_len], 0
    je .done
    lea rdi, [fmt_len]
    mov rsi, r12
    xor eax, eax
    call xfmt
.done:
    PLEAVE
.null:
    xor eax, eax
    PLEAVE

; const char *side_text(State *st, const Lin *g, int sign, __int128 c)
;   One side of a comparison: the terms of g whose sign is `sign`, and a constant
;   if there is one.   rdi = st, rsi = g, edx = sign, rcx:r8 = c
;   rbx = st, r12 = g, r13d = i, r14 = s, r15 = sign
;   frame: [rsp] c (low, high), [rsp+16] k
side_text:
    PENTER 24
    mov rbx, rdi
    mov r12, rsi
    movsxd r15, edx
    mov [rsp], rcx
    mov [rsp+8], r8
    xor r13d, r13d
    xor r14d, r14d
.loop:
    cmp r13d, [r12+Lin.n]
    jge .constant
    mov rax, [r12+Lin.coef+r13*8]     ; k = g->coef[i] * sign
    imul rax, r15
    test rax, rax
    jle .next
    mov [rsp+16], rax
    mov rdi, rbx
    mov esi, [r12+Lin.sym+r13*4]
    call sym_text                     ; n
    cmp qword [rsp+16], 1
    je .term                          ; t = n
    lea rdi, [fmt_times]              ; t = "k * n"
    mov rsi, [rsp+16]
    mov rdx, rax
    xor eax, eax
    call xfmt
.term:                                ; rax = t
    test r14, r14
    jne .add
    mov r14, rax
    jmp .next
.add:
    lea rdi, [fmt_plus]
    mov rsi, r14
    mov rdx, rax
    xor eax, eax
    call xfmt
    mov r14, rax
.next:
    inc r13d
    jmp .loop
.constant:                            ; if (c > 0 || !s)
    mov rax, [rsp+8]
    test rax, rax
    js .c_not_above
    jne .with_c
    cmp qword [rsp], 0
    jne .with_c
.c_not_above:
    test r14, r14
    jne .done
.with_c:
    test r14, r14
    je .only_c
    lea rdi, [fmt_plus_c]
    mov rsi, r14
    mov rdx, [rsp]
    xor eax, eax
    call xfmt
    mov r14, rax
    jmp .done
.only_c:
    lea rdi, [fmt_lld]
    mov rsi, [rsp]
    xor eax, eax
    call xfmt
    mov r14, rax
.done:
    mov rax, r14
    PLEAVE

; const char *goal_text(State *st, const Lin *g, bool ne)
;   `g >= 0` (or `g != 0`) the way a programmer would write it: `i < len(xs)`.
;   NULL if a value in it has no name, or a number in it is too large to be worth
;   showing.   rdi = st, rsi = g, edx = ne
;   rbx = st, r12 = g, r13 = c (once within the limit it fits 64 bits),
;   r14 = i, then the text of the first side, r15d = right (a term is negative)
;   frame: [rsp] ne
goal_text:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    movzx edx, dl
    mov [rsp], edx
    mov r13, [r12+Lin.c]
    mov rdx, [r12+Lin.c+8]
    mov rcx, TEXT_BIG
    mov rax, r13                      ; c >= big ?
    mov r8, rdx
    sub rax, rcx
    sbb r8, 0
    jge .null
    mov rax, rcx                      ; -big >= c ?
    neg rax
    mov r8, -1
    cmp rax, r13
    sbb r8, rdx
    jge .null
    xor r15d, r15d
    xor r14d, r14d
.syms:
    cmp r14d, [r12+Lin.n]
    jge .write
    mov rdi, rbx
    mov esi, [r12+Lin.sym+r14*4]
    call sym_text
    test rax, rax
    je .null
    mov rax, [r12+Lin.coef+r14*8]
    mov rcx, TEXT_BIG
    cmp rax, rcx
    jge .null
    neg rcx
    cmp rax, rcx
    jle .null
    test rax, rax
    jns .sym_next
    mov r15d, 1
.sym_next:
    inc r14d
    jmp .syms
.write:
    cmp dword [rsp], 0
    je .order
    ; left + max(c, 0) != right + max(-c, 0)
    xor ecx, ecx
    test r13, r13
    cmovg rcx, r13
    mov edx, 1
    call .side
    mov r14, rax
    xor ecx, ecx
    mov rax, r13
    neg rax
    test r13, r13
    cmovl rcx, rax
    mov edx, -1
    call .side
    lea rdi, [fmt_goal_ne]
    mov rsi, r14
    mov rdx, rax
    jmp .format
.order:                               ; left + c >= right
    cmp r13, -1
    jne .not_strict
    test r15d, r15d
    jne .less
    mov edx, 1                        ; left > 0
    xor ecx, ecx
    call .side
    lea rdi, [fmt_goal_gt0]
    mov rsi, rax
    jmp .format
.less:                                ; right < left
    mov edx, -1
    xor ecx, ecx
    call .side
    mov r14, rax
    mov edx, 1
    xor ecx, ecx
    call .side
    lea rdi, [fmt_goal_lt]
    mov rsi, r14
    mov rdx, rax
    jmp .format
.not_strict:
    test r15d, r15d
    je .at_least
    test r13, r13
    js .at_least
    mov edx, -1                       ; right <= left + c
    xor ecx, ecx
    call .side
    mov r14, rax
    mov edx, 1
    mov rcx, r13
    call .side
    lea rdi, [fmt_goal_le]
    mov rsi, r14
    mov rdx, rax
    jmp .format
.at_least:                            ; left >= right - c
    mov edx, 1
    xor ecx, ecx
    call .side
    mov r14, rax
    mov edx, -1
    mov rcx, r13
    neg rcx
    call .side
    lea rdi, [fmt_goal_ge]
    mov rsi, r14
    mov rdx, rax
.format:
    xor eax, eax
    call xfmt
    PLEAVE
.null:
    xor eax, eax
    PLEAVE

; goal_text's helper (rsp = goal_text's rsp - 8): rax = side_text(st, g, edx, rcx),
; the constant being a 64-bit number
.side:
    sub rsp, 8
    mov rdi, rbx
    mov rsi, r12
    mov r8, rcx
    sar r8, 63
    call side_text
    add rsp, 8
    ret

; __int128 lin_value(const Lin *l, const int *syms, const __int128 *vals, int n)
;   The value of l when syms[k] is vals[k].   rdi = l, rsi = syms, rdx = vals, ecx = n
;   Returns rax:rdx.
;   rbx = l, r12 = syms, r13 = vals, r14d = i, r15d = k
;   frame: [rsp] r (low, high), [rsp+16] n
lin_value:
    PENTER 24
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov [rsp+16], ecx
    mov rax, [rbx+Lin.c]
    mov [rsp], rax
    mov rax, [rbx+Lin.c+8]
    mov [rsp+8], rax
    xor r14d, r14d
.term:
    cmp r14d, [rbx+Lin.n]
    jge .done
    xor r15d, r15d
.find:
    cmp r15d, [rsp+16]
    jge .term_next
    mov eax, [r12+r15*4]
    cmp eax, [rbx+Lin.sym+r14*4]
    jne .find_next
    mov rdi, [rbx+Lin.coef+r14*8]     ; r += (i128)l->coef[i] * vals[k]
    mov rsi, rdi
    sar rsi, 63
    mov rax, r15
    shl rax, 4
    mov rdx, [r13+rax]
    mov rcx, [r13+rax+8]
    call mul128
    add [rsp], rax
    adc [rsp+8], rdx
.find_next:
    inc r15d
    jmp .find
.term_next:
    inc r14d
    jmp .term
.done:
    mov rax, [rsp]
    mov rdx, [rsp+8]
    PLEAVE

section .rodata
align 16
; the values tried for each unknown, as 128-bit numbers (low, high)
ex_tries:
    dq 0, 0
    dq 1, 0
    dq -1, -1
    dq 2, 0
    dq 3, 0
    dq -2, -1
    dq 10, 0
    dq 100, 0
    dq 255, 0
    dq 256, 0
    dq 65535, 0
    dq 65536, 0
    dq 0x7FFFFFFF, 0                  ; INT32_MAX
    dq 0x80000000, 0                  ; INT32_MAX + 1
    dq -0x80000000, -1                ; INT32_MIN
    dq 0xFFFFFFFF, 0                  ; UINT32_MAX
    dq 0x7FFFFFFFFFFFFFFF, 0          ; INT64_MAX
    dq 0x8000000000000000, -1         ; INT64_MIN
    dq 0xFFFFFFFFFFFFFFFF, 0          ; UINT64_MAX
section .text

; bool find_example(State *st, const Lin *goal, bool ne, int *syms, __int128 *vals, int *count)
;   Looks for values that fit every fact known about them and still break the
;   goal (goal < 0, or with ne goal == 0). Only tried when few values are
;   involved; false when none is found. On success syms[0..*count) are the
;   values' symbols and vals[] what each one is.
;   rdi = st, rsi = goal, edx = ne, rcx = syms, r8 = vals, r9 = count
;   rbx = syms, r12 = goal, r13d = n, r14 = f (a fact), later q, r15d = nrows
FE_ROWS   equ 0             ; FactNode *rows[64]
FE_AT     equ 512           ; int at[EX_SYMS]
FE_ST     equ 536
FE_VALS   equ 544
FE_COUNT  equ 552
FE_NE     equ 560
FE_NDIS   equ 564           ; rows before this are facts, rows after it are "not equal" facts
FE_NTRIES equ 568
FE_PASS   equ 572
FE_GREW   equ 576
FE_K      equ 580
FE_SIZE   equ 584
find_example:
    PENTER FE_SIZE
    mov [rsp+FE_ST], rdi
    mov r12, rsi
    movzx edx, dl
    mov [rsp+FE_NE], edx
    mov rbx, rcx
    mov [rsp+FE_VALS], r8
    mov [rsp+FE_COUNT], r9
    mov dword [rsp+FE_NTRIES], EX_NTRIES
    xor r13d, r13d
    xor ecx, ecx                      ; i
.goal_syms:
    cmp ecx, [r12+Lin.n]
    jge .rows
    cmp r13d, EX_SYMS
    je .no
    mov rax, [r12+Lin.coef+rcx*8]
    cmp rax, EX_COEF
    jg .no
    cmp rax, -EX_COEF
    jl .no
    mov eax, [r12+Lin.sym+rcx*4]
    mov [rbx+r13*4], eax
    inc r13d
    inc ecx
    jmp .goal_syms
.rows:
    ; every fact that shares a value with the goal, directly or through another
    ; fact, must hold too
    xor r15d, r15d
    mov dword [rsp+FE_NDIS], 0
    mov dword [rsp+FE_PASS], 0
.sweep:                               ; again for as long as a row was added
    mov dword [rsp+FE_GREW], 0
    mov rax, [rsp+FE_ST]
    mov r14, [rax+St.facts]
    cmp dword [rsp+FE_PASS], 0
    je .fact
    mov r14, [rax+St.diseq]
.fact:
    test r14, r14
    je .swept
    mov rdi, r14                      ; hit: it mentions one of the values
    mov rsi, rbx
    mov edx, r13d
    call lin_hits
    test al, al
    je .fact_next
    xor ecx, ecx                      ; have: it is a row already
.have:
    cmp ecx, r15d
    jge .new_row
    cmp [rsp+FE_ROWS+rcx*8], r14
    je .fact_next
    inc ecx
    jmp .have
.new_row:
    cmp r15d, 64
    je .no
    mov dword [rsp+FE_K], 0
.row_syms:                            ; the other values it mentions join in
    mov ecx, [rsp+FE_K]
    cmp ecx, [r14+FN.l+Lin.n]
    jge .row_done
    mov rdi, rbx
    mov esi, r13d
    mov edx, [r14+FN.l+Lin.sym+rcx*4]
    call int_in
    test al, al
    jne .row_sym_next
    cmp r13d, EX_SYMS
    je .no
    mov ecx, [rsp+FE_K]
    mov rax, [r14+FN.l+Lin.coef+rcx*8]
    cmp rax, EX_COEF
    jg .no
    cmp rax, -EX_COEF
    jl .no
    mov eax, [r14+FN.l+Lin.sym+rcx*4]
    mov [rbx+r13*4], eax
    inc r13d
.row_sym_next:
    inc dword [rsp+FE_K]
    jmp .row_syms
.row_done:
    mov [rsp+FE_ROWS+r15*8], r14
    inc r15d
    mov dword [rsp+FE_GREW], 1
.fact_next:
    mov r14, [r14+FN.next]
    jmp .fact
.swept:
    cmp dword [rsp+FE_GREW], 0
    jne .sweep
    cmp dword [rsp+FE_PASS], 0
    jne .rows_done
    mov [rsp+FE_NDIS], r15d
    mov dword [rsp+FE_PASS], 1
    jmp .sweep
.rows_done:
    cmp r13d, 3
    jle .search
    mov dword [rsp+FE_NTRIES], 8
.search:
    pxor xmm0, xmm0                   ; at[] = {0}
    movdqu [rsp+FE_AT], xmm0
    mov dword [rsp+FE_AT+16], 0
.try:
    xor ecx, ecx                      ; vals[i] = tries[at[i]]
    mov rdx, [rsp+FE_VALS]
    lea rsi, [ex_tries]
.fill:
    cmp ecx, r13d
    jge .filled
    movsxd rax, dword [rsp+FE_AT+rcx*4]
    shl rax, 4
    movdqu xmm0, [rsi+rax]
    mov rax, rcx
    shl rax, 4
    movdqu [rdx+rax], xmm0
    inc ecx
    jmp .fill
.filled:
    mov rdi, r12
    call .value                       ; g
    cmp dword [rsp+FE_NE], 0          ; fits = ne ? g == 0 : g < 0
    je .want_below
    or rax, rdx
    jne .advance
    jmp .check_rows
.want_below:
    test rdx, rdx
    jns .advance
.check_rows:
    xor r14d, r14d                    ; q
.row:
    cmp r14d, r15d
    jge .found
    mov rdi, [rsp+FE_ROWS+r14*8]
    call .value                       ; v
    cmp r14d, [rsp+FE_NDIS]
    jge .row_ne
    test rdx, rdx                     ; a fact: v >= 0
    js .advance
    jmp .row_next
.row_ne:
    or rax, rdx                       ; a "not equal" fact: v != 0
    je .advance
.row_next:
    inc r14d
    jmp .row
.found:
    mov rax, [rsp+FE_COUNT]
    mov [rax], r13d
    mov eax, 1
    PLEAVE
.advance:                             ; the next combination, counting in at[]
    xor ecx, ecx
.carry:
    cmp ecx, r13d
    jge .no                           ; every combination was tried
    mov eax, [rsp+FE_AT+rcx*4]
    inc eax
    mov [rsp+FE_AT+rcx*4], eax
    cmp eax, [rsp+FE_NTRIES]
    jne .try
    mov dword [rsp+FE_AT+rcx*4], 0
    inc ecx
    jmp .carry
.no:
    xor eax, eax
    PLEAVE

; find_example's helper (rsp = find_example's rsp - 8):
; rax:rdx = lin_value(rdi, syms, vals, n)
.value:
    sub rsp, 8
    mov rsi, rbx
    mov rdx, [rsp+16+FE_VALS]
    mov ecx, r13d
    call lin_value
    add rsp, 8
    ret

; void explain_missing(SB *m, bool say_need, const char *otherwise)
;   Adds to a message what the compiler was missing: the fact itself, written as
;   source (when say_need), an example of values it cannot rule out, and what to
;   do about it. Forgets the question.   rdi = m, esi = say_need, rdx = otherwise
;   rbx = m, r12 = st, r13 = need, r14d = say_need, then i, r15d = said
XM_VALS   equ 0             ; __int128 vals[EX_SYMS]
XM_SYMS   equ 80            ; int syms[EX_SYMS]
XM_COUNT  equ 104
XM_OTHER  equ 112           ; otherwise
XM_NAME   equ 120           ; a value's text
XM_SIZE   equ 128
explain_missing:
    PENTER XM_SIZE
    mov rbx, rdi
    movzx r14d, sil
    mov [rsp+XM_OTHER], rdx
    xor r13d, r13d                    ; need = NULL
    cmp byte [missing+Missing.set], 0
    je .otherwise
    cmp dword [missing+Missing.goal+Lin.n], 0
    jne .asked
    mov rdi, rbx
    lea rsi, [msg_certainly_false]
    call sb_puts
    jmp .otherwise
.asked:
    mov r12, [missing+Missing.st]
    test r14d, r14d
    je .example
    mov rdi, r12
    lea rsi, [missing+Missing.goal]
    movzx edx, byte [missing+Missing.ne]
    call goal_text
    mov r13, rax
    test r13, r13
    je .example
    mov rdi, rbx
    lea rsi, [fmt_not_shown]
    mov rdx, r13
    xor eax, eax
    call sb_printf
.example:
    mov dword [rsp+XM_COUNT], 0
    xor r15d, r15d
    mov rdi, r12
    lea rsi, [missing+Missing.goal]
    movzx edx, byte [missing+Missing.ne]
    lea rcx, [rsp+XM_SYMS]
    lea r8, [rsp+XM_VALS]
    lea r9, [rsp+XM_COUNT]
    call find_example
    test al, al
    je .help
    xor r14d, r14d
.value:
    cmp r14d, [rsp+XM_COUNT]
    jge .help
    mov rdi, r12
    mov esi, [rsp+XM_SYMS+r14*4]
    call sym_text
    test rax, rax
    je .value_next
    mov [rsp+XM_NAME], rax
    lea rdi, [missing+Missing.goal]   ; only the values the goal itself talks about
    mov esi, [rsp+XM_SYMS+r14*4]
    call lin_has_sym
    test al, al
    je .value_next
    lea rdx, [str_for_example]
    test r15d, r15d
    je .intro
    lea rdx, [str_and]
.intro:
    mov rdi, rbx
    lea rsi, [fmt_value_is]
    mov rcx, [rsp+XM_NAME]
    xor eax, eax
    call sb_printf
    mov rax, r14
    shl rax, 4
    mov rdx, [rsp+XM_VALS+rax]
    mov rcx, [rsp+XM_VALS+rax+8]
    lea rsi, [fmt_lld]
    test rcx, rcx                     ; vals[i] > INT64_MAX: printed as unsigned
    js .print
    jne .unsigned
    test rdx, rdx
    jns .print
.unsigned:
    lea rsi, [fmt_llu]
.print:
    mov rdi, rbx
    xor eax, eax
    call sb_printf
    inc r15d
.value_next:
    inc r14d
    jmp .value
.help:
    test r13, r13
    je .otherwise
    ; a fact about parameters alone (or the fields of a struct parameter) can be
    ; asked of the callers
    mov rax, [cur_fn]
    cmp byte [rax+Func.is_lambda], 0
    jne .elsewhere
    cmp byte [rax+Func.is_task], 0
    jne .elsewhere
    xor r14d, r14d
.param:
    cmp r14d, [missing+Missing.goal+Lin.n]
    jge .callers
    mov rdi, r12
    lea rax, [missing+Missing.goal+Lin.sym]
    mov esi, [rax+r14*4]
    call sym_bind
    test rax, rax
    je .elsewhere
    mov rcx, [rax+Bind.key+Key.root]
    cmp dword [rax+Bind.key+Key.nf], 0
    je .root
    mov rdx, [rcx+CVar.type]
    cmp dword [rdx+Type.kind], TY_STRUCT
    jne .elsewhere
.root:
    cmp byte [rcx+CVar.is_param], 0
    je .elsewhere
    cmp byte [rcx+CVar.is_ref], 0
    jne .elsewhere
    mov rdx, [cur_fn]
    cmp [rcx+CVar.fn], rdx
    jne .elsewhere
    inc r14d
    jmp .param
.callers:
    mov rdi, rbx
    lea rsi, [fmt_help_requires]
    mov rdx, r13
    mov rax, [cur_fn]
    mov rcx, [rax+Func.name]
    mov r8, r13
    xor eax, eax
    call sb_printf
    jmp .otherwise
.elsewhere:
    mov rdi, rbx
    lea rsi, [fmt_help_state]
    mov rdx, r13
    xor eax, eax
    call sb_printf
.otherwise:
    test r13, r13
    jne .done
    mov rdi, rbx
    lea rsi, [fmt_help]
    mov rdx, [rsp+XM_OTHER]
    xor eax, eax
    call sb_printf
.done:
    mov byte [missing+Missing.set], 0
    PLEAVE

; bool plain_cond(CExpr *c)
;   A condition made only of comparisons joined by `&&`: when it cannot be
;   proved, the question that failed last is the part that is missing.
;   rdi = c;  rbx = c
plain_cond:
    test rdi, rdi
    je .no
    mov eax, [rdi+CExpr.kind]
    cmp eax, CE_CMP
    je .yes
    cmp eax, CE_AND
    jne .no
    push rbx
    mov rbx, rdi
    mov rdi, [rbx+CExpr.a]
    call plain_cond
    test al, al
    je .both
    mov rdi, [rbx+CExpr.b]
    call plain_cond
.both:
    pop rbx
    ret
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; void strict_error(Loc loc, const char *what, const char *detail)
;   The message for an obligation that had to be proved and was not.
;   rdi:esi = loc, rdx = what, rcx = detail
;   rbx = loc (first 8 bytes), r12d = loc.col, r13 = what, r14 = detail, r15d = own
;   frame: [rsp] SB m
strict_error:
    PENTER SB_size
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov r14, rcx
    pxor xmm0, xmm0                   ; m = {0}
    movdqu [rsp], xmm0
    mov qword [rsp+16], 0
    ; own: the function, or one it was written in, is strict itself
    xor r15d, r15d
    mov rax, [cur_fn]
.owner:
    test rax, rax
    je .owner_known
    cmp byte [rax+Func.is_strict], 0
    je .outer
    mov r15d, 1
.outer:
    cmp byte [rax+Func.is_lambda], 0
    je .owner_known
    mov rax, [rax+Func.outer]
    jmp .owner
.owner_known:
    test r15d, r15d
    je .by_option
    mov rdi, [cur_fn]
    call owner_name
    mov rcx, rax
    lea rdi, [rsp]
    lea rsi, [fmt_strict_fn]
    mov rdx, r14
    xor eax, eax
    call sb_printf
    jmp .explain
.by_option:
    lea rdi, [rsp]
    lea rsi, [fmt_strict_option]
    mov rdx, r14
    xor eax, eax
    call sb_printf
.explain:
    ; for an overflow the limit itself is not worth showing: the choices are
    mov rdi, r13
    lea rsi, [str_overflow]
    call strcmp
    test eax, eax
    jne .settle
    lea rdi, [rsp]
    xor esi, esi
    lea rdx, [str_help_wrap]
    call explain_missing
    jmp .report
.settle:
    lea rdi, [rsp]
    mov esi, 1
    lea rdx, [str_help_settle]
    call explain_missing
.report:
    lea rdi, [rsp]
    call sb_str
    mov rcx, rax
    mov rdi, rbx
    mov esi, r12d
    lea rdx, [fmt_s]
    xor eax, eax
    call error_at
    mov rdi, [rsp+SB.data]
    call free
    PLEAVE

section .rodata
str_this:            db "this", 0
fmt_tuple_part:      db "%s.%d", 0
fmt_field:           db "%s.%s", 0
fmt_len:             db "len(%s)", 0
fmt_times:           db "%lld * %s", 0
fmt_plus:            db "%s + %s", 0
fmt_plus_c:          db "%s + %lld", 0
fmt_lld:             db "%lld", 0
fmt_llu:             db "%llu", 0
fmt_s:               db "%s", 0
fmt_goal_ne:         db "%s != %s", 0
fmt_goal_gt0:        db "%s > 0", 0
fmt_goal_lt:         db "%s < %s", 0
fmt_goal_ge:         db "%s >= %s", 0
fmt_goal_le:         db "%s <= %s", 0
msg_certainly_false: db 10, "note: with the values known at this point, it is certainly false", 0
fmt_not_shown:       db 10, "note: what could not be shown: `%s`", 0
str_for_example:     db 10, "note: for example, nothing here rules out ", 0
str_and:             db " and ", 0
fmt_value_is:        db "%s`%s` = ", 0
fmt_help_requires:   db 10, "help: add `requires %s` to `%s`, or test it first with `if (%s)`", 0
fmt_help_state:      db 10, "help: test it first with `if (%s)`, or state it where it becomes true: a loop's `invariant`, or the `ensures` of the function that makes the value", 0
fmt_help:            db 10, "help: %s", 0
fmt_strict_fn:       db "%s", 10, "note: `%s` is strict, so this must be proved when compiling", 0
fmt_strict_option:   db "%s", 10, "note: the program is built with `--strict`, so this must be proved when compiling", 0
str_help_wrap:       db "if wrapping around is what is meant, use `+%`, `-%` or `*%`; if not, bound the values with a test or a `requires`", 0
str_help_settle:     db "add a test, a `requires`, or an `invariant` that settles it", 0
section .text

; ======================================================================== counting obligations

; void oblige_at(Loc loc, bool proved, const char *what, const char *detail)
;   Counts one obligation of the current function; one not proved is listed in
;   the report, and in strict code it is an error. Either way the question that
;   was left open is forgotten.
;   rdi:esi = loc, edx = proved, rcx = what, r8 = detail
;   rbx = loc (first 8 bytes), r12d = loc.col, r13 = detail, r14 = what
oblige_at:
    cmp dword [recording_off], 0
    jne .ret
    inc dword [cur_total]
    test dl, dl
    je .left
    inc dword [cur_proved]
    mov byte [missing+Missing.set], 0
.ret:
    ret
.left:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
    mov r13, r8
    mov r14, rcx
    lea rdi, [cur_left]
    mov esi, Left_size
    call vec_slot
    mov [rax+Left.loc], rbx
    mov [rax+Left.loc+8], r12d
    mov [rax+Left.what], r14
    cmp byte [cur_strict], 0
    je .done
    mov rdi, rbx
    mov esi, r12d
    mov rdx, r14
    mov rcx, r13
    call strict_error
.done:
    mov byte [missing+Missing.set], 0
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; void oblige(CExpr *e, bool proved, const char *what, const char *detail)
;   An obligation carried by an expression: also marks the node.
;   rdi = e, esi = proved, rdx = what, rcx = detail
oblige:
    cmp dword [recording_off], 0
    jne .ret
    mov [rdi+CExpr.proved], sil
    mov r8, rcx
    mov rcx, rdx
    mov edx, esi
    mov esi, [rdi+CExpr.loc+8]
    mov rdi, [rdi+CExpr.loc]
    jmp oblige_at
.ret:
    ret

; ======================================================================== what a function needs from its callers

; bool lin_on_entry(const Lin *l)
;   Does l talk only about the parameters' values on entry (cur_entry)?
;   rdi = l;  ecx = i, edx = k, rsi = cur_entry, r8d = nparams
lin_on_entry:
    mov rsi, [cur_entry]
    test rsi, rsi
    je .no
    cmp dword [rdi+Lin.n], 0
    je .no
    mov rax, [cur_fn]
    mov r8d, [rax+Func.nparams]
    xor ecx, ecx
.terms:
    cmp ecx, [rdi+Lin.n]
    jge .yes
    mov eax, [rdi+Lin.sym+rcx*4]
    xor edx, edx
.params:
    cmp edx, r8d
    jge .no
    cmp [rsi+rdx*4], eax
    je .found
    inc edx
    jmp .params
.found:
    inc ecx
    jmp .terms
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; bool ge_or_need(State *st, const Lin *a, const Lin *b, __int128 k, Need *nd)
;   Is a - b >= k known here? If not, can it be left to the callers (noted in nd)?
;   rdi = st, rsi = a, rdx = b, rcx:r8 = k, r9 = nd
;   rbx = nd, r12 = a, r13 = b, r14/r15 = k; frame: [rsp] d
ge_or_need:
    PENTER 128
    mov rbx, r9
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15, r8
    call ent_ge
    test al, al
    jne .true
    lea rdi, [rsp]
    mov rsi, r12
    mov rdx, r13
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    test al, al
    je .false
    sub [rsp+Lin.c], r14
    sbb [rsp+Lin.c+8], r15
    lea rdi, [rsp]
    call lin_on_entry
    test al, al
    je .false
    movsxd rax, dword [rbx+Need.ng]
    cmp eax, 2
    jge .false
    inc dword [rbx+Need.ng]
    shl rax, 7
    lea rdi, [rbx+Need.g+rax]
    COPYB rdi, rsp, Lin_size
.true:
    mov eax, 1
    PLEAVE
.false:
    xor eax, eax
    PLEAVE

; void need_list(Func *f)  ->  rax = f->needs, made empty if there was none
;   rdi = f;  rbx = f
need_list:
    push rbx
    mov rbx, rdi
    mov rax, [rbx+Func.needs]
    test rax, rax
    jne .done
    mov edi, 16
    call xalloc
    mov [rbx+Func.needs], rax
.done:
    pop rbx
    ret

; void oblige_needing(CExpr *e, Need *nd, const char *what, const char *detail)
;   An obligation that holds if the callers meet nd. Counted as not proved until
;   they have all been looked at.
;   rdi = e, rsi = nd, rdx = what, rcx = detail
;   rbx = e, r12 = nd, r13 = what
oblige_needing:
    cmp dword [recording_off], 0
    jne .ret
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov byte [rbx+CExpr.proved], 0
    inc dword [cur_total]
    mov [r12+Need.node], rbx
    mov rax, [rbx+CExpr.loc]
    mov [r12+Need.loc], rax
    mov eax, [rbx+CExpr.loc+8]
    mov [r12+Need.loc+8], eax
    mov [r12+Need.what], r13
    mov [r12+Need.detail], rcx
    mov eax, [cur_left+V.len]
    mov [r12+Need.left_idx], eax
    mov al, [cur_strict]
    mov [r12+Need.strict], al
    lea rdi, [cur_left]
    mov esi, Left_size
    call vec_slot
    mov rcx, [rbx+CExpr.loc]
    mov [rax+Left.loc], rcx
    mov ecx, [rbx+CExpr.loc+8]
    mov [rax+Left.loc+8], ecx
    mov [rax+Left.what], r13
    mov rdi, [cur_fn]
    call need_list
    mov rdi, rax
    mov esi, Need_size
    call vec_slot
    COPYB rax, r12, Need_size
    pop r13
    pop r12
    pop rbx
.ret:
    ret

; bool need_holds(Func *f, int idx, int depth)
;   Does this need hold: no call failed to show it, and every need it was passed on
;   as holds?   rdi = f, esi = idx, edx = depth
;   rbx = the need, r12d = i, r13d = depth
need_holds:
    push rbx
    push r12
    push r13
    mov rax, [rdi+Func.needs]
    test rax, rax
    je .no
    cmp esi, [rax+V.len]
    jge .no
    cmp edx, 64
    jg .no
    cmp byte [rdi+Func.unknown_callers], 0
    jne .no
    cmp byte [rdi+Func.needs_blocked], 0
    jne .no
    mov r13d, edx
    movsxd rbx, esi
    imul rbx, rbx, Need_size
    add rbx, [rax+V.data]
    cmp byte [rbx+Need.failed], 0
    jne .no
    xor r12d, r12d
.deps:
    cmp r12d, [rbx+Need.deps+V.len]
    jge .yes
    movsxd rax, r12d
    shl rax, 4
    add rax, [rbx+Need.deps+V.data]
    mov rdi, [rax+ND.fn]
    mov esi, [rax+ND.idx]
    lea edx, [r13+1]
    call need_holds
    test al, al
    je .no
    inc r12d
    jmp .deps
.yes:
    mov eax, 1
    jmp .done
.no:
    xor eax, eax
.done:
    pop r13
    pop r12
    pop rbx
    ret

; bool needs_possible(Func *f)
;   Can this function's needs be left to its callers (are all its calls seen)?
;   rdi = f
needs_possible:
    xor eax, eax
    mov rcx, [rdi+Func.decl]
    test rcx, rcx
    je .ret
    cmp byte [rdi+Func.is_lambda], 0
    jne .ret
    cmp byte [rdi+Func.is_task], 0
    jne .ret
    cmp byte [rdi+Func.is_generator], 0
    jne .ret
    cmp dword [rcx+FuncDecl.foreign], 0
    jne .ret
    cmp rdi, [main_func]
    je .ret
    mov eax, 1
.ret:
    ret

; ======================================================================== places

; bool key_of(CExpr *e, Key *k, bool *heap)
;   The key of a place: a local variable and up to three field, tuple or `?` steps.
;   heap is set when a step goes through an object.
;   rdi = e, rsi = k, rdx = heap;  rbx = e, r12 = k, r13 = heap
key_of:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [rbx+CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_TUPLE_GET
    je .tuple
    cmp eax, CE_OPT_GET
    je .opt
    cmp eax, CE_UPCAST
    je .cast
    cmp eax, CE_DOWNCAST
    je .cast
    jmp .no
.var:
    mov rax, [rbx+CExpr.var]
    cmp byte [rax+CVar.is_global], 0
    jne .no
    cmp qword [rax+CVar.alias], 0
    jne .no
    mov [r12+Key.root], rax
    mov dword [r12+Key.nf], 0
    jmp .yes
.cast:
    mov rdi, [rbx+CExpr.a]
    call key_of
    jmp .done
.field:
    call .inner
    test al, al
    je .no
    mov rax, [rbx+CExpr.a]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_CLASS
    jne .field_step
    mov byte [r13], 1
.field_step:
    mov eax, [rbx+CExpr.index]
    jmp .step
.tuple:
    call .inner
    test al, al
    je .no
    mov eax, [rbx+CExpr.index]
    add eax, 1000
    jmp .step
.opt:
    call .inner
    test al, al
    je .no
    mov eax, -2
.step:                                ; k->f[k->nf++] = eax
    movsxd rcx, dword [r12+Key.nf]
    mov [r12+Key.f+rcx*4], eax
    inc dword [r12+Key.nf]
.yes:
    mov eax, 1
    jmp .done
.no:
    xor eax, eax
.done:
    pop r13
    pop r12
    pop rbx
    ret
.inner:                               ; key_of(e->a, k, heap) && k->nf < 3
    sub rsp, 8
    mov rdi, [rbx+CExpr.a]
    mov rsi, r12
    mov rdx, r13
    call key_of
    add rsp, 8
    test al, al
    je .inner_ret
    xor eax, eax
    cmp dword [r12+Key.nf], 3
    setl al
.inner_ret:
    ret

; CVar *place_root_var(CExpr *p, bool *heap)
;   The variable a place belongs to; heap is set when it is a global or reached
;   through an object, and NULL is returned for a place not in a variable.
;   rdi = p, rsi = heap
place_root_var:
.loop:
    mov eax, [rdi+CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .down
    cmp eax, CE_MAP_GET
    je .down
    cmp eax, CE_TUPLE_GET
    je .down
    cmp eax, CE_OPT_GET
    je .down
    cmp eax, CE_UPCAST
    je .down
    cmp eax, CE_DOWNCAST
    je .down
    mov byte [rsi], 1
    xor eax, eax
    ret
.var:
    mov rax, [rdi+CExpr.var]
    cmp byte [rax+CVar.is_global], 0
    je .ret
    mov byte [rsi], 1
.ret:
    ret
.field:
    mov rax, [rdi+CExpr.a]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_CLASS
    jne .down
    mov byte [rsi], 1
.down:
    mov rdi, [rdi+CExpr.a]
    jmp .loop

; Val ev_loc(State *st, CExpr *e, bool run)
;   The value (or length) held at a place that has a key. A place not known yet
;   gets a new symbol, kept so that later reads agree with this one.
;   rdi = out, rsi = st, rdx = e
;   rbx = out, r12 = st, r13 = e, r14 = e->type; frame: [rsp] Key, [rsp+24] heap
ev_loc:
    PENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, [r13+CExpr.type]
    mov byte [rsp+24], 0
    mov rdi, r14
    call int_like
    test al, al
    jne .kind_ok
    mov rdi, r14
    call seq_like
    test al, al
    je .none
.kind_ok:
    mov rdi, r13
    lea rsi, [rsp]
    lea rdx, [rsp+24]
    call key_of
    test al, al
    je .none
    mov rdi, r12
    lea rsi, [rsp]
    call bind_find
    test rax, rax
    je .fresh
    mov byte [rbx+Val.has], 1
    lea rdi, [rbx+Val.lin]
    lea rsi, [rax+Bind.val]
    COPYB rdi, rsi, Lin_size
    jmp .done
.fresh:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call fresh_val
    mov rdi, r14
    call seq_like
    mov rdi, r12
    lea rsi, [rsp]
    lea rdx, [rbx+Val.lin]
    movzx ecx, al
    movzx r8d, byte [rsp+24]
    call bind_set
    jmp .done
.none:
    ZEROB rbx, Val_size
.done:
    mov rax, rbx
    PLEAVE

; void set_place(State *st, CExpr *place, const Val *v)
;   The place has just been given a new value (or, for a list, a new length).
;   rdi = st, rsi = place, rdx = v
;   rbx = st, r12 = place, r13 = v, r14d = has_key, r15 = place->type
;   frame: [rsp] Key k, [rsp+24] heap, [rsp+25] through, [rsp+32] Val (a fresh value)
set_place:
    PENTER 176
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov byte [rsp+24], 0
    mov byte [rsp+25], 0
    mov rdi, r12
    lea rsi, [rsp]
    lea rdx, [rsp+24]
    call key_of
    movzx r14d, al
    mov rdi, r12
    lea rsi, [rsp+25]
    call place_root_var
    cmp byte [rsp+25], 0
    je .not_through
    mov rdi, rbx
    mov rsi, r12
    call clobber_written
.not_through:
    test r14d, r14d
    je .done
    mov rdi, rbx
    lea rsi, [rsp]
    call forget_under
    mov r15, [r12+CExpr.type]
    mov rdi, r15
    call int_like
    test al, al
    jne .kind_ok
    mov rdi, r15
    call seq_like
    test al, al
    je .done
.kind_ok:
    cmp byte [r13+Val.has], 0
    jne .bind
    lea rdi, [rsp+32]
    mov rsi, rbx
    mov rdx, r15
    call fresh_val
    lea r13, [rsp+32]
.bind:
    mov rdi, r15
    call seq_like
    mov rdi, rbx
    lea rsi, [rsp]
    lea rdx, [r13+Val.lin]
    movzx ecx, al
    movzx r8d, byte [rsp+24]
    call bind_set
.done:
    PLEAVE

; bool in_range(State *st, const Val *v, Type *t)
;   Does the value certainly fit in t?
;   rdi = st, rsi = v, rdx = t;  rbx = st, r12 = v; frame: [rsp] lo, hi
in_range:
    PENTER 32
    mov rbx, rdi
    mov r12, rsi
    cmp byte [r12+Val.has], 0
    je .no
    mov rdi, rdx
    lea rsi, [rsp]
    call type_range
    test al, al
    je .no
    mov rdi, rbx
    lea rsi, [r12+Val.lin]
    mov rdx, [rsp]
    mov rcx, [rsp+8]
    call ent_ge_c
    test al, al
    je .no
    mov rdi, rbx
    lea rsi, [r12+Val.lin]
    mov rdx, [rsp+16]
    mov rcx, [rsp+24]
    call ent_le_c
    PLEAVE
.no:
    xor eax, eax
    PLEAVE

; ======================================================================== calls

; Val ev_call(State *st, CExpr *e)            a CE_CALL or CE_CALL_VIRT
;   Works out the arguments; asks whether this call shows what the callee was found
;   to need from its callers; with a contract, checks the `requires` against the
;   arguments and takes over what the `ensures` say; forgets what the call may change.
;   rdi = out, rsi = st, rdx = e
;   rbx = st, r12 = e, r13 = f (the callee), r14 = av (the arguments' values),
;   r15 = post (what each `ref` argument holds afterwards)
EC_OUT    equ 0
EC_N      equ 8             ; e->nargs
EC_OFF    equ 12            ; 1 when the receiver is argument 0
EC_DIRECT equ 16            ; the callee is known exactly
EC_Q      equ 20            ; need index
EC_G      equ 24            ; goal index in the need
EC_T      equ 28            ; term index / parameter index
EC_ALL    equ 32            ; every `requires` proved
EC_BASE   equ 40            ; st->facts before the call
EC_DBASE  equ 48            ; st->diseq before the call
EC_SC     equ 64            ; State sc (48)
EC_KEY    equ 112           ; Key (24)
EC_SUB    equ 144           ; Lin sub
EC_NEXT   equ 272           ; Lin next
EC_JUNK   equ 400           ; Val (an ignored result)
EC_TMP    equ 544           ; FactNode *tmp[96]
EC_NT     equ 1312
EC_WHAT   equ 1320
EC_WHY    equ 1328          ; Missing why: the question the first failing `requires` left open
EC_BAD    equ 1488          ; which `requires` failed first, or -1
EC_SIZE   equ 1496
ev_call:
    PENTER EC_SIZE
    mov [rsp+EC_OUT], rdi
    mov rbx, rsi
    mov r12, rdx
    mov r13, [r12+CExpr.fn]
    mov eax, [r12+CExpr.nargs]
    mov [rsp+EC_N], eax
    lea edi, [rax+1]
    imul rdi, rdi, Val_size
    call xalloc
    mov r14, rax
    xor r15d, r15d
.args:
    cmp r15d, [rsp+EC_N]
    jge .args_done
    imul rdi, r15, Val_size
    add rdi, r14
    mov rsi, rbx
    mov rax, [r12+CExpr.args]
    mov rdx, [rax+r15*8]
    mov ecx, 1
    call ev
    inc r15d
    jmp .args
.args_done:
    ; off = f->is_method && !(f->is_ctor && n == f->nparams)
    xor eax, eax
    cmp byte [r13+Func.is_method], 0
    je .off_set
    mov eax, 1
    cmp byte [r13+Func.is_ctor], 0
    je .off_set
    mov ecx, [rsp+EC_N]
    cmp ecx, [r13+Func.nparams]
    jne .off_set
    xor eax, eax
.off_set:
    mov [rsp+EC_OFF], eax
    ; direct = e->kind == CE_CALL || !f->has_overrides
    mov eax, 1
    cmp dword [r12+CExpr.kind], CE_CALL
    je .direct_set
    movzx eax, byte [r13+Func.has_overrides]
    xor eax, 1
.direct_set:
    mov [rsp+EC_DIRECT], eax
    mov rdi, [rsp+EC_OUT]
    ZEROB rdi, Val_size               ; res = NOVAL
    mov edi, [rsp+EC_N]
    inc edi
    imul rdi, rdi, Val_size
    call xalloc
    mov r15, rax
    cmp dword [recording_off], 0
    jne .needs_done
    ; ---- what the callee's body was found to need: can this call show it?
    cmp byte [r13+Func.prove_done], 0
    jne .prove_done
    mov byte [r13+Func.needs_blocked], 1   ; not looked at yet: part of a circle of calls
.prove_done:
    mov dword [rsp+EC_Q], 0
.need_loop:
    mov rax, [r13+Func.needs]
    test rax, rax
    je .needs_done
    mov ecx, [rsp+EC_Q]
    cmp ecx, [rax+V.len]
    jge .needs_done
    mov dword [rsp+EC_G], 0
.goal_loop:
    call .cur_need                    ; rax = nd
    cmp byte [rax+Need.failed], 0
    jne .need_next
    mov ecx, [rsp+EC_G]
    cmp ecx, [rax+Need.ng]
    jge .need_next
    ; sub = the goal with each entry symbol replaced by this call's argument
    shl rcx, 7
    lea rcx, [rax+Need.g+rcx]         ; the goal
    lea rdi, [rsp+EC_SUB]
    mov rsi, [rcx+Lin.c]
    mov rdx, [rcx+Lin.c+8]
    call lin_const
    mov dword [rsp+EC_T], 0
.term_loop:
    call .cur_goal                    ; rax = goal
    mov ecx, [rsp+EC_T]
    cmp ecx, [rax+Lin.n]
    jge .terms_done
    mov edx, [rax+Lin.sym+rcx*4]
    ; pi = the (last) parameter whose entry symbol it is
    mov esi, -1
    xor edi, edi
    mov r8, [r13+Func.entry_syms]
.find_param:
    cmp edi, [r13+Func.nparams]
    jge .param_found
    cmp [r8+rdi*4], edx
    jne .find_next
    mov esi, edi
.find_next:
    inc edi
    jmp .find_param
.param_found:
    test esi, esi
    js .goal_failed
    add esi, [rsp+EC_OFF]
    cmp esi, [rsp+EC_N]
    jge .goal_failed
    movsxd rsi, esi
    imul rdx, rsi, Val_size
    add rdx, r14
    cmp byte [rdx+Val.has], 0
    je .goal_failed
    add rdx, Val.lin
    mov rcx, [rax+Lin.coef+rcx*8]
    mov r8, rcx
    sar r8, 63
    lea rdi, [rsp+EC_NEXT]
    lea rsi, [rsp+EC_SUB]
    call lin_addmul
    test al, al
    je .goal_failed
    lea rdi, [rsp+EC_SUB]
    lea rsi, [rsp+EC_NEXT]
    COPYB rdi, rsi, Lin_size
    inc dword [rsp+EC_T]
    jmp .term_loop
.goal_failed:
    call .cur_need
    mov byte [rax+Need.failed], 1
    jmp .need_next
.terms_done:
    mov rdi, rbx
    lea rsi, [rsp+EC_SUB]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    test al, al
    jne .goal_next
    cmp r13, [cur_fn]
    je .goal_failed
    lea rdi, [rsp+EC_SUB]
    call lin_on_entry
    test al, al
    je .goal_failed
    ; not known here, but it only concerns this function's own parameters: its
    ; callers are asked in turn
    mov rdi, [cur_fn]
    call need_list
    mov [rsp+EC_WHAT], rax            ; mine
    mov rdi, rax
    mov esi, Need_size
    call vec_slot
    mov rdi, rax
    ZEROB rdi, Need_size
    lea rsi, [rsp+EC_SUB]
    COPYB rdi, rsi, Lin_size          ; relay.g[0] = sub
    mov dword [rdi+Need.ng], 1
    mov rax, [r12+CExpr.loc]
    mov [rdi+Need.loc], rax
    mov eax, [r12+CExpr.loc+8]
    mov [rdi+Need.loc+8], eax
    call .cur_need
    lea rdi, [rax+Need.deps]
    mov esi, ND_size
    call vec_slot
    mov rcx, [cur_fn]
    mov [rax+ND.fn], rcx
    mov rcx, [rsp+EC_WHAT]
    mov ecx, [rcx+V.len]
    dec ecx
    mov [rax+ND.idx], ecx
.goal_next:
    inc dword [rsp+EC_G]
    jmp .goal_loop
.need_next:
    inc dword [rsp+EC_Q]
    jmp .need_loop
.needs_done:
    cmp dword [rsp+EC_DIRECT], 0
    je .indirect
    cmp dword [r13+Func.nreq], 0
    jne .contract
    cmp dword [r13+Func.nens], 0
    je .indirect
.contract:
    ; ---- the callee's contract, looked at in a copy of the state where its
    ; parameters hold the arguments
    mov rax, [rbx+St.facts]
    mov [rsp+EC_BASE], rax
    mov rax, [rbx+St.diseq]
    mov [rsp+EC_DBASE], rax
    lea rdi, [rsp+EC_SC]
    mov rsi, rbx
    call st_copy
    mov rsi, [r13+Func.this_var]
    test rsi, rsi
    je .no_this
    lea rdi, [rsp+EC_SC]
    call forget_root
.no_this:
    mov dword [rsp+EC_T], 0
.param_loop:
    call .param_in_range              ; rax = params[i], or 0 when done
    test rax, rax
    je .params_bound
    call .set_key
    lea rdi, [rsp+EC_SC]
    mov rsi, rax
    call forget_root
    mov eax, [rsp+EC_T]
    add eax, [rsp+EC_OFF]
    imul rax, rax, Val_size
    add rax, r14
    cmp byte [rax+Val.has], 0
    je .param_next
    lea rdx, [rax+Val.lin]
    mov rax, [rsp+EC_KEY+Key.root]
    mov [rsp+EC_WHAT], rdx
    mov rdi, [rax+CVar.type]
    call seq_like
    movzx ecx, al
    lea rdi, [rsp+EC_SC]
    lea rsi, [rsp+EC_KEY]
    mov rdx, [rsp+EC_WHAT]
    xor r8d, r8d
    call bind_set
.param_next:
    inc dword [rsp+EC_T]
    jmp .param_loop
.params_bound:
    cmp dword [r13+Func.nreq], 0
    je .requires_done
    inc dword [recording_off]
    mov dword [rsp+EC_ALL], 1
    mov dword [rsp+EC_BAD], -1
    lea rdi, [rsp+EC_WHY]
    ZEROB rdi, Missing_size
    mov dword [rsp+EC_T], 0
.req_loop:
    mov ecx, [rsp+EC_T]
    cmp ecx, [r13+Func.nreq]
    jge .req_done
    call .req_cond                    ; rax = f->req[i]->e
    lea rdi, [rsp+EC_JUNK]
    lea rsi, [rsp+EC_SC]
    mov rdx, rax
    mov ecx, 1
    call ev
    call .req_cond
    lea rdi, [rsp+EC_SC]
    mov rsi, rax
    call prove
    test al, al
    jne .req_shown
    mov dword [rsp+EC_ALL], 0
    cmp dword [rsp+EC_BAD], 0
    jge .req_shown
    mov eax, [rsp+EC_T]               ; the first one that fails is the one reported
    mov [rsp+EC_BAD], eax
    call .req_cond
    mov rdi, rax
    call plain_cond
    test al, al
    je .req_shown
    lea rdi, [rsp+EC_WHY]
    COPYB rdi, missing, Missing_size
.req_shown:
    call .req_cond                    ; it holds once the call has returned
    lea rdi, [rsp+EC_SC]
    mov rsi, rax
    mov edx, 1
    call assume
    inc dword [rsp+EC_T]
    jmp .req_loop
.req_done:
    dec dword [recording_off]
    jne .requires_done
    cmp dword [rsp+EC_ALL], 0
    jne .req_all
    mov byte [r13+Func.caller_unproved], 1
.req_all:
    lea rsi, [rsp+EC_WHY]
    COPYB missing, rsi, Missing_size
    lea rdi, [fmt_req_detail]
    mov rsi, [r13+Func.name]
    xor eax, eax
    call xfmt
    mov [rsp+EC_WHAT], rax
    lea rdi, [fmt_req_what]
    mov rsi, [r13+Func.name]
    xor eax, eax
    call xfmt
    mov rcx, rax
    mov r8, [rsp+EC_WHAT]
    mov edx, [rsp+EC_ALL]
    mov rdi, [r12+CExpr.loc]
    mov esi, [r12+CExpr.loc+8]
    call oblige_at
    cmp dword [rsp+EC_ALL], 0
    jne .requires_done
    cmp byte [cur_strict], 0
    je .requires_done
    movsxd rcx, dword [rsp+EC_BAD]    ; point at the clause that was not shown
    mov rax, [r13+Func.req]
    mov rax, [rax+rcx*8]
    mov rdi, [rax+CStmt.loc]
    mov esi, [rax+CStmt.loc+8]
    lea rdx, [fmt_req_this]
    mov rcx, [r13+Func.name]
    xor eax, eax
    call note_at
.requires_done:
    mov rdi, [rsp+EC_OUT]
    lea rsi, [rsp+EC_SC]
    mov rdx, [r12+CExpr.type]
    call fresh_val
    ; `ensures` talks about the values after the call: `ref` parameters get new
    ; unknown values first
    mov dword [rsp+EC_T], 0
.ref_loop:
    call .param_in_range
    test rax, rax
    je .refs_done
    cmp byte [rax+CVar.is_ref], 0
    je .ref_next
    call .set_key
    lea rdi, [rsp+EC_SC]
    mov rsi, rax
    call forget_root
    mov eax, [rsp+EC_T]
    add eax, [rsp+EC_OFF]
    imul rdi, rax, Val_size
    add rdi, r15
    mov [rsp+EC_WHAT], rdi
    lea rsi, [rsp+EC_SC]
    mov rax, [rsp+EC_KEY+Key.root]
    mov rdx, [rax+CVar.type]
    call fresh_val
    mov rax, [rsp+EC_WHAT]
    cmp byte [rax+Val.has], 0
    je .ref_next
    mov rax, [rsp+EC_KEY+Key.root]
    mov rdi, [rax+CVar.type]
    call seq_like
    movzx ecx, al
    lea rdi, [rsp+EC_SC]
    lea rsi, [rsp+EC_KEY]
    mov rdx, [rsp+EC_WHAT]
    add rdx, Val.lin
    xor r8d, r8d
    call bind_set
.ref_next:
    inc dword [rsp+EC_T]
    jmp .ref_loop
.refs_done:
    cmp dword [r13+Func.nens], 0
    je .carry
    mov rax, [r13+Func.ens_result]
    test rax, rax
    je .carry
    call .set_key
    lea rdi, [rsp+EC_SC]
    mov rsi, rax
    call forget_root
    mov rax, [rsp+EC_OUT]
    cmp byte [rax+Val.has], 0
    je .ens_eval
    mov rdi, [r12+CExpr.type]
    call seq_like
    movzx ecx, al
    lea rdi, [rsp+EC_SC]
    lea rsi, [rsp+EC_KEY]
    mov rdx, [rsp+EC_OUT]
    add rdx, Val.lin
    xor r8d, r8d
    call bind_set
.ens_eval:
    inc dword [recording_off]
    mov dword [rsp+EC_T], 0
.ens_loop:
    mov ecx, [rsp+EC_T]
    cmp ecx, [r13+Func.nens]
    jge .ens_done
    lea rdi, [rsp+EC_JUNK]
    lea rsi, [rsp+EC_SC]
    mov rax, [r13+Func.ens]
    mov rdx, [rax+rcx*8]
    mov ecx, 1
    call ev
    lea rdi, [rsp+EC_SC]
    mov ecx, [rsp+EC_T]
    mov rax, [r13+Func.ens]
    mov rsi, [rax+rcx*8]
    mov edx, 1
    call assume
    inc dword [rsp+EC_T]
    jmp .ens_loop
.ens_done:
    dec dword [recording_off]
.carry:
    ; carry what was learned over to the caller, oldest first
    mov rsi, [rsp+EC_SC+St.facts]
    mov rdx, [rsp+EC_BASE]
    call .collect
    lea rsi, [add_fact]
    call .replay
    mov rsi, [rsp+EC_SC+St.diseq]
    mov rdx, [rsp+EC_DBASE]
    call .collect
    lea rsi, [add_diseq]
    call .replay
    cmp byte [rsp+EC_SC+St.dead], 0
    je .changes
    mov byte [rbx+St.dead], 1
    jmp .changes
.indirect:
    cmp dword [r13+Func.nreq], 0
    je .no_req
    cmp dword [recording_off], 0
    jne .no_req
    mov byte [r13+Func.caller_unproved], 1
.no_req:
    mov rdi, [rsp+EC_OUT]
    mov rsi, rbx
    mov rdx, [r12+CExpr.type]
    call fresh_val
    ; the library's min and max, on whole numbers
    cmp qword [r13+Func.decl], 0
    je .changes
    mov rax, [r13+Func.module]
    test rax, rax
    je .changes
    cmp byte [rax+Module.is_lib], 0
    je .changes
    cmp dword [rsp+EC_N], 2
    jne .changes
    mov rax, [rsp+EC_OUT]
    cmp byte [rax+Val.has], 0
    je .changes
    cmp byte [r14+Val.has], 0
    je .changes
    cmp byte [r14+Val_size+Val.has], 0
    je .changes
    mov rdi, [r12+CExpr.type]
    call int_like
    test al, al
    je .changes
    mov rdi, [r13+Func.name]
    lea rsi, [str_min]
    call strcmp
    test eax, eax
    jne .not_min
    lea rsi, [r14+Val.lin]            ; a >= res, b >= res
    mov rdx, [rsp+EC_OUT]
    add rdx, Val.lin
    call .ge0
    lea rsi, [r14+Val_size+Val.lin]
    mov rdx, [rsp+EC_OUT]
    add rdx, Val.lin
    call .ge0
    jmp .changes
.not_min:
    mov rdi, [r13+Func.name]
    lea rsi, [str_max]
    call strcmp
    test eax, eax
    jne .changes
    mov rsi, [rsp+EC_OUT]             ; res >= a, res >= b
    add rsi, Val.lin
    lea rdx, [r14+Val.lin]
    call .ge0
    mov rsi, [rsp+EC_OUT]
    add rsi, Val.lin
    lea rdx, [r14+Val_size+Val.lin]
    call .ge0
.changes:
    ; ---- what the call may have changed
    mov rdi, r12
    call call_changes_objects
    test al, al
    je .no_clobber
    mov rdi, rbx
    call clobber_heap
.no_clobber:
    mov dword [rsp+EC_T], 0
.set_loop:
    mov ecx, [rsp+EC_T]
    cmp ecx, [rsp+EC_N]
    jge .done
    mov rax, [r12+CExpr.refs]
    test rax, rax
    je .not_ref
    cmp byte [rax+rcx], 0
    je .not_ref
    imul rdx, rcx, Val_size           ; a `ref` argument: what the callee left
    add rdx, r15
    jmp .set_it
.not_ref:
    ; the receiver of a struct method
    test ecx, ecx
    jne .set_next
    cmp dword [rsp+EC_OFF], 0
    je .set_next
    mov rax, [r13+Func.owner]
    test rax, rax
    je .set_next
    cmp dword [rax+Type.kind], TY_STRUCT
    jne .set_next
    lea rdx, [novalue]
.set_it:
    mov rdi, rbx
    mov rax, [r12+CExpr.args]
    mov rsi, [rax+rcx*8]
    call set_place
.set_next:
    inc dword [rsp+EC_T]
    jmp .set_loop
.done:
    mov rax, [rsp+EC_OUT]
    PLEAVE

; ev_call's helpers. They run in ev_call's frame: their rsp is ev_call's rsp - 8,
; so ev_call's locals are at [rsp+8+...], and they keep rsp aligned for calls.

; rax = &f->needs->data[q]
.cur_need:
    mov rax, [r13+Func.needs]
    movsxd rcx, dword [rsp+8+EC_Q]
    imul rcx, rcx, Need_size
    add rcx, [rax+V.data]
    mov rax, rcx
    ret

; rax = &f->needs->data[q].g[g]
.cur_goal:
    mov rax, [r13+Func.needs]
    movsxd rcx, dword [rsp+8+EC_Q]
    imul rcx, rcx, Need_size
    mov rax, [rax+V.data]
    add rax, rcx
    movsxd rcx, dword [rsp+8+EC_G]
    shl rcx, 7
    add rax, rcx
    ret

; rax = f->params[i] while i < f->nparams && i + off < n, else 0   (i = [EC_T])
.param_in_range:
    xor eax, eax
    mov ecx, [rsp+8+EC_T]
    cmp ecx, [r13+Func.nparams]
    jge .pir_ret
    mov edx, ecx
    add edx, [rsp+8+EC_OFF]
    cmp edx, [rsp+8+EC_N]
    jge .pir_ret
    mov rax, [r13+Func.params]
    mov rax, [rax+rcx*8]
.pir_ret:
    ret

; Key = { rax, 0, {0} }; rax is kept
.set_key:
    mov [rsp+8+EC_KEY+Key.root], rax
    mov qword [rsp+8+EC_KEY+Key.nf], 0
    mov qword [rsp+8+EC_KEY+Key.f+4], 0
    ret

; rax = f->req[i]->e   (i = [EC_T])
.req_cond:
    movsxd rcx, dword [rsp+8+EC_T]
    mov rax, [r13+Func.req]
    mov rax, [rax+rcx*8]
    mov rax, [rax+CStmt.e]
    ret

; add_ge(st, rsi, rdx, 0)
.ge0:
    sub rsp, 8
    mov rdi, rbx
    xor ecx, ecx
    xor r8d, r8d
    call add_ge
    add rsp, 8
    ret

; tmp[0..nt) = the nodes of list rsi up to node rdx (at most 96), newest first
.collect:
    xor ecx, ecx
.col_loop:
    test rsi, rsi
    je .col_done
    cmp rsi, rdx
    je .col_done
    cmp ecx, 96
    jge .col_done
    mov [rsp+8+EC_TMP+rcx*8], rsi
    inc ecx
    mov rsi, [rsi+FN.next]
    jmp .col_loop
.col_done:
    mov [rsp+8+EC_NT], ecx
    ret

; for i = nt-1 down to 0: rsi(st, &tmp[i]->l)   (rsi = add_fact or add_diseq)
.replay:
    push rsi
.rep_loop:
    dec dword [rsp+16+EC_NT]
    js .rep_done
    movsxd rcx, dword [rsp+16+EC_NT]
    mov rsi, [rsp+16+EC_TMP+rcx*8]
    mov rdi, rbx
    call [rsp]
    jmp .rep_loop
.rep_done:
    pop rsi
    ret

section .rodata
fmt_req_what:   db "requires of %s", 0
fmt_req_detail: db "cannot show that the `requires` of `%s` holds here", 0
fmt_req_this:   db "`%s` requires this", 0
str_min:        db "min", 0
str_max:        db "max", 0
msg_par:        db "cannot show that each pass of the parallel loop stays in its own part of the list", 10, "note: this index must be at least `%s` times the stripe's width, and less than one width more", 0
align 16
novalue:        times Val_size db 0     ; NOVAL: no value known
section .text

; void par_oblige(State *st, CExpr *e, const Val *i)
;   A pass of a parallel loop must stay inside its own stripe of a list it changes:
;   d * w <= i < d * w + w, where d is different in every pass and w is the
;   stripe's width.   rdi = st, rsi = e, rdx = i
;   rbx = st, r12 = e, r13 = i
PO_DV     equ 0             ; CExpr dv: the pass number d
PO_MUL    equ 176           ; CExpr mul: d * w
PO_P      equ 352           ; Val p
PO_W      equ 496           ; Val w
PO_TOP    equ 640           ; Lin top
PO_SIZE   equ 768
par_oblige:
    cmp byte [rsi+CExpr.par_check], 0
    je .ret
    cmp dword [recording_off], 0
    jne .ret
    PENTER PO_SIZE
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    lea rdi, [rsp+PO_DV]
    ZEROB rdi, 2 * CExpr_size
    mov rax, [t_int]
    mov rcx, [r12+CExpr.loc]
    mov edx, [r12+CExpr.loc+8]
    mov dword [rsp+PO_DV+CExpr.kind], CE_VAR
    mov [rsp+PO_DV+CExpr.type], rax
    mov rsi, [r12+CExpr.var]
    mov [rsp+PO_DV+CExpr.var], rsi
    mov [rsp+PO_DV+CExpr.loc], rcx
    mov [rsp+PO_DV+CExpr.loc+8], edx
    mov dword [rsp+PO_MUL+CExpr.kind], CE_BINOP
    mov dword [rsp+PO_MUL+CExpr.op], OP_MUL
    mov [rsp+PO_MUL+CExpr.type], rax
    lea rsi, [rsp+PO_DV]
    mov [rsp+PO_MUL+CExpr.a], rsi
    mov rsi, [r12+CExpr.c]
    mov [rsp+PO_MUL+CExpr.b], rsi
    mov [rsp+PO_MUL+CExpr.loc], rcx
    mov [rsp+PO_MUL+CExpr.loc+8], edx
    lea rdi, [rsp+PO_P]
    mov rsi, rbx
    lea rdx, [rsp+PO_MUL]
    mov ecx, 1
    call ev
    lea rdi, [rsp+PO_W]
    mov rsi, rbx
    mov rdx, [r12+CExpr.c]
    mov ecx, 1
    call ev
    xor r14d, r14d                    ; ok
    cmp byte [r13+Val.has], 0
    je .decided
    cmp byte [rsp+PO_P+Val.has], 0
    je .decided
    cmp byte [rsp+PO_W+Val.has], 0
    je .decided
    mov rdi, rbx                      ; i >= d * w
    lea rsi, [r13+Val.lin]
    lea rdx, [rsp+PO_P+Val.lin]
    xor ecx, ecx
    xor r8d, r8d
    call ent_ge
    test al, al
    je .decided
    lea rdi, [rsp+PO_TOP]             ; top = d * w + w
    lea rsi, [rsp+PO_P+Val.lin]
    lea rdx, [rsp+PO_W+Val.lin]
    mov ecx, 1
    xor r8d, r8d
    call lin_addmul
    test al, al
    je .decided
    mov rdi, rbx                      ; top >= i + 1
    lea rsi, [rsp+PO_TOP]
    lea rdx, [r13+Val.lin]
    mov ecx, 1
    xor r8d, r8d
    call ent_ge
    movzx r14d, al
.decided:
    mov [r12+CExpr.par_proved], r14b
    inc dword [cur_total]
    test r14d, r14d
    je .fail
    inc dword [cur_proved]
    jmp .forget
.fail:
    mov rdi, [r12+CExpr.loc]
    mov esi, [r12+CExpr.loc+8]
    lea rdx, [msg_par]
    mov rax, [r12+CExpr.var]
    mov rcx, [rax+CVar.name]
    xor eax, eax
    call error_at
.forget:
    mov byte [missing+Missing.set], 0
    PLEAVE
.ret:
    ret

; ======================================================================== built-in operations

; Val ev_intr(State *st, CExpr *e)            a CE_INTR
;   rdi = out, rsi = st, rdx = e
;   rbx = out, r12 = st, r13 = e, r14 = e->args, r15d = i
;   frame: v[4] (the first four arguments' values), r, Lin one, Lin m, lo/hi
EI_V      equ 0             ; Val v[4]  (576)
EI_R      equ 576           ; Val r
EI_ONE    equ 720           ; Lin one
EI_M      equ 848           ; Lin m
EI_LOHI   equ 976           ; __int128 lo, hi
EI_SIZE   equ 1008
%define EI_V0 (EI_V)
%define EI_V1 (EI_V + Val_size)
ev_intr:
    PENTER EI_SIZE
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, [r13+CExpr.args]
    lea rdi, [rsp+EI_V]
    ZEROB rdi, 5 * Val_size           ; v[0..3] and r = NOVAL
    xor r15d, r15d
.args:
    cmp r15d, [r13+CExpr.nargs]
    jge .args_done
    cmp r15d, 4
    jge .args_done
    imul rdi, r15, Val_size
    lea rdi, [rsp+EI_V+rdi]
    mov rsi, r12
    mov rdx, [r14+r15*8]
    mov ecx, 1
    call ev
    inc r15d
    jmp .args
.args_done:
    lea rdi, [rsp+EI_ONE]
    mov esi, 1
    xor edx, edx
    call lin_const
    ZEROB rbx, Val_size               ; the result is NOVAL unless set below
    mov eax, [r13+CExpr.op]
    cmp eax, I_STREAM_NEXT
    je .stream_next
    cmp eax, I_PAR_FOR
    je .par
    cmp eax, I_PAR_RUN
    je .par
    cmp eax, I_FOREIGN
    je .fresh
    cmp eax, I_LIST_EXTEND
    je .extend
    cmp eax, I_LIST_UNIQUE
    je .done
    cmp eax, I_PAR_CHUNKS
    je .new_nonneg
    cmp eax, I_LEN
    je .len
    cmp eax, I_LIST_PUSH
    je .push
    cmp eax, I_LIST_POP
    je .pop
    cmp eax, I_LIST_INSERT
    je .insert
    cmp eax, I_LIST_REMOVE_AT
    je .remove_at
    cmp eax, I_LIST_CLEAR
    je .clear
    cmp eax, I_LIST_CONCAT
    je .concat
    cmp eax, I_STR_CONCAT
    je .concat
    cmp eax, I_LIST_REPEAT
    je .repeat
    cmp eax, I_STR_FROM_BYTES
    je .same_len
    cmp eax, I_STR_BYTES
    je .same_len
    cmp eax, I_STR_CHARLEN
    je .charlen
    cmp eax, I_MAP_SET
    je .map_change
    cmp eax, I_MAP_REMOVE
    je .map_change
    cmp eax, I_MAP_CLEAR
    je .map_change
    cmp eax, I_SET_ADD
    je .map_change
    cmp eax, I_MAP_CAP
    je .map_cap
    cmp eax, I_ABS
    je .abs
    cmp eax, I_EXIT
    je .exit
    jmp .fresh

.stream_next:                         ; runs a piece of some generator's body
    mov rdi, r12
    call clobber_heap
    jmp .fresh
.par:
    mov rdi, r12
    call clobber_heap
    jmp .done
.extend:                              ; len(a) + len(b)
    cmp byte [rsp+EI_V0+Val.has], 0
    je .set_a0
    cmp byte [rsp+EI_V1+Val.has], 0
    je .set_a0
    lea rdi, [rsp+EI_R+Val.lin]
    lea rsi, [rsp+EI_V0+Val.lin]
    lea rdx, [rsp+EI_V1+Val.lin]
    mov ecx, 1
    xor r8d, r8d
    call lin_addmul
    mov [rsp+EI_R+Val.has], al
    jmp .set_a0
.new_nonneg:                          ; a new value at least 0
    call fresh_sym
    mov byte [rbx+Val.has], 1
    lea rdi, [rbx+Val.lin]
    mov esi, eax
    call lin_sym
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    call add_fact
    jmp .done
.len:
    cmp byte [rsp+EI_V0+Val.has], 0
    je .new_nonneg
    mov rdi, [r14]
    mov rdi, [rdi+CExpr.type]
    call seq_like
    test al, al
    je .new_nonneg
.give_v0:
    lea rsi, [rsp+EI_V0]
    COPYB rbx, rsi, Val_size
    jmp .done
.push:                                ; len + 1
    mov rcx, 1
    jmp .len_step
.pop:
    xor r15d, r15d                    ; ok = v0.has && v0 >= 1
    cmp byte [rsp+EI_V0+Val.has], 0
    je .pop_oblige
    mov rdi, r12
    lea rsi, [rsp+EI_V0+Val.lin]
    mov edx, 1
    xor ecx, ecx
    call ent_ge_c
    movzx r15d, al
.pop_oblige:
    mov rdi, r13
    mov esi, r15d
    STRLIT rdx, "empty list"
    STRLIT rcx, "cannot show that the list is not empty"
    call oblige
    mov rcx, -1
    call .len_change
    jmp .fresh
.insert:
    xor r15d, r15d                    ; 0 <= pos <= len
    call .pos_known
    test al, al
    je .insert_oblige
    mov rdi, r12
    lea rsi, [rsp+EI_V0+Val.lin]
    lea rdx, [rsp+EI_V1+Val.lin]
    xor ecx, ecx
    xor r8d, r8d
    call ent_ge
    movzx r15d, al
.insert_oblige:
    call .oblige_pos
    mov rcx, 1
.len_step:
    call .len_change
    jmp .done
.remove_at:
    xor r15d, r15d                    ; 0 <= pos < len
    call .pos_known
    test al, al
    je .remove_oblige
    mov rdi, r12
    lea rsi, [rsp+EI_V0+Val.lin]
    lea rdx, [rsp+EI_V1+Val.lin]
    mov ecx, 1
    xor r8d, r8d
    call ent_ge
    movzx r15d, al
.remove_oblige:
    call .oblige_pos
    mov rcx, -1
    call .len_change
    jmp .fresh
.clear:                               ; the length is 0
    mov byte [rsp+EI_R+Val.has], 1
    jmp .set_a0
.concat:
    cmp byte [rsp+EI_V0+Val.has], 0
    je .fresh
    cmp byte [rsp+EI_V1+Val.has], 0
    je .fresh
    lea rdi, [rsp+EI_R+Val.lin]
    lea rsi, [rsp+EI_V0+Val.lin]
    lea rdx, [rsp+EI_V1+Val.lin]
    mov ecx, 1
    xor r8d, r8d
    call lin_addmul
    test al, al
    je .fresh
.give_r:
    mov byte [rsp+EI_R+Val.has], 1
    lea rsi, [rsp+EI_R]
    COPYB rbx, rsi, Val_size
    jmp .done
.repeat:
    xor r15d, r15d                    ; the count is not negative
    cmp byte [rsp+EI_V1+Val.has], 0
    je .repeat_oblige
    mov rdi, r12
    lea rsi, [rsp+EI_V1+Val.lin]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    movzx r15d, al
.repeat_oblige:
    mov rdi, r13
    mov esi, r15d
    STRLIT rdx, "repeat count"
    STRLIT rcx, "cannot show that the repeat count is not negative"
    call oblige
    cmp byte [rsp+EI_V0+Val.has], 0
    je .fresh
    cmp byte [rsp+EI_V1+Val.has], 0
    je .fresh
    cmp dword [rsp+EI_V0+Val.lin+Lin.n], 0
    jne .repeat_second
    lea rdi, [rsp+EI_R+Val.lin]       ; constant * count
    lea rsi, [rsp+EI_V1+Val.lin]
    mov rdx, [rsp+EI_V0+Val.lin+Lin.c]
    mov rcx, [rsp+EI_V0+Val.lin+Lin.c+8]
    call lin_scale
    test al, al
    jne .give_r
.repeat_second:
    cmp dword [rsp+EI_V1+Val.lin+Lin.n], 0
    jne .fresh
    lea rdi, [rsp+EI_R+Val.lin]
    lea rsi, [rsp+EI_V0+Val.lin]
    mov rdx, [rsp+EI_V1+Val.lin+Lin.c]
    mov rcx, [rsp+EI_V1+Val.lin+Lin.c+8]
    call lin_scale
    test al, al
    jne .give_r
    jmp .fresh
.same_len:
    cmp byte [rsp+EI_V0+Val.has], 0
    jne .give_v0
    jmp .fresh
.charlen:                             ; 1 <= r <= 4
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [t_int]
    call fresh_val
    lea rdi, [rsp+EI_M]
    lea rsi, [rbx+Val.lin]
    COPYB rdi, rsi, Lin_size
    sub qword [rsp+EI_M+Lin.c], 1
    sbb qword [rsp+EI_M+Lin.c+8], 0
    mov rdi, r12
    lea rsi, [rsp+EI_M]
    call add_fact
    lea rdi, [rsp+EI_M]
    lea rsi, [rbx+Val.lin]
    call lin_neg
    add qword [rsp+EI_M+Lin.c], 4
    adc qword [rsp+EI_M+Lin.c+8], 0
    mov rdi, r12
    lea rsi, [rsp+EI_M]
    call add_fact
    jmp .done
.map_change:
    mov rdi, r12
    mov rsi, [r14]
    lea rdx, [novalue]
    call set_place
    jmp .done
.map_cap:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [t_int]
    call fresh_val
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    call add_fact
    jmp .done
.abs:
    mov r15, [r13+CExpr.type]
    mov rdi, r15
    call type_is_int
    test al, al
    je .done
    mov rdi, r15
    lea rsi, [rsp+EI_LOHI]
    call type_range
    mov rdi, r15
    call type_is_signed
    mov esi, 1                        ; ok = !signed || (v0.has && v0 >= lo + 1)
    test al, al
    je .abs_oblige
    xor esi, esi
    cmp byte [rsp+EI_V0+Val.has], 0
    je .abs_oblige
    mov rdi, r12
    lea rsi, [rsp+EI_V0+Val.lin]
    mov rdx, [rsp+EI_LOHI]
    mov rcx, [rsp+EI_LOHI+8]
    add rdx, 1
    adc rcx, 0
    call ent_ge_c
    movzx esi, al
.abs_oblige:
    mov rdi, r13
    STRLIT rdx, "overflow"
    STRLIT rcx, "cannot show that this does not overflow"
    call oblige
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r15
    call fresh_val
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    call add_fact
    cmp byte [rsp+EI_V0+Val.has], 0
    je .done
    mov rdi, r12                      ; r >= v
    lea rsi, [rbx+Val.lin]
    lea rdx, [rsp+EI_V0+Val.lin]
    xor ecx, ecx
    xor r8d, r8d
    call add_ge
    lea rdi, [rsp+EI_M]               ; r >= -v
    lea rsi, [rsp+EI_V0+Val.lin]
    call lin_neg
    test al, al
    je .done
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    lea rdx, [rsp+EI_M]
    xor ecx, ecx
    xor r8d, r8d
    call add_ge
    jmp .done
.exit:
    mov byte [r12+St.dead], 1
    jmp .done
.fresh:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+CExpr.type]
    call fresh_val
.done:
    mov rax, rbx
    PLEAVE

; ev_intr's helpers, run in its frame (rsp = ev_intr's rsp - 8).

; r = len(a[0]) + rcx when known; then set_place(st, a[0], r)
.len_change:
    sub rsp, 8
    cmp byte [rsp+16+EI_V0+Val.has], 0
    je .lc_set
    mov r8, rcx
    sar r8, 63
    lea rdi, [rsp+16+EI_R+Val.lin]
    lea rsi, [rsp+16+EI_V0+Val.lin]
    lea rdx, [rsp+16+EI_ONE]
    call lin_addmul
    mov [rsp+16+EI_R+Val.has], al
.lc_set:
    mov rdi, r12
    mov rsi, [r14]
    lea rdx, [rsp+16+EI_R]
    call set_place
    add rsp, 8
    ret

; al = v0.has && v1.has && v1 >= 0
.pos_known:
    sub rsp, 8
    xor eax, eax
    cmp byte [rsp+16+EI_V0+Val.has], 0
    je .pk_ret
    cmp byte [rsp+16+EI_V1+Val.has], 0
    je .pk_ret
    mov rdi, r12
    lea rsi, [rsp+16+EI_V1+Val.lin]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
.pk_ret:
    add rsp, 8
    ret

; oblige(e, r15d, "index", "cannot show that the position is inside the list")
.oblige_pos:
    sub rsp, 8
    mov rdi, r13
    mov esi, r15d
    STRLIT rdx, "index"
    STRLIT rcx, "cannot show that the position is inside the list"
    call oblige
    add rsp, 8
    ret

; set_place(st, a[0], r) and no value: the shared tail of .extend and .clear
.set_a0:
    mov rdi, r12
    mov rsi, [r14]
    lea rdx, [rsp+EI_R]
    call set_place
    jmp .done

; ======================================================================== arithmetic

; Val ev_binop(State *st, CExpr *e)           a CE_BINOP worked out for real
;   rdi = out (it also holds r), rsi = st, rdx = e
;   rbx = out, r12 = st, r13 = e, r14 = e->type, r15d = e->op / ok
EB_A      equ 0             ; Val a
EB_B      equ 144           ; Val b
EB_LOHI   equ 288           ; __int128 lo, hi
EB_ND     equ 320           ; Need nd
EB_L1     equ 656           ; Lin (lo_l, cq, nb)
EB_L2     equ 784           ; Lin (hi_l, up)
EB_OK     equ 912
EB_AN     equ 916
EB_BN     equ 920
EB_SIZE   equ 928
ev_binop:
    PENTER EB_SIZE
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    lea rdi, [rsp+EB_A]
    mov rsi, r12
    mov rdx, [r13+CExpr.a]
    mov ecx, 1
    call ev
    lea rdi, [rsp+EB_B]
    mov rsi, r12
    mov rdx, [r13+CExpr.b]
    mov ecx, 1
    call ev
    ZEROB rbx, Val_size
    mov r14, [r13+CExpr.type]
    mov rdi, r14
    call type_is_int
    test al, al
    je .done
    mov rdi, r14
    lea rsi, [rsp+EB_LOHI]
    call type_range
    mov r15d, [r13+CExpr.op]
    cmp r15d, OP_ADD
    je .linear
    cmp r15d, OP_SUB
    je .linear
    cmp r15d, OP_MUL
    je .linear
    cmp r15d, OP_DIV
    je .divide
    cmp r15d, OP_MOD
    je .divide
    cmp r15d, OP_SHL
    je .shift
    cmp r15d, OP_SHR
    je .shift
    cmp r15d, OP_BAND
    je .band
    jmp .other

; ---- + - *
.linear:
    cmp byte [r13+CExpr.wrapping], 0
    jne .fresh
    cmp byte [rsp+EB_A+Val.has], 0
    je .lin_checked
    cmp byte [rsp+EB_B+Val.has], 0
    je .lin_checked
    lea rdi, [rbx+Val.lin]
    lea rsi, [rsp+EB_A+Val.lin]
    lea rdx, [rsp+EB_B+Val.lin]
    cmp r15d, OP_ADD
    jne .not_add
    mov ecx, 1
    xor r8d, r8d
    call lin_addmul
    mov [rbx+Val.has], al
    jmp .lin_checked
.not_add:
    cmp r15d, OP_SUB
    jne .mul
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    mov [rbx+Val.has], al
    jmp .lin_checked
.mul:
    cmp dword [rsp+EB_A+Val.lin+Lin.n], 0
    jne .mul_b_const
    mov rsi, rdx                      ; constant a: a.c * b
    mov rdx, [rsp+EB_A+Val.lin+Lin.c]
    mov rcx, [rsp+EB_A+Val.lin+Lin.c+8]
    call lin_scale
    mov [rbx+Val.has], al
    jmp .lin_checked
.mul_b_const:
    cmp dword [rsp+EB_B+Val.lin+Lin.n], 0
    jne .mul_product
    mov rdx, [rsp+EB_B+Val.lin+Lin.c] ; constant b: b.c * a
    mov rcx, [rsp+EB_B+Val.lin+Lin.c+8]
    call lin_scale
    mov [rbx+Val.has], al
    jmp .lin_checked
.mul_product:
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rsp+EB_A+Val.lin]
    lea rcx, [rsp+EB_B+Val.lin]
    call product
.lin_checked:
    cmp byte [r13+CExpr.checked], 0
    je .lin_result
    ; ok = r.has && lo <= r <= hi
    mov dword [rsp+EB_OK], 0
    cmp byte [rbx+Val.has], 0
    je .lin_ok_known
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    mov rdx, [rsp+EB_LOHI]
    mov rcx, [rsp+EB_LOHI+8]
    call ent_ge_c
    test al, al
    je .lin_ok_known
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    mov rdx, [rsp+EB_LOHI+16]
    mov rcx, [rsp+EB_LOHI+24]
    call ent_le_c
    movzx eax, al
    mov [rsp+EB_OK], eax
.lin_ok_known:
    cmp dword [rsp+EB_OK], 0
    jne .lin_need
    ; two factors that each stay within 31 bits cannot overflow 64
    cmp r15d, OP_MUL
    jne .lin_need
    cmp dword [r14+Type.kind], TY_INT
    jne .lin_need
    cmp byte [rsp+EB_A+Val.has], 0
    je .lin_need
    cmp byte [rsp+EB_B+Val.has], 0
    je .lin_need
    lea rsi, [rsp+EB_A+Val.lin]
    call .within31
    test al, al
    je .lin_need
    lea rsi, [rsp+EB_B+Val.lin]
    call .within31
    movzx eax, al
    mov [rsp+EB_OK], eax
.lin_need:
    lea rdi, [rsp+EB_ND]
    ZEROB rdi, Need_size
    cmp dword [rsp+EB_OK], 0
    jne .lin_oblige
    cmp byte [rbx+Val.has], 0
    je .lin_oblige
    ; perhaps the callers can show that the result stays in range
    lea rdi, [rsp+EB_L1]
    mov rsi, [rsp+EB_LOHI]
    mov rdx, [rsp+EB_LOHI+8]
    call lin_const
    lea rdi, [rsp+EB_L2]
    mov rsi, [rsp+EB_LOHI+16]
    mov rdx, [rsp+EB_LOHI+24]
    call lin_const
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    lea rdx, [rsp+EB_L1]
    xor ecx, ecx
    xor r8d, r8d
    lea r9, [rsp+EB_ND]
    call ge_or_need
    test al, al
    je .lin_oblige
    mov rdi, r12
    lea rsi, [rsp+EB_L2]
    lea rdx, [rbx+Val.lin]
    xor ecx, ecx
    xor r8d, r8d
    lea r9, [rsp+EB_ND]
    call ge_or_need
    test al, al
    je .lin_oblige
    cmp dword [rsp+EB_ND+Need.ng], 0
    je .lin_oblige
    mov rdi, r13
    lea rsi, [rsp+EB_ND]
    lea rdx, [str_overflow]
    lea rcx, [str_calc_overflow]
    call oblige_needing
    jmp .done
.lin_oblige:
    mov rdi, r13
    mov esi, [rsp+EB_OK]
    lea rdx, [str_overflow]
    lea rcx, [str_calc_overflow]
    call oblige
.lin_result:
    cmp byte [rbx+Val.has], 0
    jne .done
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call fresh_val
    cmp r15d, OP_MUL
    jne .done
    call .both_nonneg
    test al, al
    je .done
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    call add_fact
    jmp .done

; ---- / %
.divide:
    xor eax, eax                      ; nonzero = b.has && b != 0
    cmp byte [rsp+EB_B+Val.has], 0
    je .div_nonzero
    mov rdi, r12
    lea rsi, [rsp+EB_B+Val.lin]
    call prove_ne0
.div_nonzero:
    mov dword [rsp+EB_OK], 0          ; safe
    test al, al
    je .div_safe_known
    mov rdi, r14
    call type_is_signed
    test al, al
    jne .div_signed
    mov dword [rsp+EB_OK], 1
    jmp .div_safe_known
.div_signed:
    cmp dword [rsp+EB_B+Val.lin+Lin.n], 0
    jne .div_b_var
    ; constant divisor: safe unless it is -1 and a may be the smallest value
    mov dword [rsp+EB_OK], 1
    mov rax, [rsp+EB_B+Val.lin+Lin.c]
    and rax, [rsp+EB_B+Val.lin+Lin.c+8]
    cmp rax, -1
    jne .div_safe_known
    call .a_above_lo
    movzx eax, al
    mov [rsp+EB_OK], eax
    jmp .div_safe_known
.div_b_var:
    mov dword [rsp+EB_OK], 1
    mov rdi, r12                      ; b >= 1
    lea rsi, [rsp+EB_B+Val.lin]
    mov edx, 1
    xor ecx, ecx
    call ent_ge_c
    test al, al
    jne .div_safe_known
    mov rdi, r12                      ; b <= -2
    lea rsi, [rsp+EB_B+Val.lin]
    mov rdx, -2
    mov rcx, -1
    call ent_le_c
    test al, al
    jne .div_safe_known
    call .a_above_lo
    movzx eax, al
    mov [rsp+EB_OK], eax
.div_safe_known:
    cmp byte [r13+CExpr.checked], 0
    je .div_value
    mov rdi, r13
    mov esi, [rsp+EB_OK]
    STRLIT rdx, "division"
    STRLIT rcx, "cannot show that the divisor is not zero"
    call oblige
.div_value:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call fresh_val
    cmp byte [rsp+EB_A+Val.has], 0
    je .done
    cmp byte [rsp+EB_B+Val.has], 0
    je .done
    mov rdi, r12                      ; a_nonneg
    lea rsi, [rsp+EB_A+Val.lin]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    movzx eax, al
    mov [rsp+EB_AN], eax
    mov rdi, r12                      ; b_pos
    lea rsi, [rsp+EB_B+Val.lin]
    mov edx, 1
    xor ecx, ecx
    call ent_ge_c
    movzx eax, al
    mov [rsp+EB_BN], eax
    cmp r15d, OP_DIV
    jne .mod
    cmp dword [rsp+EB_AN], 0
    je .done
    cmp dword [rsp+EB_BN], 0
    je .done
    mov rdi, r12                      ; 0 <= q <= a
    lea rsi, [rbx+Val.lin]
    call add_fact
    lea rsi, [rsp+EB_A+Val.lin]
    lea rdx, [rbx+Val.lin]
    call .ge0
    cmp dword [rsp+EB_B+Val.lin+Lin.n], 0
    jne .done
    ; c*q <= a <= c*q + c - 1
    lea rdi, [rsp+EB_L1]
    lea rsi, [rbx+Val.lin]
    mov rdx, [rsp+EB_B+Val.lin+Lin.c]
    mov rcx, [rsp+EB_B+Val.lin+Lin.c+8]
    call lin_scale
    test al, al
    je .done
    lea rsi, [rsp+EB_A+Val.lin]
    lea rdx, [rsp+EB_L1]
    call .ge0
    lea rdi, [rsp+EB_L2]
    lea rsi, [rsp+EB_L1]
    COPYB rdi, rsi, Lin_size
    mov rax, [rsp+EB_B+Val.lin+Lin.c]
    mov rdx, [rsp+EB_B+Val.lin+Lin.c+8]
    sub rax, 1
    sbb rdx, 0
    add [rsp+EB_L2+Lin.c], rax
    adc [rsp+EB_L2+Lin.c+8], rdx
    lea rsi, [rsp+EB_L2]
    lea rdx, [rsp+EB_A+Val.lin]
    call .ge0
    jmp .done
.mod:
    cmp dword [rsp+EB_BN], 0
    je .done
    cmp dword [rsp+EB_AN], 0
    je .mod_upper
    mov rdi, r12                      ; 0 <= r <= a
    lea rsi, [rbx+Val.lin]
    call add_fact
    lea rsi, [rsp+EB_A+Val.lin]
    lea rdx, [rbx+Val.lin]
    call .ge0
.mod_upper:
    mov rdi, r12                      ; r <= b - 1
    lea rsi, [rsp+EB_B+Val.lin]
    lea rdx, [rbx+Val.lin]
    mov ecx, 1
    xor r8d, r8d
    call add_ge
    lea rdi, [rsp+EB_L1]              ; r >= -(b - 1)
    lea rsi, [rsp+EB_B+Val.lin]
    call lin_neg
    test al, al
    je .done
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    lea rdx, [rsp+EB_L1]
    mov ecx, 1
    xor r8d, r8d
    call add_ge
    jmp .done

; ---- << >>
.shift:
    mov dword [rsp+EB_OK], 0          ; 0 <= b <= bits - 1
    cmp byte [rsp+EB_B+Val.has], 0
    je .shift_known
    mov rdi, r12
    lea rsi, [rsp+EB_B+Val.lin]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    test al, al
    je .shift_known
    mov rdi, r14
    call type_bits
    lea edx, [rax-1]
    movsxd rdx, edx
    mov rcx, rdx
    sar rcx, 63
    mov rdi, r12
    lea rsi, [rsp+EB_B+Val.lin]
    call ent_le_c
    movzx eax, al
    mov [rsp+EB_OK], eax
.shift_known:
    cmp byte [r13+CExpr.checked], 0
    je .shift_value
    mov rdi, r13
    mov esi, [rsp+EB_OK]
    STRLIT rdx, "shift"
    STRLIT rcx, "cannot show that the shift amount is in range"
    call oblige
.shift_value:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call fresh_val
    cmp r15d, OP_SHR
    jne .done
    cmp byte [rsp+EB_A+Val.has], 0
    je .done
    mov rdi, r12
    lea rsi, [rsp+EB_A+Val.lin]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    test al, al
    je .done
    mov rdi, r12                      ; 0 <= r <= a
    lea rsi, [rbx+Val.lin]
    call add_fact
    lea rsi, [rsp+EB_A+Val.lin]
    lea rdx, [rbx+Val.lin]
    call .ge0
    jmp .done

; ---- &
.band:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call fresh_val
    lea rsi, [rsp+EB_A]
    call .nonneg
    mov [rsp+EB_AN], eax
    lea rsi, [rsp+EB_B]
    call .nonneg
    mov [rsp+EB_BN], eax
    or eax, [rsp+EB_AN]
    je .done
    mov rdi, r12                      ; r >= 0
    lea rsi, [rbx+Val.lin]
    call add_fact
    cmp dword [rsp+EB_AN], 0
    je .band_b
    lea rsi, [rsp+EB_A+Val.lin]       ; r <= a
    lea rdx, [rbx+Val.lin]
    call .ge0
.band_b:
    cmp dword [rsp+EB_BN], 0
    je .done
    lea rsi, [rsp+EB_B+Val.lin]       ; r <= b
    lea rdx, [rbx+Val.lin]
    call .ge0
    jmp .done

; ---- | ^ and the rest
.other:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call fresh_val
    call .both_nonneg
    test al, al
    je .done
    mov rdi, r12
    lea rsi, [rbx+Val.lin]
    call add_fact
    jmp .done
.fresh:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call fresh_val
.done:
    mov rax, rbx
    PLEAVE

; ev_binop's helpers, run in its frame (rsp = ev_binop's rsp - 8).

; al = -2^31 <= *rsi <= 2^31
.within31:
    push rsi
    mov rdi, r12
    mov rdx, -(1 << 31)
    mov rcx, -1
    call ent_ge_c
    pop rsi
    test al, al
    je .w31_ret
    sub rsp, 8
    mov rdi, r12
    mov edx, 1
    shl rdx, 31
    xor ecx, ecx
    call ent_le_c
    add rsp, 8
.w31_ret:
    ret

; al = a.has && b.has && a >= 0 && b >= 0
.both_nonneg:
    sub rsp, 8
    xor eax, eax
    cmp byte [rsp+16+EB_A+Val.has], 0
    je .bn_ret
    cmp byte [rsp+16+EB_B+Val.has], 0
    je .bn_ret
    mov rdi, r12
    lea rsi, [rsp+16+EB_A+Val.lin]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    test al, al
    je .bn_ret
    mov rdi, r12
    lea rsi, [rsp+16+EB_B+Val.lin]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
.bn_ret:
    add rsp, 8
    ret

; eax = v.has && v >= 0, for the Val at rsi
.nonneg:
    sub rsp, 8
    xor eax, eax
    cmp byte [rsi+Val.has], 0
    je .nn_ret
    mov rdi, r12
    add rsi, Val.lin
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    movzx eax, al
.nn_ret:
    add rsp, 8
    ret

; al = a.has && a >= lo + 1
.a_above_lo:
    sub rsp, 8
    xor eax, eax
    cmp byte [rsp+16+EB_A+Val.has], 0
    je .al_ret
    mov rdi, r12
    lea rsi, [rsp+16+EB_A+Val.lin]
    mov rdx, [rsp+16+EB_LOHI]
    mov rcx, [rsp+16+EB_LOHI+8]
    add rdx, 1
    adc rcx, 0
    call ent_ge_c
.al_ret:
    add rsp, 8
    ret

; add_ge(st, rsi, rdx, 0)
.ge0:
    sub rsp, 8
    mov rdi, r12
    xor ecx, ecx
    xor r8d, r8d
    call add_ge
    add rsp, 8
    ret

section .rodata
str_overflow:       db "overflow", 0
str_calc_overflow:  db "cannot show that this calculation does not overflow", 0
str_index:          db "index", 0
str_idx_string:     db "cannot show that the index is inside the string", 0
str_idx_list:       db "cannot show that the index is inside the list", 0
section .text

; ======================================================================== expressions

; void ev_args(State *st, CExpr *e)       works out every e->args[i] (results ignored)
;   rdi = st, rsi = e;  rbx = st, r12 = e, r13d = i; frame: [rsp] junk Val
ev_args:
    PENTER Val_size
    mov rbx, rdi
    mov r12, rsi
    xor r13d, r13d
.loop:
    cmp r13d, [r12+CExpr.nargs]
    jge .done
    lea rdi, [rsp]
    mov rsi, rbx
    mov rax, [r12+CExpr.args]
    mov rdx, [rax+r13*8]
    mov ecx, 1
    call ev
    inc r13d
    jmp .loop
.done:
    PLEAVE

; Val ev(State *st, CExpr *e, bool run)
;   The value of an expression (ev_node does the work). Finishing any expression
;   forgets the question the facts could not answer.
;   rdi = out, rsi = st, rdx = e, ecx = run
ev:
    sub rsp, 8
    call ev_node
    mov byte [missing+Missing.set], 0
    add rsp, 8
    ret

; Val ev_node(State *st, CExpr *e, bool run)
;   The value of an expression, as a linear form, when it is a whole number or a
;   length. With run, the expression is worked out for real: its obligations are
;   counted and what it changes is recorded. Without, it is only named (for
;   conditions that are looked at again).
;   rdi = out, rsi = st, rdx = e, ecx = run
;   rbx = out, r12 = st, r13 = e, r14 = e->type, r15d = run
EV_VA     equ 0             ; Val
EV_VB     equ 144           ; Val
EV_VC     equ 288           ; Val
EV_VJ     equ 432           ; Val (ignored results)
EV_SA     equ 576           ; State
EV_SB     equ 624           ; State
EV_KEY    equ 672           ; Key
EV_HEAP   equ 696           ; bool
EV_OK     equ 700
EV_I      equ 704
EV_DETAIL equ 712
EV_ND     equ 720           ; Need
EV_LZ     equ 1056          ; Lin
EV_LOHI   equ 1184          ; __int128 lo, hi
EV_SIZE   equ 1216
ev_node:
    PENTER EV_SIZE
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    movzx r15d, cl
    ZEROB rbx, Val_size               ; NOVAL unless set below
    test r13, r13
    je .done
    mov r14, [r13+CExpr.type]
    mov eax, [r13+CExpr.kind]
    cmp eax, CE_INT
    je .int
    cmp eax, CE_STR
    je .str
    cmp eax, CE_VAR
    je .loc
    cmp eax, CE_FIELD
    je .path
    cmp eax, CE_TUPLE_GET
    je .path
    cmp eax, CE_OPT_GET
    je .path
    cmp eax, CE_UPCAST
    je .path
    cmp eax, CE_DOWNCAST
    je .path
    cmp eax, CE_INTR
    je .intr
    cmp eax, CE_BINOP
    je .binop
    cmp eax, CE_CONV
    je .conv
    cmp eax, CE_BLOCK
    je .block
    cmp eax, CE_FLOAT
    je .done
    cmp eax, CE_BOOL
    je .done
    cmp eax, CE_NONE
    je .done
    ; the rest only when running
    test r15d, r15d
    je .done
    cmp eax, CE_ENUM_GET
    je .enum_get
    cmp eax, CE_INDEX
    je .index
    cmp eax, CE_MAP_GET
    je .map_get
    cmp eax, CE_UNOP
    je .unop
    cmp eax, CE_CMP
    je .a_and_b
    cmp eax, CE_RANGE
    je .a_and_b
    cmp eax, CE_NOT
    je .a_only
    cmp eax, CE_OPT_WRAP
    je .a_only
    cmp eax, CE_OPT_HAS
    je .a_only
    cmp eax, CE_ENUM_TAG
    je .a_only
    cmp eax, CE_IS
    je .a_only
    cmp eax, CE_TO_IFACE
    je .a_only
    cmp eax, CE_AND
    je .and_or
    cmp eax, CE_OR
    je .and_or
    cmp eax, CE_COND
    je .cond
    cmp eax, CE_CALL
    je .call
    cmp eax, CE_CALL_VIRT
    je .call
    cmp eax, CE_CALL_IFACE
    je .call_unknown
    cmp eax, CE_CALL_CLOSURE
    je .call_unknown
    cmp eax, CE_LIST
    je .list
    cmp eax, CE_CLOSURE
    je .closure
    cmp eax, CE_MAP
    je .build
    cmp eax, CE_SET
    je .build
    cmp eax, CE_TUPLE
    je .build
    cmp eax, CE_STRUCT
    je .build
    cmp eax, CE_ENUM
    je .build
    cmp eax, CE_NEW
    je .build
    cmp eax, CE_STRBUILD
    je .build
    cmp eax, CE_FUNCREF
    je .funcref
    cmp eax, CE_SLICE
    je .slice
    jmp .fresh

.int:
    mov rdi, r14
    call int_like
    test al, al
    je .done
    mov byte [rbx+Val.has], 1
    mov rsi, [r13+CExpr.ival]
    mov rdx, rsi                      ; sign-extended, or zero-extended for u64
    sar rdx, 63
    cmp dword [r14+Type.kind], TY_U64
    jne .int_c
    xor edx, edx
.int_c:
    lea rdi, [rbx+Val.lin]
    call lin_const
    jmp .done
.str:                                 ; the length of a string constant
    mov byte [rbx+Val.has], 1
    movsxd rsi, dword [r13+CExpr.slen]
    mov rdx, rsi
    sar rdx, 63
    lea rdi, [rbx+Val.lin]
    call lin_const
    jmp .done
.loc:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call ev_loc
    jmp .done
.path:                                ; a field, tuple part, `?` or cast: a place if it has a key
    mov byte [rsp+EV_HEAP], 0
    mov rdi, r13
    lea rsi, [rsp+EV_KEY]
    lea rdx, [rsp+EV_HEAP]
    call key_of
    test al, al
    jne .loc
    test r15d, r15d
    je .done
.enum_get:
    call .eval_a
    jmp .fresh
.intr:
    test r15d, r15d
    jne .intr_run
    cmp dword [r13+CExpr.op], I_LEN   ; the length of a list is named without running
    jne .done
    mov rax, [r13+CExpr.args]
    mov rax, [rax]
    mov rdi, [rax+CExpr.type]
    call seq_like
    test al, al
    je .done
    mov rdi, rbx
    mov rsi, r12
    mov rax, [r13+CExpr.args]
    mov rdx, [rax]
    xor ecx, ecx
    call ev
    jmp .done
.intr_run:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call ev_intr
    jmp .done
.binop:
    test r15d, r15d
    je .binop_named
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call ev_binop
    jmp .done
.binop_named:                         ; + - and * by a constant (or a product), without running
    mov rdi, r14
    call type_is_int
    test al, al
    je .done
    cmp byte [r13+CExpr.wrapping], 0
    jne .done
    lea rdi, [rsp+EV_VA]
    mov rsi, r12
    mov rdx, [r13+CExpr.a]
    xor ecx, ecx
    call ev
    lea rdi, [rsp+EV_VB]
    mov rsi, r12
    mov rdx, [r13+CExpr.b]
    xor ecx, ecx
    call ev
    cmp byte [rsp+EV_VA+Val.has], 0
    je .done
    cmp byte [rsp+EV_VB+Val.has], 0
    je .done
    lea rdi, [rbx+Val.lin]
    lea rsi, [rsp+EV_VA+Val.lin]
    lea rdx, [rsp+EV_VB+Val.lin]
    mov eax, [r13+CExpr.op]
    cmp eax, OP_ADD
    jne .bn_sub
    mov ecx, 1
    xor r8d, r8d
    call lin_addmul
    mov [rbx+Val.has], al
    jmp .done
.bn_sub:
    cmp eax, OP_SUB
    jne .bn_mul
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    mov [rbx+Val.has], al
    jmp .done
.bn_mul:
    cmp eax, OP_MUL
    jne .done
    cmp dword [rsp+EV_VA+Val.lin+Lin.n], 0
    jne .bn_mul_b
    mov rsi, rdx
    mov rdx, [rsp+EV_VA+Val.lin+Lin.c]
    mov rcx, [rsp+EV_VA+Val.lin+Lin.c+8]
    call lin_scale
    mov [rbx+Val.has], al
    jmp .done
.bn_mul_b:
    cmp dword [rsp+EV_VB+Val.lin+Lin.n], 0
    jne .bn_prod
    mov rdx, [rsp+EV_VB+Val.lin+Lin.c]
    mov rcx, [rsp+EV_VB+Val.lin+Lin.c+8]
    call lin_scale
    mov [rbx+Val.has], al
    jmp .done
.bn_prod:
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rsp+EV_VA+Val.lin]
    lea rcx, [rsp+EV_VB+Val.lin]
    call product
    jmp .done
.conv:
    lea rdi, [rsp+EV_VA]
    mov rsi, r12
    mov rdx, [r13+CExpr.a]
    mov ecx, r15d
    call ev
    mov rdi, r14
    call int_like
    test al, al
    je .done
    mov rax, [r13+CExpr.a]
    mov rdi, [rax+CExpr.type]
    call int_like
    test al, al
    jne .conv_int
    test r15d, r15d
    jne .fresh
    jmp .done
.conv_int:
    test r15d, r15d
    je .give_va
    cmp byte [r13+CExpr.checked], 0
    je .conv_value
    mov rdi, r14
    call type_str
    lea rdi, [fmt_conv]
    mov rsi, rax
    xor eax, eax
    call xfmt
    mov [rsp+EV_DETAIL], rax
    mov rdi, r12
    lea rsi, [rsp+EV_VA]
    mov rdx, r14
    call in_range
    mov rdi, r13
    movzx esi, al
    STRLIT rdx, "conversion"
    mov rcx, [rsp+EV_DETAIL]
    call oblige
.conv_value:
    cmp byte [rsp+EV_VA+Val.has], 0
    je .fresh
.give_va:
    lea rsi, [rsp+EV_VA]
    COPYB rbx, rsi, Val_size
    jmp .done
.block:
    cmp dword [r13+CExpr.index], 0
    je .plain_block
    cmp dword [r13+CExpr.nargs], 3
    jne .plain_block
    ; a quantifier: look at its condition once, for an i about which only the range is known
    test r15d, r15d
    je .done
    mov rax, [r13+CExpr.args]
    mov rdx, [rax]
    call .eval_rdx
    mov rax, [r13+CExpr.args]
    mov rdx, [rax+8]
    call .eval_rdx
    lea rdi, [rsp+EV_SA]
    mov rsi, r12
    call st_copy
    lea rdi, [rsp+EV_SA]
    mov rsi, r13
    call quant_enter
    lea rdi, [rsp+EV_VJ]
    lea rsi, [rsp+EV_SA]
    mov rax, [r13+CExpr.args]
    mov rdx, [rax+16]
    mov ecx, 1
    call ev
    jmp .done
.plain_block:
    test r15d, r15d
    je .block_value
    mov rdi, r12
    mov rsi, [r13+CExpr.stmts]
    mov edx, [r13+CExpr.nstmts]
    xor ecx, ecx
    call ex_stmts
.block_value:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+CExpr.a]
    mov ecx, r15d
    call ev
    jmp .done

.index:
    lea rdi, [rsp+EV_VA]              ; l
    mov rsi, r12
    mov rdx, [r13+CExpr.a]
    mov ecx, 1
    call ev
    lea rdi, [rsp+EV_VB]              ; i
    mov rsi, r12
    mov rdx, [r13+CExpr.b]
    mov ecx, 1
    call ev
    cmp byte [r13+CExpr.checked], 0
    je .index_par
    lea rdx, [str_idx_list]
    mov rax, [r13+CExpr.a]
    mov rax, [rax+CExpr.type]
    cmp rax, [t_string]
    jne .index_detail
    lea rdx, [str_idx_string]
.index_detail:
    mov rcx, rdx
    mov rdi, r12
    mov rsi, r13
    lea rdx, [rsp+EV_VA]
    call index_oblige
.index_par:
    mov rdi, r12
    mov rsi, r13
    lea rdx, [rsp+EV_VB]
    call par_oblige
    jmp .fresh
.map_get:
    call .eval_a
    call .eval_b
    cmp byte [r13+CExpr.checked], 0
    je .fresh
    mov rdi, r13
    xor esi, esi
    STRLIT rdx, "map key"
    STRLIT rcx, "cannot show that the key is in the map"
    call oblige
    jmp .fresh
.unop:
    lea rdi, [rsp+EV_VA]
    mov rsi, r12
    mov rdx, [r13+CExpr.a]
    mov ecx, 1
    call ev
    mov rdi, r14
    call type_is_int
    test al, al
    je .done
    cmp dword [r13+CExpr.op], OP_NEG
    jne .fresh
    mov rdi, r14
    lea rsi, [rsp+EV_LOHI]
    call type_range
    cmp byte [r13+CExpr.checked], 0
    je .neg_value
    xor esi, esi                      ; a.has && a >= lo + 1
    cmp byte [rsp+EV_VA+Val.has], 0
    je .neg_oblige
    mov rdi, r12
    lea rsi, [rsp+EV_VA+Val.lin]
    mov rdx, [rsp+EV_LOHI]
    mov rcx, [rsp+EV_LOHI+8]
    add rdx, 1
    adc rcx, 0
    call ent_ge_c
    movzx esi, al
.neg_oblige:
    mov rdi, r13
    lea rdx, [str_overflow]
    STRLIT rcx, "cannot show that negating this does not overflow"
    call oblige
.neg_value:
    cmp byte [rsp+EV_VA+Val.has], 0
    je .fresh
    lea rdi, [rbx+Val.lin]
    lea rsi, [rsp+EV_VA+Val.lin]
    call lin_neg
    test al, al
    je .fresh
    mov byte [rbx+Val.has], 1
    jmp .done
.a_and_b:
    call .eval_a
    call .eval_b
    jmp .done
.a_only:
    call .eval_a
    jmp .done
.and_or:
    call .eval_a
    ; the right side runs only where the left side allows it
    lea rdi, [rsp+EV_SA]              ; rhs
    mov rsi, r12
    call st_copy
    xor edx, edx
    cmp dword [r13+CExpr.kind], CE_AND
    sete dl
    lea rdi, [rsp+EV_SA]
    mov rsi, [r13+CExpr.a]
    call assume
    lea rdi, [rsp+EV_VJ]
    lea rsi, [rsp+EV_SA]
    mov rdx, [r13+CExpr.b]
    mov ecx, 1
    call ev
    lea rdi, [rsp+EV_SB]              ; skip
    mov rsi, r12
    call st_copy
    xor edx, edx
    cmp dword [r13+CExpr.kind], CE_AND
    setne dl
    lea rdi, [rsp+EV_SB]
    mov rsi, [r13+CExpr.a]
    call assume
    mov rdi, r12
    lea rsi, [rsp+EV_SB]
    lea rdx, [rsp+EV_SA]
    call join
    jmp .done
.cond:
    call .eval_a
    lea rdi, [rsp+EV_SA]
    mov rsi, r12
    call st_copy
    lea rdi, [rsp+EV_SB]
    mov rsi, r12
    call st_copy
    lea rdi, [rsp+EV_SA]
    mov rsi, [r13+CExpr.a]
    mov edx, 1
    call assume
    lea rdi, [rsp+EV_SB]
    mov rsi, [r13+CExpr.a]
    xor edx, edx
    call assume
    lea rdi, [rsp+EV_VA]
    lea rsi, [rsp+EV_SA]
    mov rdx, [r13+CExpr.b]
    mov ecx, 1
    call ev
    lea rdi, [rsp+EV_VB]
    lea rsi, [rsp+EV_SB]
    mov rdx, [r13+CExpr.c]
    mov ecx, 1
    call ev
    ; route the two results through a scratch binding so that the join relates them
    lea rax, [cond_scratch]
    mov [rsp+EV_KEY+Key.root], rax
    mov qword [rsp+EV_KEY+Key.nf], 0
    mov qword [rsp+EV_KEY+Key.f+4], 0
    mov dword [rsp+EV_OK], 0          ; track
    mov rdi, r14
    call int_like
    test al, al
    jne .cond_kind
    mov rdi, r14
    call seq_like
    test al, al
    je .cond_join
.cond_kind:
    cmp byte [rsp+EV_VA+Val.has], 0
    je .cond_join
    cmp byte [rsp+EV_VB+Val.has], 0
    je .cond_join
    mov dword [rsp+EV_OK], 1
    mov rdi, r14
    call seq_like
    movzx eax, al
    mov [rsp+EV_I], eax
    lea rdi, [rsp+EV_SA]
    lea rsi, [rsp+EV_KEY]
    lea rdx, [rsp+EV_VA+Val.lin]
    mov ecx, eax
    xor r8d, r8d
    call bind_set
    lea rdi, [rsp+EV_SB]
    lea rsi, [rsp+EV_KEY]
    lea rdx, [rsp+EV_VB+Val.lin]
    mov ecx, [rsp+EV_I]
    xor r8d, r8d
    call bind_set
.cond_join:
    mov rdi, r12
    lea rsi, [rsp+EV_SA]
    lea rdx, [rsp+EV_SB]
    call join
    cmp dword [rsp+EV_OK], 0
    je .cond_result
    mov rdi, r12
    lea rsi, [rsp+EV_KEY]
    call bind_find
    test rax, rax
    je .cond_forget
    mov byte [rbx+Val.has], 1
    lea rdi, [rbx+Val.lin]
    lea rsi, [rax+Bind.val]
    COPYB rdi, rsi, Lin_size
.cond_forget:
    mov rdi, r12
    lea rsi, [cond_scratch]
    call forget_root
.cond_result:
    cmp byte [rbx+Val.has], 0
    je .fresh
    jmp .done
.call:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call ev_call
    jmp .done
.call_unknown:                        ; through an interface or a function value
    cmp dword [r13+CExpr.kind], CE_CALL_CLOSURE
    jne .cu_args
    call .eval_a
.cu_args:
    mov rdi, r12
    mov rsi, r13
    call ev_args
    mov rdi, r12
    call clobber_heap
    mov dword [rsp+EV_I], 0
.cu_refs:
    mov ecx, [rsp+EV_I]
    cmp ecx, [r13+CExpr.nargs]
    jge .fresh
    mov rax, [r13+CExpr.refs]
    test rax, rax
    je .cu_next
    cmp byte [rax+rcx], 0
    je .cu_next
    mov rdi, r12
    mov rax, [r13+CExpr.args]
    mov rsi, [rax+rcx*8]
    lea rdx, [novalue]
    call set_place
.cu_next:
    inc dword [rsp+EV_I]
    jmp .cu_refs
.list:
    mov rdi, r12
    mov rsi, r13
    call ev_args
    mov byte [rbx+Val.has], 1
    movsxd rsi, dword [r13+CExpr.nargs]
    xor edx, edx
    lea rdi, [rbx+Val.lin]
    call lin_const
    jmp .done
.closure:
    mov dword [rsp+EV_I], 0
.cl_loop:
    mov ecx, [rsp+EV_I]
    cmp ecx, [r13+CExpr.nargs]
    jge .fresh
    mov rax, [r13+CExpr.args]
    mov rdx, [rax+rcx*8]              ; the argument
    mov rax, [r13+CExpr.refs]
    test rax, rax
    je .cl_eval
    cmp byte [rax+rcx], 0
    je .cl_eval
    ; a parallel task reaches this variable in place and may change it
    mov [rsp+EV_DETAIL], rdx
    cmp dword [rdx+CExpr.kind], CE_VAR
    jne .cl_set
    mov rdi, r12
    mov rsi, [rdx+CExpr.var]
    call forget_root
.cl_set:
    mov rdi, r12
    mov rsi, [rsp+EV_DETAIL]
    lea rdx, [novalue]
    call set_place
    jmp .cl_next
.cl_eval:
    call .eval_rdx
.cl_next:
    inc dword [rsp+EV_I]
    jmp .cl_loop
.build:
    mov rdi, r12
    mov rsi, r13
    call ev_args
    jmp .fresh
.funcref:
    mov rax, [r13+CExpr.fn]
    mov byte [rax+Func.unknown_callers], 1
    jmp .done
.slice:
    lea rdi, [rsp+EV_VA]              ; l
    mov rsi, r12
    mov rdx, [r13+CExpr.a]
    mov ecx, 1
    call ev
    lea rdi, [rsp+EV_VB]              ; lo, 0 when left out
    cmp qword [r13+CExpr.b], 0
    jne .slice_lo
    ZEROB rdi, Val_size
    mov byte [rdi+Val.has], 1
    jmp .slice_hi
.slice_lo:
    mov rsi, r12
    mov rdx, [r13+CExpr.b]
    mov ecx, 1
    call ev
.slice_hi:
    lea rdi, [rsp+EV_VC]              ; hi, the length when left out
    cmp qword [r13+CExpr.c], 0
    jne .slice_hi_ev
    lea rsi, [rsp+EV_VA]
    COPYB rdi, rsi, Val_size
    jmp .slice_ok
.slice_hi_ev:
    mov rsi, r12
    mov rdx, [r13+CExpr.c]
    mov ecx, 1
    call ev
.slice_ok:
    ; ok = l.has && lo.has && hi.has && lo >= 0 && hi >= lo && l >= hi
    mov dword [rsp+EV_OK], 0
    cmp byte [rsp+EV_VA+Val.has], 0
    je .slice_check
    cmp byte [rsp+EV_VB+Val.has], 0
    je .slice_check
    cmp byte [rsp+EV_VC+Val.has], 0
    je .slice_check
    mov rdi, r12
    lea rsi, [rsp+EV_VB+Val.lin]
    xor edx, edx
    xor ecx, ecx
    call ent_ge_c
    test al, al
    je .slice_check
    mov rdi, r12
    lea rsi, [rsp+EV_VC+Val.lin]
    lea rdx, [rsp+EV_VB+Val.lin]
    xor ecx, ecx
    xor r8d, r8d
    call ent_ge
    test al, al
    je .slice_check
    mov rdi, r12
    lea rsi, [rsp+EV_VA+Val.lin]
    lea rdx, [rsp+EV_VC+Val.lin]
    xor ecx, ecx
    xor r8d, r8d
    call ent_ge
    movzx eax, al
    mov [rsp+EV_OK], eax
.slice_check:
    cmp byte [r13+CExpr.checked], 0
    je .slice_value
    mov rdi, r13
    STRLIT rdx, "slice"
    mov rax, [r13+CExpr.a]
    mov rax, [rax+CExpr.type]
    cmp rax, [t_string]
    jne .slice_list
    ; a string slice must also fall between characters, which is not tracked
    xor esi, esi
    STRLIT rcx, "cannot show that the slice falls between characters"
    call oblige
    jmp .slice_value
.slice_list:
    mov esi, [rsp+EV_OK]
    STRLIT rcx, "cannot show that the slice is inside the list"
    call oblige
.slice_value:
    cmp byte [rsp+EV_VB+Val.has], 0
    je .fresh
    cmp byte [rsp+EV_VC+Val.has], 0
    je .fresh
    lea rdi, [rbx+Val.lin]
    lea rsi, [rsp+EV_VC+Val.lin]
    lea rdx, [rsp+EV_VB+Val.lin]
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    test al, al
    je .fresh
    mov byte [rbx+Val.has], 1
    jmp .done
.fresh:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call fresh_val
.done:
    mov rax, rbx
    PLEAVE

; ev_node's helpers, run in its frame (rsp = ev_node's rsp - 8): work out e->a, e->b or the
; expression in rdx for real, ignoring the value.
.eval_a:
    mov rdx, [r13+CExpr.a]
    jmp .eval_rdx
.eval_b:
    mov rdx, [r13+CExpr.b]
.eval_rdx:
    sub rsp, 8
    lea rdi, [rsp+16+EV_VJ]
    mov rsi, r12
    mov ecx, 1
    call ev
    add rsp, 8
    ret

section .rodata
fmt_conv:   db "cannot show that the value fits in `%s`", 0
section .text

; void index_oblige(State *st, CExpr *e, const Val lv[2], const char *detail)
;   The obligation of indexing (an expression or an assignment's target): 0 <= i < len
;   (with index2, i <= len), shown here or left to the callers.
;   rdi = st, rsi = e (CE_INDEX), rdx = { l, i } (two Vals in a row), rcx = detail
;   rbx = e, r12 = l, r13 = i, r14 = detail, r15d = ok
;   frame: [rsp] Need nd, [rsp+336] Lin zero, [rsp+464] st
IO_ND     equ 0
IO_ZERO   equ 336
IO_ST     equ 464
IO_SIZE   equ 472
index_oblige:
    PENTER IO_SIZE
    mov [rsp+IO_ST], rdi
    mov rbx, rsi
    mov r12, rdx
    lea r13, [rdx+Val_size]
    mov r14, rcx
    ZEROB rsp, Need_size + Lin_size   ; nd = {0}, zero = 0
    xor r15d, r15d
    cmp byte [r12+Val.has], 0
    je .decided
    cmp byte [r13+Val.has], 0
    je .decided
    cmp dword [rbx+CExpr.index2], 0
    je .two_sided
    mov rdi, [rsp+IO_ST]              ; i <= l
    lea rsi, [r12+Val.lin]
    lea rdx, [r13+Val.lin]
    xor ecx, ecx
    xor r8d, r8d
    call ent_ge
    movzx r15d, al
    jmp .decided
.two_sided:
    mov rdi, [rsp+IO_ST]              ; i >= 0
    lea rsi, [r13+Val.lin]
    lea rdx, [rsp+IO_ZERO]
    xor ecx, ecx
    xor r8d, r8d
    lea r9, [rsp+IO_ND]
    call ge_or_need
    test al, al
    je .decided
    mov rdi, [rsp+IO_ST]              ; l >= i + 1
    lea rsi, [r12+Val.lin]
    lea rdx, [r13+Val.lin]
    mov ecx, 1
    xor r8d, r8d
    lea r9, [rsp+IO_ND]
    call ge_or_need
    movzx r15d, al
.decided:
    test r15d, r15d
    je .plain
    cmp dword [rsp+IO_ND+Need.ng], 0
    je .plain
    mov rdi, rbx
    lea rsi, [rsp+IO_ND]
    lea rdx, [str_index]
    mov rcx, r14
    call oblige_needing
    PLEAVE
.plain:
    mov rdi, rbx
    mov esi, r15d
    lea rdx, [str_index]
    mov rcx, r14
    call oblige
    PLEAVE

; ======================================================================== conditions as facts, and proving conditions

; int negate_op(int op)      the comparison that holds exactly when op does not
;   edi = op
negate_op:
    mov eax, OP_NE
    cmp edi, OP_EQ
    je .ret
    mov eax, OP_EQ
    cmp edi, OP_NE
    je .ret
    mov eax, OP_GE
    cmp edi, OP_LT
    je .ret
    mov eax, OP_GT
    cmp edi, OP_LE
    je .ret
    mov eax, OP_LE
    cmp edi, OP_GT
    je .ret
    mov eax, OP_LT
.ret:
    ret

; bool cmp_terms(State *st, CExpr *c, Lin *d)
;   d = a - b for a comparison a ? b of whole numbers whose sides can be named.
;   rdi = st, rsi = c, rdx = d;  rbx = st, r12 = c, r13 = d; frame: [rsp] Val a, [rsp+144] Val b
cmp_terms:
    PENTER 2 * Val_size
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rax, [r12+CExpr.a]
    mov rdi, [rax+CExpr.type]
    call int_like
    test al, al
    je .no
    mov rax, [r12+CExpr.b]
    mov rdi, [rax+CExpr.type]
    call int_like
    test al, al
    je .no
    lea rdi, [rsp]
    mov rsi, rbx
    mov rdx, [r12+CExpr.a]
    xor ecx, ecx
    call ev
    lea rdi, [rsp+Val_size]
    mov rsi, rbx
    mov rdx, [r12+CExpr.b]
    xor ecx, ecx
    call ev
    cmp byte [rsp+Val.has], 0
    je .no
    cmp byte [rsp+Val_size+Val.has], 0
    je .no
    mov rdi, r13
    lea rsi, [rsp+Val.lin]
    lea rdx, [rsp+Val_size+Val.lin]
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    PLEAVE
.no:
    xor eax, eax
    PLEAVE

; bool rereadable(CExpr *c)
;   Conditions are read a second time when they are assumed or proved, after having
;   been worked out once (with their effects). That second reading is only right if
;   the condition changed nothing it reads: no variable, list or object.   rdi = c
rereadable:
    sub rsp, 8
    call expr_effects
    add rsp, 8
    test eax, EFF_LOCAL | EFF_HEAP
    sete al
    movzx eax, al
    ret

; void assume(State *st, CExpr *c, bool truth)
;   Records what c being truth tells (only what is certain).
;   rdi = st, rsi = c, edx = truth;  rbx = st, r12 = c, r13d = truth
;   frame: [rsp] Lin d, [rsp+128] Lin m
assume:
    PENTER 2 * Lin_size
    mov rbx, rdi
    mov r12, rsi
    movzx r13d, dl
    test r12, r12
    je .done
    mov rdi, r12                      ; a condition that changes what it reads is not read again
    call rereadable
    test al, al
    je .done
    cmp byte [rbx+St.dead], 0
    jne .done
    mov eax, [r12+CExpr.kind]
    cmp eax, CE_BOOL
    je .bool
    cmp eax, CE_NOT
    je .not
    cmp eax, CE_AND
    je .and
    cmp eax, CE_OR
    je .or
    cmp eax, CE_BLOCK
    je .block
    cmp eax, CE_CMP
    je .cmp
    jmp .done
.bool:
    xor eax, eax
    cmp qword [r12+CExpr.ival], 0
    setne al
    cmp eax, r13d
    je .done
    mov byte [rbx+St.dead], 1
    jmp .done
.not:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    mov edx, r13d
    xor edx, 1
    call assume
    jmp .done
.and:
    test r13d, r13d
    je .done
    jmp .both
.or:
    test r13d, r13d
    jne .done
.both:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    mov edx, r13d
    call assume
    mov rdi, rbx
    mov rsi, [r12+CExpr.b]
    mov edx, r13d
    call assume
    jmp .done
.block:
    ; what a quantifier says about each element is not kept (yet)
    mov eax, [r12+CExpr.index]
    cmp eax, QUANT_ALL
    je .done
    cmp eax, QUANT_ANY
    je .done
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    mov edx, r13d
    call assume
    jmp .done
.cmp:
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rsp]
    call cmp_terms
    test al, al
    je .done
    lea rdi, [rsp+Lin_size]
    lea rsi, [rsp]
    call lin_neg
    test al, al
    je .done
    mov edi, [r12+CExpr.op]
    test r13d, r13d
    jne .op_known
    call negate_op
    mov edi, eax
.op_known:
    cmp edi, OP_EQ
    je .eq
    cmp edi, OP_NE
    je .ne
    cmp edi, OP_LT
    je .lt
    cmp edi, OP_LE
    je .le
    cmp edi, OP_GT
    je .gt
    jmp .fact_d                       ; >=: d >= 0
.eq:
    mov rdi, rbx
    lea rsi, [rsp]
    call add_fact
    jmp .fact_m
.ne:
    mov rdi, rbx
    lea rsi, [rsp]
    call add_diseq
    jmp .done
.lt:                                  ; b - a - 1 >= 0
    sub qword [rsp+Lin_size+Lin.c], 1
    sbb qword [rsp+Lin_size+Lin.c+8], 0
.le:
.fact_m:
    mov rdi, rbx
    lea rsi, [rsp+Lin_size]
    call add_fact
    jmp .done
.gt:                                  ; a - b - 1 >= 0
    sub qword [rsp+Lin.c], 1
    sbb qword [rsp+Lin.c+8], 0
.fact_d:
    mov rdi, rbx
    lea rsi, [rsp]
    call add_fact
.done:
    PLEAVE

; bool prove_cmp(State *st, CExpr *c, int op)
;   Does a op b (the sides of comparison c) certainly hold?
;   rdi = st, rsi = c, edx = op;  rbx = st, r12d = op; frame: [rsp] Lin d, [rsp+128] Lin m
prove_cmp:
    PENTER 2 * Lin_size
    mov rbx, rdi
    mov r12d, edx
    lea rdx, [rsp]
    call cmp_terms
    test al, al
    je .no
    lea rdi, [rsp+Lin_size]
    lea rsi, [rsp]
    call lin_neg
    test al, al
    je .no
    cmp r12d, OP_EQ
    je .eq
    cmp r12d, OP_NE
    je .ne
    cmp r12d, OP_LT
    je .lt
    cmp r12d, OP_LE
    je .m
    cmp r12d, OP_GT
    je .gt
    jmp .d
.eq:
    mov rdi, rbx
    lea rsi, [rsp]
    call entails
    test al, al
    je .no
    jmp .m
.ne:
    mov rdi, rbx
    lea rsi, [rsp]
    call prove_ne0
    PLEAVE
.lt:
    sub qword [rsp+Lin_size+Lin.c], 1
    sbb qword [rsp+Lin_size+Lin.c+8], 0
.m:
    mov rdi, rbx
    lea rsi, [rsp+Lin_size]
    call entails
    PLEAVE
.gt:
    sub qword [rsp+Lin.c], 1
    sbb qword [rsp+Lin.c+8], 0
.d:
    mov rdi, rbx
    lea rsi, [rsp]
    call entails
    PLEAVE
.no:
    xor eax, eax
    PLEAVE

; void quant_enter(State *st, CExpr *q)
;   Puts the quantifier's variable in scope with nothing known about it but
;   lo <= i < hi.   rdi = st, rsi = q
;   rbx = st, r12 = q; frame: Val lo, Val hi, Val i, Key, Lin d
QE_LO     equ 0
QE_HI     equ 144
QE_I      equ 288
QE_KEY    equ 432
QE_D      equ 464
QE_SIZE   equ 592
quant_enter:
    PENTER QE_SIZE
    mov rbx, rdi
    mov r12, rsi
    ; the bounds were looked at when the block was first met. (The C saves the
    ; counter in a bool, so it comes back as 0 or 1.)
    xor r13d, r13d
    cmp dword [recording_off], 0
    setne r13b
    mov dword [recording_off], 1
    lea rdi, [rsp+QE_LO]
    mov rsi, rbx
    mov rax, [r12+CExpr.args]
    mov rdx, [rax]
    mov ecx, 1
    call ev
    lea rdi, [rsp+QE_HI]
    mov rsi, rbx
    mov rax, [r12+CExpr.args]
    mov rdx, [rax+8]
    mov ecx, 1
    call ev
    mov [recording_off], r13d
    mov rsi, [r12+CExpr.var]
    mov [rsp+QE_KEY+Key.root], rsi
    mov qword [rsp+QE_KEY+Key.nf], 0
    mov qword [rsp+QE_KEY+Key.f+4], 0
    mov rdi, rbx
    call forget_root
    lea rdi, [rsp+QE_I]
    mov rsi, rbx
    mov rdx, [t_int]
    call fresh_val
    mov rdi, rbx
    lea rsi, [rsp+QE_KEY]
    lea rdx, [rsp+QE_I+Val.lin]
    xor ecx, ecx
    xor r8d, r8d
    call bind_set
    cmp byte [rsp+QE_LO+Val.has], 0
    je .hi
    lea rdi, [rsp+QE_D]               ; i - lo >= 0
    lea rsi, [rsp+QE_I+Val.lin]
    lea rdx, [rsp+QE_LO+Val.lin]
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    test al, al
    je .hi
    mov rdi, rbx
    lea rsi, [rsp+QE_D]
    call add_fact
.hi:
    cmp byte [rsp+QE_HI+Val.has], 0
    je .done
    lea rdi, [rsp+QE_D]               ; hi - i - 1 >= 0
    lea rsi, [rsp+QE_HI+Val.lin]
    lea rdx, [rsp+QE_I+Val.lin]
    mov rcx, -1
    mov r8, -1
    call lin_addmul
    test al, al
    je .done
    sub qword [rsp+QE_D+Lin.c], 1
    sbb qword [rsp+QE_D+Lin.c+8], 0
    mov rdi, rbx
    lea rsi, [rsp+QE_D]
    call add_fact
.done:
    PLEAVE

; bool prove(State *st, CExpr *c)       does c certainly hold here?
;   rdi = st, rsi = c;  rbx = st, r12 = c; frame: [rsp] State in
prove:
    PENTER St_room
    mov rbx, rdi
    mov r12, rsi
    cmp byte [rbx+St.dead], 0
    jne .yes
    test r12, r12
    je .no
    mov rdi, r12
    call rereadable
    test al, al
    je .no
    mov eax, [r12+CExpr.kind]
    cmp eax, CE_BOOL
    je .bool
    cmp eax, CE_NOT
    je .not
    cmp eax, CE_AND
    je .and
    cmp eax, CE_OR
    je .or
    cmp eax, CE_BLOCK
    je .block
    cmp eax, CE_CMP
    je .cmp
    jmp .no
.bool:
    cmp qword [r12+CExpr.ival], 0
    setne al
    PLEAVE
.not:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call prove_not
    PLEAVE
.and:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call prove
    test al, al
    je .no
    jmp .b
.or:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call prove
    test al, al
    jne .yes
.b:
    mov rdi, rbx
    mov rsi, [r12+CExpr.b]
    call prove
    PLEAVE
.block:
    mov eax, [r12+CExpr.index]
    cmp eax, QUANT_ALL
    jne .not_all
    cmp dword [r12+CExpr.nargs], 3
    jne .not_all
    ; true if the condition holds for an arbitrary i in the range
    lea rdi, [rsp]
    mov rsi, rbx
    call st_copy
    lea rdi, [rsp]
    mov rsi, r12
    call quant_enter
    lea rdi, [rsp]
    mov rax, [r12+CExpr.args]
    mov rsi, [rax+16]
    call prove
    PLEAVE
.not_all:
    cmp eax, QUANT_ANY
    je .no
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call prove
    PLEAVE
.cmp:
    mov rdi, rbx
    mov rsi, r12
    mov edx, [r12+CExpr.op]
    call prove_cmp
    PLEAVE
.yes:
    mov eax, 1
    PLEAVE
.no:
    xor eax, eax
    PLEAVE

; bool prove_not(State *st, CExpr *c)   is c certainly false here?
;   rdi = st, rsi = c;  rbx = st, r12 = c
prove_not:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    cmp byte [rbx+St.dead], 0
    jne .yes
    mov eax, [r12+CExpr.kind]
    cmp eax, CE_BOOL
    je .bool
    cmp eax, CE_NOT
    je .not
    cmp eax, CE_AND
    je .and
    cmp eax, CE_OR
    je .or
    cmp eax, CE_BLOCK
    je .block
    cmp eax, CE_CMP
    je .cmp
    jmp .no
.bool:
    cmp qword [r12+CExpr.ival], 0
    sete al
    PLEAVE
.not:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call prove
    PLEAVE
.and:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call prove_not
    test al, al
    jne .yes
    jmp .b
.or:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call prove_not
    test al, al
    je .no
.b:
    mov rdi, rbx
    mov rsi, [r12+CExpr.b]
    call prove_not
    PLEAVE
.block:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call prove_not
    PLEAVE
.cmp:
    mov edi, [r12+CExpr.op]
    call negate_op
    mov edx, eax
    mov rdi, rbx
    mov rsi, r12
    call prove_cmp
    PLEAVE
.yes:
    mov eax, 1
    PLEAVE
.no:
    xor eax, eax
    PLEAVE

; ======================================================================== loops

; void mod_root(ModSet *m, CVar *v)        notes that variable v changes
;   rdi = m, rsi = v;  rbx = m, r12 = v
mod_root:
    test rsi, rsi
    je .ret
    mov rax, [rdi+MS.roots+V.data]
    mov ecx, [rdi+MS.roots+V.len]
.find:
    dec ecx
    js .add
    cmp [rax+rcx*8], rsi
    je .ret
    jmp .find
.add:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    lea rdi, [rbx+MS.roots]
    mov esi, 8
    call vec_slot
    mov [rax], r12
    add rsp, 8
    pop r12
    pop rbx
.ret:
    ret

; void mod_place(ModSet *m, CExpr *p)      notes that place p changes
;   rdi = m, rsi = p;  rbx = m; [rsp] heap
mod_place:
    push rbx
    sub rsp, 16
    mov rbx, rdi
    mov byte [rsp], 0
    mov rdi, rsi
    lea rsi, [rsp]
    call place_root_var
    cmp byte [rsp], 0
    je .root
    mov byte [rbx+MS.clobber], 1
.root:
    mov rdi, rbx
    mov rsi, rax
    call mod_root
    add rsp, 16
    pop rbx
    ret

; void mods_expr(CExpr *e, ModSet *m)      what an expression may change
;   rdi = e, rsi = m;  rbx = e, r12 = m, r13d = i
mods_expr:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    test rbx, rbx
    je .done
    mov eax, [rbx+CExpr.kind]
    cmp eax, CE_CALL
    je .call
    cmp eax, CE_CALL_VIRT
    je .call
    cmp eax, CE_CALL_IFACE
    je .call
    cmp eax, CE_CALL_CLOSURE
    je .call
    cmp eax, CE_INTR
    je .intr
    cmp eax, CE_CLOSURE
    je .closure
    cmp eax, CE_BLOCK
    je .block
    jmp .parts
.call:
    mov rdi, rbx
    call call_changes_objects
    test al, al
    je .call_args
    mov byte [r12+MS.clobber], 1
.call_args:
    xor r13d, r13d
.ca_loop:
    cmp r13d, [rbx+CExpr.nargs]
    jge .parts
    mov rax, [rbx+CExpr.refs]
    test rax, rax
    je .ca_recv
    cmp byte [rax+r13], 0
    jne .ca_mod
.ca_recv:
    ; the receiver of a struct method that is called with it
    test r13d, r13d
    jne .ca_next
    mov rax, [rbx+CExpr.fn]
    test rax, rax
    je .ca_next
    cmp byte [rax+Func.is_method], 0
    je .ca_next
    mov rcx, [rax+Func.owner]
    test rcx, rcx
    je .ca_next
    cmp dword [rcx+Type.kind], TY_STRUCT
    jne .ca_next
    mov ecx, [rbx+CExpr.nargs]
    cmp ecx, [rax+Func.nparams]
    jle .ca_next
.ca_mod:
    mov rdi, r12
    mov rax, [rbx+CExpr.args]
    mov rsi, [rax+r13*8]
    call mod_place
.ca_next:
    inc r13d
    jmp .ca_loop
.intr:
    mov eax, [rbx+CExpr.op]
    cmp eax, I_LIST_PUSH
    je .intr_place
    cmp eax, I_LIST_POP
    je .intr_place
    cmp eax, I_LIST_INSERT
    je .intr_place
    cmp eax, I_LIST_REMOVE_AT
    je .intr_place
    cmp eax, I_LIST_CLEAR
    je .intr_place
    cmp eax, I_MAP_SET
    je .intr_place
    cmp eax, I_MAP_REMOVE
    je .intr_place
    cmp eax, I_MAP_CLEAR
    je .intr_place
    cmp eax, I_SET_ADD
    je .intr_place
    cmp eax, I_LIST_EXTEND
    je .intr_place
    cmp eax, I_LIST_UNIQUE
    je .intr_place
    cmp eax, I_PAR_FOR
    je .intr_clobber
    cmp eax, I_PAR_RUN
    je .intr_clobber
    cmp eax, I_STREAM_NEXT
    je .intr_clobber
    cmp eax, I_PY_ATTEMPT
    je .intr_clobber
    jmp .parts
.intr_place:
    mov rdi, r12
    mov rax, [rbx+CExpr.args]
    mov rsi, [rax]
    call mod_place
    jmp .parts
.intr_clobber:
    mov byte [r12+MS.clobber], 1
    jmp .parts
.closure:
    ; a parallel task (or Py.attempt) reaches these variables in place and may change them
    xor r13d, r13d
.cl_loop:
    cmp r13d, [rbx+CExpr.nargs]
    jge .parts
    mov rax, [rbx+CExpr.refs]
    test rax, rax
    je .cl_next
    cmp byte [rax+r13], 0
    je .cl_next
    mov rdi, r12
    mov rax, [rbx+CExpr.args]
    mov rsi, [rax+r13*8]
    call mod_place
.cl_next:
    inc r13d
    jmp .cl_loop
.block:
    mov rdi, [rbx+CExpr.stmts]
    mov esi, [rbx+CExpr.nstmts]
    mov rdx, r12
    call mods_stmts
.parts:
    mov rdi, [rbx+CExpr.a]
    mov rsi, r12
    call mods_expr
    mov rdi, [rbx+CExpr.b]
    mov rsi, r12
    call mods_expr
    mov rdi, [rbx+CExpr.c]
    mov rsi, r12
    call mods_expr
    xor r13d, r13d
.args:
    cmp r13d, [rbx+CExpr.nargs]
    jge .done
    mov rax, [rbx+CExpr.args]
    mov rdi, [rax+r13*8]
    mov rsi, r12
    call mods_expr
    inc r13d
    jmp .args
.done:
    PLEAVE

; void mods_stmts(CStmt **ss, int n, ModSet *m)     what statements may change
;   rdi = ss, esi = n, rdx = m;  rbx = ss, r12d = n, r13 = m, r14d = i, r15 = s
mods_stmts:
    PENTER 8
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    xor r14d, r14d
.loop:
    cmp r14d, r12d
    jge .done
    mov r15, [rbx+r14*8]
    mov eax, [r15+CStmt.kind]
    cmp eax, CS_LET
    je .root
    cmp eax, CS_LOCK                  ; whatever the last holder left in the Mutex
    je .root
    cmp eax, CS_ASSIGN
    je .assign
    cmp eax, CS_YIELD                 ; other code runs before the generator continues
    jne .parts
    mov byte [r13+MS.clobber], 1
    jmp .parts
.root:
    mov rdi, r13
    mov rsi, [r15+CStmt.var]
    call mod_root
    jmp .parts
.assign:
    mov rdi, r13
    mov rsi, [r15+CStmt.target]
    call mod_place
.parts:
    mov rdi, [r15+CStmt.e]
    mov rsi, r13
    call mods_expr
    mov rdi, [r15+CStmt.target]
    mov rsi, r13
    call mods_expr
    mov rdi, [r15+CStmt.msg]
    mov rsi, r13
    call mods_expr
    mov rdi, [r15+CStmt.body]
    mov esi, [r15+CStmt.nbody]
    mov rdx, r13
    call mods_stmts
    mov rdi, [r15+CStmt.els]
    mov esi, [r15+CStmt.nels]
    mov rdx, r13
    call mods_stmts
    mov rdi, [r15+CStmt.step]
    mov esi, [r15+CStmt.nstep]
    mov rdx, r13
    call mods_stmts
    inc r14d
    jmp .loop
.done:
    PLEAVE

; bool in_mods(ModSet *m, Bind *b)    may the loop change this binding?
;   rdi = m, rsi = b
in_mods:
    cmp byte [rsi+Bind.heap], 0
    je .roots
    cmp byte [rdi+MS.clobber], 0
    jne .yes
.roots:
    mov rax, [rsi+Bind.key+Key.root]
    mov rdx, [rdi+MS.roots+V.data]
    mov ecx, [rdi+MS.roots+V.len]
.loop:
    dec ecx
    js .no
    cmp [rdx+rcx*8], rax
    jne .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; bool lin_subst_heads(Lin *out, const Lin *c, MK *mks, int nmk, State *back)
;   c with each loop-head symbol replaced by what its place holds in `back`.
;   rdi = out, rsi = c, rdx = mks, ecx = nmk, r8 = back
;   rbx = c, r12 = mks, r13d = nmk, r14d = i, r15d = k
;   frame: [rsp] Lin r, [rsp+128] Lin term, [rsp+256] out, [rsp+264] back
LS_R      equ 0
LS_TERM   equ 128
LS_OUT    equ 256
LS_BACK   equ 264
lin_subst_heads:
    PENTER 272
    mov [rsp+LS_OUT], rdi
    mov [rsp+LS_BACK], r8
    mov rbx, rsi
    mov r12, rdx
    mov r13d, ecx
    lea rdi, [rsp+LS_R]
    mov rsi, [rbx+Lin.c]
    mov rdx, [rbx+Lin.c+8]
    call lin_const
    xor r14d, r14d
.terms:
    cmp r14d, [rbx+Lin.n]
    jge .ok
    lea rdi, [rsp+LS_TERM]
    mov esi, [rbx+Lin.sym+r14*4]
    call lin_sym
    xor r15d, r15d
.heads:
    cmp r15d, r13d
    jge .add
    imul rsi, r15, MK_size
    add rsi, r12
    mov eax, [rbx+Lin.sym+r14*4]
    cmp [rsi+MK.head], eax
    jne .heads_next
    mov rdi, [rsp+LS_BACK]
    call bind_find                    ; rsi = &mks[k].key (offset 0)
    test rax, rax
    je .fail
    lea rdi, [rsp+LS_TERM]
    lea rsi, [rax+Bind.val]
    COPYB rdi, rsi, Lin_size
    jmp .add
.heads_next:
    inc r15d
    jmp .heads
.add:
    lea rdi, [rsp+LS_R]
    lea rsi, [rsp+LS_R]
    lea rdx, [rsp+LS_TERM]
    mov rcx, [rbx+Lin.coef+r14*8]
    mov r8, rcx
    sar r8, 63
    call lin_addmul
    test al, al
    je .fail
    inc r14d
    jmp .terms
.ok:
    mov rdi, [rsp+LS_OUT]
    lea rsi, [rsp+LS_R]
    COPYB rdi, rsi, Lin_size
    mov eax, 1
    PLEAVE
.fail:
    xor eax, eax
    PLEAVE

; void cond_candidates(State *entry, State *head, CExpr *c, LinVec *cands)
;   From the loop's condition: its loosened form (a < b gives a <= b), when it holds
;   on entry, is a candidate for staying true.
;   rdi = entry, rsi = head, rdx = c, rcx = cands
;   rbx = entry, r12 = head, r13 = c, r14 = cands
CC_DE     equ 0
CC_DH     equ 128
CC_ME     equ 256
CC_MH     equ 384
CC_SIZE   equ 512
cond_candidates:
    PENTER CC_SIZE
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    test r13, r13
    je .done
    mov eax, [r13+CExpr.kind]
    cmp eax, CE_AND
    je .and
    cmp eax, CE_BLOCK
    je .block
    cmp eax, CE_CMP
    jne .done
    mov eax, [r13+CExpr.op]
    cmp eax, OP_EQ
    je .done
    cmp eax, OP_NE
    je .done
    mov rdi, rbx                      ; de = a - b on entry
    mov rsi, r13
    lea rdx, [rsp+CC_DE]
    call cmp_terms
    test al, al
    je .done
    mov rdi, r12                      ; dh = a - b at the head
    mov rsi, r13
    lea rdx, [rsp+CC_DH]
    call cmp_terms
    test al, al
    je .done
    lea rdi, [rsp+CC_ME]
    lea rsi, [rsp+CC_DE]
    call lin_neg
    test al, al
    je .done
    lea rdi, [rsp+CC_MH]
    lea rsi, [rsp+CC_DH]
    call lin_neg
    test al, al
    je .done
    ; ge / gh: the negated pair for < and <=, the pair itself for > and >=;
    ; one more for the non-strict ones
    mov eax, [r13+CExpr.op]
    lea r15, [rsp+CC_ME]              ; ge (gh is 128 bytes further)
    cmp eax, OP_LT
    je .chosen
    cmp eax, OP_LE
    je .loosen
    lea r15, [rsp+CC_DE]
    cmp eax, OP_GT
    je .chosen
.loosen:
    add qword [r15+Lin.c], 1
    adc qword [r15+Lin.c+8], 0
    add qword [r15+Lin_size+Lin.c], 1
    adc qword [r15+Lin_size+Lin.c+8], 0
.chosen:
    mov rdi, rbx
    mov rsi, r15
    call entails
    test al, al
    je .done
    mov rdi, r14
    lea rsi, [r15+Lin_size]
    call lv_push
    jmp .done
.and:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+CExpr.a]
    mov rcx, r14
    call cond_candidates
    mov rdx, [r13+CExpr.b]
    jmp .again
.block:
    mov rdx, [r13+CExpr.a]
.again:
    mov rdi, rbx
    mov rsi, r12
    mov rcx, r14
    call cond_candidates
.done:
    PLEAVE

; void make_head(State *out, State *st, ModSet *ms, MK *mks, int nmk)
;   The state at the head of a loop: what the loop may change is forgotten
;   (bindings removed by moving the last one into their place), and each changed
;   place gets its head symbol, with what its type alone guarantees.
;   (The MAKE_HEAD macro of the C.)
;   rdi = out, rsi = st, rdx = ms, rcx = mks, r8d = nmk
;   rbx = out, r12 = ms, r13 = mks, r14d = nmk, r15d = i / k
;   frame: [rsp] Lin h, [rsp+128] Lin u, [rsp+256] lo, hi
MH_H      equ 0
MH_U      equ 128
MH_LOHI   equ 256
MH_SIZE   equ 288
make_head:
    PENTER MH_SIZE
    mov rbx, rdi
    mov r12, rdx
    mov r13, rcx
    mov r14d, r8d
    call st_copy
    xor r15d, r15d
.forget:
    cmp r15d, [rbx+St.nenv]
    jge .forgotten
    imul rsi, r15, Bind_size
    add rsi, [rbx+St.env]
    mov rdi, r12
    call in_mods
    test al, al
    je .keep
    dec dword [rbx+St.nenv]
    movsxd rax, dword [rbx+St.nenv]
    imul rsi, rax, Bind_size
    add rsi, [rbx+St.env]
    imul rdi, r15, Bind_size
    add rdi, [rbx+St.env]
    cmp rdi, rsi
    je .forget
    COPYB rdi, rsi, Bind_size
    jmp .forget
.keep:
    inc r15d
    jmp .forget
.forgotten:
    xor r15d, r15d
.heads:
    cmp r15d, r14d
    jge .done
    imul rax, r15, MK_size
    add rax, r13                      ; mks[k]
    push rax
    sub rsp, 8
    lea rdi, [rsp+16+MH_H]
    mov esi, [rax+MK.head]
    call lin_sym
    mov rax, [rsp+8]
    mov rdi, rbx
    mov rsi, rax                      ; key at offset 0
    lea rdx, [rsp+16+MH_H]
    movzx ecx, byte [rax+MK.is_len]
    movzx r8d, byte [rax+MK.heap]
    call bind_set
    add rsp, 8
    pop rax
    cmp byte [rax+MK.is_len], 0
    je .value
    mov rdi, rbx                      ; 0 <= h <= LEN_MAX
    lea rsi, [rsp+MH_H]
    call add_fact
    lea rdi, [rsp+MH_U]
    lea rsi, [rsp+MH_H]
    call lin_neg
    mov rax, LEN_MAX
    add [rsp+MH_U+Lin.c], rax
    adc qword [rsp+MH_U+Lin.c+8], 0
    mov rdi, rbx
    lea rsi, [rsp+MH_U]
    call add_fact
    jmp .next
.value:
    cmp dword [rax+MK.key+Key.nf], 0  ; a variable's own type bounds it
    jne .next
    mov rax, [rax+MK.key+Key.root]
    mov rdi, [rax+CVar.type]
    test rdi, rdi
    je .next
    lea rsi, [rsp+MH_LOHI]
    call type_range
    test al, al
    je .next
    lea rdi, [rsp+MH_U]               ; h - lo >= 0
    lea rsi, [rsp+MH_H]
    COPYB rdi, rsi, Lin_size
    mov rax, [rsp+MH_LOHI]
    sub [rsp+MH_U+Lin.c], rax
    mov rax, [rsp+MH_LOHI+8]
    sbb [rsp+MH_U+Lin.c+8], rax
    mov rdi, rbx
    lea rsi, [rsp+MH_U]
    call add_fact
    lea rdi, [rsp+MH_U]               ; hi - h >= 0
    lea rsi, [rsp+MH_H]
    call lin_neg
    mov rax, [rsp+MH_LOHI+16]
    add [rsp+MH_U+Lin.c], rax
    mov rax, [rsp+MH_LOHI+24]
    adc [rsp+MH_U+Lin.c+8], rax
    mov rdi, rbx
    lea rsi, [rsp+MH_U]
    call add_fact
.next:
    inc r15d
    jmp .heads
.done:
    PLEAVE

; void join_into(State *dst, State *other)     *dst = join(dst, other)
;   rdi = dst, rsi = other;  rbx = dst; frame: [rsp] State j
join_into:
    PENTER St_room
    mov rbx, rdi
    mov rdx, rsi
    mov rsi, rdi
    lea rdi, [rsp]
    call join
    lea rsi, [rsp]
    COPYB rbx, rsi, 32
    mov rax, [rsi+32]
    mov [rbx+32], rax
    PLEAVE

; void loop_pass(State *head, CStmt *s, State *body, State *back, LoopCtx *lc)
;   One pass through the loop from `head`: the body (from where the condition
;   holds), then the continues joined in, then the step. body gets the state after
;   the body; back the state at the end of the pass.
;   rdi = head, rsi = s, rdx = body, rcx = back, r8 = lc
;   rbx = s, r12 = body, r13 = back, r14 = lc, r15d = i; frame: junk Val
loop_pass:
    PENTER Val_size
    mov rbx, rsi
    mov r12, rdx
    mov r13, rcx
    mov r14, r8
    mov rsi, rdi
    mov rdi, r12
    call st_copy
    ZEROB r14, LC_size
    mov rdi, r12
    mov rsi, [rbx+CStmt.body]
    mov edx, [rbx+CStmt.nbody]
    mov rcx, r14
    call ex_stmts
    COPYB r13, r12, 32                ; back = body
    mov rax, [r12+32]
    mov [r13+32], rax
    xor r15d, r15d
.conts:
    cmp r15d, [r14+LC.nconts]
    jge .step
    imul rsi, r15, St_size
    add rsi, [r14+LC.conts]
    mov rdi, r13
    call join_into
    inc r15d
    jmp .conts
.step:
    mov rdi, r13
    mov rsi, [rbx+CStmt.step]
    mov edx, [rbx+CStmt.nstep]
    xor ecx, ecx
    call ex_stmts
    PLEAVE

; void ex_loop(State *st, CStmt *s)
;   A loop: finds facts about the values it changes that hold on entry and stay
;   true through a pass (an invariant), then makes the pass that counts.
;   rdi = st, rsi = s
;   rbx = st, r12 = s, r13d / r14d / r15 = loop counters and pointers
XL_MS     equ 0             ; ModSet ms (24)
XL_NMK    equ 24
XL_NOTH   equ 28
XL_ITER   equ 32
XL_SETTLED equ 36
XL_STRICT equ 40
XL_M      equ 44
XL_CANDS  equ 48            ; LinVec cands (16)
XL_HEAD   equ 64            ; State head
XL_BODY   equ 112           ; State body
XL_BACK   equ 160           ; State back
XL_EXIT   equ 208           ; State exit_
XL_LC     equ 256           ; LoopCtx lc (32)
XL_JUNK   equ 288           ; Val
XL_H      equ 432           ; Lin h
XL_D      equ 560           ; Lin d
XL_M2     equ 688           ; Lin m / diff
XL_HJ     equ 816           ; Lin hj
XL_SUB    equ 944           ; Lin sub
XL_OTHERS equ 1072          ; Lin others[10]  (1280)
XL_MKS    equ 2352          ; MK mks[16]  (2816)
XL_SIZE   equ 5168
ex_loop:
    PENTER XL_SIZE
    mov rbx, rdi
    mov r12, rsi
    lea rdi, [rsp+XL_MS]
    ZEROB rdi, 32                     ; ms, nmk, nothers, iter, settled
    mov rdi, [r12+CStmt.body]
    mov esi, [r12+CStmt.nbody]
    lea rdx, [rsp+XL_MS]
    call mods_stmts
    mov rdi, [r12+CStmt.step]
    mov esi, [r12+CStmt.nstep]
    lea rdx, [rsp+XL_MS]
    call mods_stmts
    mov rdi, [r12+CStmt.e]
    lea rsi, [rsp+XL_MS]
    call mods_expr
    ; ---- the values the loop changes, each with a new symbol for its value at the head
    xor r13d, r13d                    ; i over st->env
.mk_loop:
    cmp r13d, [rbx+St.nenv]
    jge .mk_done
    cmp dword [rsp+XL_NMK], 16
    jge .mk_done
    imul r14, r13, Bind_size
    add r14, [rbx+St.env]
    lea rdi, [rsp+XL_MS]
    mov rsi, r14
    call in_mods
    test al, al
    je .mk_next
    movsxd r15, dword [rsp+XL_NMK]
    inc dword [rsp+XL_NMK]
    imul r15, r15, MK_size
    lea r15, [rsp+XL_MKS+r15]
    movdqu xmm0, [r14+Bind.key]
    movdqu [r15+MK.key], xmm0
    mov rax, [r14+Bind.key+16]
    mov [r15+MK.key+16], rax
    lea rdi, [r15+MK.entry]
    lea rsi, [r14+Bind.val]
    COPYB rdi, rsi, Lin_size
    call fresh_sym
    mov [r15+MK.head], eax
    mov al, [r14+Bind.is_len]
    mov [r15+MK.is_len], al
    mov al, [r14+Bind.heap]
    mov [r15+MK.heap], al
.mk_next:
    inc r13d
    jmp .mk_loop
.mk_done:
    ; ---- values that stay the same through the loop, to compare the changing ones against
    lea rdi, [rsp+XL_OTHERS]
    ZEROB rdi, Lin_size
    mov dword [rsp+XL_NOTH], 1
    xor r13d, r13d
.oth_loop:
    cmp r13d, [rbx+St.nenv]
    jge .oth_done
    cmp dword [rsp+XL_NOTH], 10
    jge .oth_done
    imul r14, r13, Bind_size
    add r14, [rbx+St.env]
    lea rdi, [rsp+XL_MS]
    mov rsi, r14
    call in_mods
    test al, al
    jne .oth_next
    xor r15d, r15d
.oth_dup:
    cmp r15d, [rsp+XL_NOTH]
    jge .oth_add
    mov rdi, r15
    shl rdi, 7
    lea rdi, [rsp+XL_OTHERS+rdi]
    lea rsi, [r14+Bind.val]
    call lin_same
    test al, al
    jne .oth_next
    inc r15d
    jmp .oth_dup
.oth_add:
    movsxd rdi, dword [rsp+XL_NOTH]
    inc dword [rsp+XL_NOTH]
    shl rdi, 7
    lea rdi, [rsp+XL_OTHERS+rdi]
    lea rsi, [r14+Bind.val]
    COPYB rdi, rsi, Lin_size
.oth_next:
    inc r13d
    jmp .oth_loop
.oth_done:
    ; ---- candidate facts about the changing values: true on entry, and to be
    ; tested for staying true
    mov qword [rsp+XL_CANDS+LV.v], 0
    mov qword [rsp+XL_CANDS+LV.n], 0
    xor r13d, r13d                    ; k
.cand_k:
    cmp r13d, [rsp+XL_NMK]
    jge .cand_done
    imul r14, r13, MK_size
    lea r14, [rsp+XL_MKS+r14]         ; mks[k]; E = &mks[k].entry
    lea rdi, [rsp+XL_H]
    mov esi, [r14+MK.head]
    call lin_sym
    ; h - E and E - h
    lea rdi, [rsp+XL_D]
    lea rsi, [rsp+XL_H]
    lea rdx, [r14+MK.entry]
    call .sub_into
    test al, al
    je .cand_others
    call .push_d_and_neg
.cand_others:
    xor r15d, r15d                    ; u
.cand_u:
    cmp r15d, [rsp+XL_NOTH]
    jge .cand_pairs
    mov rdi, r15
    shl rdi, 7
    lea rdi, [rsp+XL_OTHERS+rdi]      ; U
    lea rsi, [r14+MK.entry]
    call lin_same
    test al, al
    jne .cand_u_next
    mov dword [rsp+XL_STRICT], 0
.cand_strict:
    ; E >= U + strict on entry: h - U - strict is a candidate
    call .cur_u
    mov rdx, rax
    mov rdi, rbx
    lea rsi, [r14+MK.entry]
    mov ecx, [rsp+XL_STRICT]
    xor r8d, r8d
    call ent_ge
    test al, al
    je .cand_le
    call .cur_u
    lea rdi, [rsp+XL_D]
    lea rsi, [rsp+XL_H]
    mov rdx, rax
    call .sub_into
    test al, al
    je .cand_le
    call .push_d_minus_strict
.cand_le:
    ; U >= E + strict on entry: U - h - strict is a candidate
    call .cur_u
    mov rsi, rax
    mov rdi, rbx
    lea rdx, [r14+MK.entry]
    mov ecx, [rsp+XL_STRICT]
    xor r8d, r8d
    call ent_ge
    test al, al
    je .cand_strict_next
    call .cur_u
    lea rdi, [rsp+XL_D]
    mov rsi, rax
    lea rdx, [rsp+XL_H]
    call .sub_into
    test al, al
    je .cand_strict_next
    call .push_d_minus_strict
.cand_strict_next:
    inc dword [rsp+XL_STRICT]
    cmp dword [rsp+XL_STRICT], 2
    jl .cand_strict
.cand_u_next:
    inc r15d
    jmp .cand_u
.cand_pairs:
    ; two changing values a constant apart on entry: h - hj - diff, both ways
    lea r15d, [r13+1]                 ; j
.cand_j:
    cmp r15d, [rsp+XL_NMK]
    jge .cand_k_next
    imul rdx, r15, MK_size
    lea rdx, [rsp+XL_MKS+rdx+MK.entry]
    lea rdi, [rsp+XL_M2]              ; diff = E - Ej
    lea rsi, [r14+MK.entry]
    call .sub_into
    test al, al
    je .cand_j_next
    cmp dword [rsp+XL_M2+Lin.n], 0
    jne .cand_j_next
    imul rax, r15, MK_size
    lea rdi, [rsp+XL_HJ]
    mov esi, [rsp+XL_MKS+rax+MK.head]
    call lin_sym
    lea rdi, [rsp+XL_D]
    lea rsi, [rsp+XL_H]
    lea rdx, [rsp+XL_HJ]
    call .sub_into
    test al, al
    je .cand_j_next
    mov rax, [rsp+XL_M2+Lin.c]
    sub [rsp+XL_D+Lin.c], rax
    mov rax, [rsp+XL_M2+Lin.c+8]
    sbb [rsp+XL_D+Lin.c+8], rax
    call .push_d_and_neg
.cand_j_next:
    inc r15d
    jmp .cand_j
.cand_k_next:
    inc r13d
    jmp .cand_k
.cand_done:
    ; ---- from the loop's condition
    lea rdi, [rsp+XL_HEAD]
    call .make_head
    mov rdi, rbx
    lea rsi, [rsp+XL_HEAD]
    mov rdx, [r12+CStmt.e]
    lea rcx, [rsp+XL_CANDS]
    call cond_candidates
    ; ---- drop candidates until the rest survive a pass through the loop
    mov dword [rsp+XL_SETTLED], 0
    inc dword [recording_off]
    mov dword [rsp+XL_ITER], 0
.iter:
    cmp dword [rsp+XL_ITER], 12
    jge .iter_done
    cmp dword [rsp+XL_SETTLED], 0
    jne .iter_done
    lea rdi, [rsp+XL_HEAD]
    call .make_head
    call .add_cands
    lea rdi, [rsp+XL_BODY]
    lea rsi, [rsp+XL_HEAD]
    call st_copy
    cmp qword [r12+CStmt.e], 0
    je .iter_body
    lea rdi, [rsp+XL_JUNK]
    lea rsi, [rsp+XL_BODY]
    mov rdx, [r12+CStmt.e]
    mov ecx, 1
    call ev
    lea rdi, [rsp+XL_BODY]
    mov rsi, [r12+CStmt.e]
    mov edx, 1
    call assume
.iter_body:
    lea rdi, [rsp+XL_BODY]
    mov rsi, r12
    lea rdx, [rsp+XL_BODY]
    lea rcx, [rsp+XL_BACK]
    lea r8, [rsp+XL_LC]
    call loop_pass
    mov dword [rsp+XL_SETTLED], 1
    cmp byte [rsp+XL_BACK+St.dead], 0
    jne .iter_next
    xor r13d, r13d                    ; i
    mov dword [rsp+XL_M], 0
.keep_loop:
    cmp r13d, [rsp+XL_CANDS+LV.n]
    jge .keep_done
    mov r14, r13
    shl r14, 7
    add r14, [rsp+XL_CANDS+LV.v]      ; cands.v[i]
    lea rdi, [rsp+XL_SUB]
    mov rsi, r14
    lea rdx, [rsp+XL_MKS]
    mov ecx, [rsp+XL_NMK]
    lea r8, [rsp+XL_BACK]
    call lin_subst_heads
    test al, al
    je .drop
    lea rdi, [rsp+XL_BACK]
    lea rsi, [rsp+XL_SUB]
    call entails
    test al, al
    je .drop
    movsxd rdi, dword [rsp+XL_M]
    inc dword [rsp+XL_M]
    shl rdi, 7
    add rdi, [rsp+XL_CANDS+LV.v]
    cmp rdi, r14
    je .keep_next
    COPYB rdi, r14, Lin_size
    jmp .keep_next
.drop:
    mov dword [rsp+XL_SETTLED], 0
.keep_next:
    inc r13d
    jmp .keep_loop
.keep_done:
    mov eax, [rsp+XL_M]
    mov [rsp+XL_CANDS+LV.n], eax
.iter_next:
    inc dword [rsp+XL_ITER]
    jmp .iter
.iter_done:
    dec dword [recording_off]
    cmp dword [rsp+XL_SETTLED], 0
    jne .counting
    mov dword [rsp+XL_CANDS+LV.n], 0
.counting:
    ; ---- the pass that counts
    lea rdi, [rsp+XL_HEAD]
    call .make_head
    call .add_cands
    mov rdi, [rsp+XL_CANDS+LV.v]
    call free
    cmp qword [r12+CStmt.e], 0
    je .count_copies
    lea rdi, [rsp+XL_JUNK]
    lea rsi, [rsp+XL_HEAD]
    mov rdx, [r12+CStmt.e]
    mov ecx, 1
    call ev
.count_copies:
    lea rdi, [rsp+XL_EXIT]
    lea rsi, [rsp+XL_HEAD]
    call st_copy
    lea rdi, [rsp+XL_BODY]
    lea rsi, [rsp+XL_HEAD]
    call st_copy
    cmp qword [r12+CStmt.e], 0
    je .no_cond
    lea rdi, [rsp+XL_EXIT]
    mov rsi, [r12+CStmt.e]
    xor edx, edx
    call assume
    lea rdi, [rsp+XL_BODY]
    mov rsi, [r12+CStmt.e]
    mov edx, 1
    call assume
    jmp .count_pass
.no_cond:
    mov byte [rsp+XL_EXIT+St.dead], 1
.count_pass:
    lea rdi, [rsp+XL_BODY]
    mov rsi, r12
    lea rdx, [rsp+XL_BODY]
    lea rcx, [rsp+XL_BACK]
    lea r8, [rsp+XL_LC]
    call loop_pass
    ; after the loop: where the condition failed, joined with every break
    xor r13d, r13d
.breaks:
    cmp r13d, [rsp+XL_LC+LC.nbreaks]
    jge .result
    imul rsi, r13, St_size
    add rsi, [rsp+XL_LC+LC.breaks]
    lea rdi, [rsp+XL_EXIT]
    call join_into
    inc r13d
    jmp .breaks
.result:
    ; variables declared inside the loop are gone
    lea rsi, [rsp+XL_EXIT]
    COPYB rbx, rsi, 32
    mov rax, [rsi+32]
    mov [rbx+32], rax
    PLEAVE

; ex_loop's helpers, run in its frame (rsp = ex_loop's rsp - 8); those that call
; keep rsp aligned.

; make_head(rdi, st, &ms, mks, nmk)
.make_head:
    sub rsp, 8
    mov rsi, rbx
    lea rdx, [rsp+16+XL_MS]
    lea rcx, [rsp+16+XL_MKS]
    mov r8d, [rsp+16+XL_NMK]
    call make_head
    add rsp, 8
    ret

; every candidate becomes a fact of the head
.add_cands:
    push r13
    xor r13d, r13d
.ac_loop:
    cmp r13d, [rsp+16+XL_CANDS+LV.n]
    jge .ac_done
    mov rsi, r13
    shl rsi, 7
    add rsi, [rsp+16+XL_CANDS+LV.v]
    lea rdi, [rsp+16+XL_HEAD]
    call add_fact
    inc r13d
    jmp .ac_loop
.ac_done:
    pop r13
    ret

; al = lin_addmul(rdi, rsi, rdx, -1)
.sub_into:
    mov rcx, -1
    mov r8, -1
    jmp lin_addmul

; rax = &others[u]   (u = r15)
.cur_u:
    mov rax, r15
    shl rax, 7
    lea rax, [rsp+8+XL_OTHERS+rax]
    ret

; push d, and -d when it fits
.push_d_and_neg:
    sub rsp, 8
    lea rdi, [rsp+16+XL_CANDS]
    lea rsi, [rsp+16+XL_D]
    call lv_push
    lea rdi, [rsp+16+XL_M2]
    lea rsi, [rsp+16+XL_D]
    call lin_neg
    test al, al
    je .pdn_done
    lea rdi, [rsp+16+XL_CANDS]
    lea rsi, [rsp+16+XL_M2]
    call lv_push
.pdn_done:
    add rsp, 8
    ret

; push d - strict
.push_d_minus_strict:
    sub rsp, 8
    movsxd rax, dword [rsp+16+XL_STRICT]
    sub [rsp+16+XL_D+Lin.c], rax
    sbb qword [rsp+16+XL_D+Lin.c+8], 0
    lea rdi, [rsp+16+XL_CANDS]
    lea rsi, [rsp+16+XL_D]
    call lv_push
    add rsp, 8
    ret

; ======================================================================== statements

; void push_state(State **arr, int *n, State *s)
;   Appends a copy of s to a list of states (a new array each time, as in the C).
;   rdi = arr, rsi = n, rdx = s;  rbx = arr, r12 = n, r13 = s, r14 = the new array
push_state:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [r12]
    inc eax
    imul rdi, rax, St_size
    call xalloc
    mov r14, rax
    movsxd rdx, dword [r12]
    test edx, edx
    je .copy
    mov rdi, r14
    mov rsi, [rbx]
    imul rdx, rdx, St_size
    call memcpy
.copy:
    movsxd rdi, dword [r12]
    imul rdi, rdi, St_size
    add rdi, r14
    mov rsi, r13
    call st_copy
    mov [rbx], r14
    inc dword [r12]
    PLEAVE

; void ex_stmt(State *st, CStmt *s, LoopCtx *lc)
;   rdi = st, rsi = s, rdx = lc
;   rbx = st, r12 = s, r13 = lc, r14 = the target / variable, r15d = scratch
XS_V      equ 0             ; Val val
XS_L      equ 144           ; Val l   } next to each other, for index_oblige
XS_I      equ 288           ; Val i   }
XS_SA     equ 432           ; State a
XS_SB     equ 480           ; State b
XS_KEY    equ 528           ; Key
XS_FLAG   equ 552           ; bool (through)
XS_WHAT   equ 560
XS_WHY    equ 576           ; Missing why: the question a plain condition left open
XS_M      equ 736           ; SB m: the message about an `assert`
XS_SIZE   equ 760
ex_stmt:
    PENTER XS_SIZE
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [r12+CStmt.kind]
    cmp eax, CS_EXPR
    je .expr
    cmp eax, CS_LET
    je .let
    cmp eax, CS_ASSIGN
    je .assign
    cmp eax, CS_IF
    je .if
    cmp eax, CS_LOOP
    je .loop
    cmp eax, CS_BREAK
    je .break
    cmp eax, CS_CONTINUE
    je .continue
    cmp eax, CS_RETURN
    je .return
    cmp eax, CS_TAILCALL
    je .return
    cmp eax, CS_LOCK
    je .lock
    cmp eax, CS_YIELD
    je .yield
    cmp eax, CS_BLOCK
    je .block
    cmp eax, CS_CHECK
    je .check
    cmp eax, CS_UNREACHABLE
    je .dead
    jmp .done
.expr:
    call .eval_e
    jmp .done
.let:
    lea rdi, [rsp+XS_V]
    ZEROB rdi, Val_size
    cmp qword [r12+CStmt.e], 0
    je .let_val
    lea rdi, [rsp+XS_V]
    mov rsi, rbx
    mov rdx, [r12+CStmt.e]
    mov ecx, 1
    call ev
.let_val:
    mov r14, [r12+CStmt.var]
    cmp qword [r14+CVar.type], 0
    je .done
    mov [rsp+XS_KEY+Key.root], r14
    mov qword [rsp+XS_KEY+Key.nf], 0
    mov qword [rsp+XS_KEY+Key.f+4], 0
    mov rdi, rbx
    mov rsi, r14
    call forget_root
    cmp qword [r12+CStmt.e], 0
    je .done
    mov rdi, [r14+CVar.type]
    call int_like
    test al, al
    jne .let_bind
    mov rdi, [r14+CVar.type]
    call seq_like
    test al, al
    je .done
.let_bind:
    cmp byte [rsp+XS_V+Val.has], 0
    jne .let_has
    lea rdi, [rsp+XS_V]
    mov rsi, rbx
    mov rdx, [r14+CVar.type]
    call fresh_val
.let_has:
    mov rdi, [r14+CVar.type]
    call seq_like
    mov rdi, rbx
    lea rsi, [rsp+XS_KEY]
    lea rdx, [rsp+XS_V+Val.lin]
    movzx ecx, al
    xor r8d, r8d
    call bind_set
    jmp .done
.assign:
    lea rdi, [rsp+XS_V]
    mov rsi, rbx
    mov rdx, [r12+CStmt.e]
    mov ecx, 1
    call ev
    mov r14, [r12+CStmt.target]
    mov eax, [r14+CExpr.kind]
    cmp eax, CE_INDEX
    je .assign_index
    cmp eax, CE_MAP_GET
    je .assign_map
    cmp eax, CE_VAR
    je .assign_set
    lea rdi, [rsp+XS_L]               ; the target's own parts are worked out too
    mov rsi, rbx
    mov rdx, [r14+CExpr.a]
    mov ecx, 1
    call ev
.assign_set:
    mov rdi, rbx
    mov rsi, r14
    lea rdx, [rsp+XS_V]
    call set_place
    jmp .done
.assign_index:
    ; the target's own indexes are worked out (and tested) too
    lea rdi, [rsp+XS_L]
    mov rsi, rbx
    mov rdx, [r14+CExpr.a]
    mov ecx, 1
    call ev
    lea rdi, [rsp+XS_I]
    mov rsi, rbx
    mov rdx, [r14+CExpr.b]
    mov ecx, 1
    call ev
    cmp byte [r14+CExpr.checked], 0
    je .assign_par
    mov rdi, rbx
    mov rsi, r14
    lea rdx, [rsp+XS_L]
    lea rcx, [str_idx_list]
    call index_oblige
.assign_par:
    mov rdi, rbx
    mov rsi, r14
    lea rdx, [rsp+XS_I]
    call par_oblige
    jmp .assign_contents
.assign_map:
    lea rdi, [rsp+XS_L]
    mov rsi, rbx
    mov rdx, [r14+CExpr.a]
    mov ecx, 1
    call ev
    lea rdi, [rsp+XS_L]
    mov rsi, rbx
    mov rdx, [r14+CExpr.b]
    mov ecx, 1
    call ev
.assign_contents:
    ; contents are not tracked; only note that something behind an object changed
    mov byte [rsp+XS_FLAG], 0
    mov rdi, r14
    lea rsi, [rsp+XS_FLAG]
    call place_root_var
    cmp byte [rsp+XS_FLAG], 0
    je .done
    mov rdi, rbx
    mov rsi, r14
    call clobber_written
    jmp .done
.if:
    call .eval_e
    lea rdi, [rsp+XS_SA]
    mov rsi, rbx
    call st_copy
    lea rdi, [rsp+XS_SB]
    mov rsi, rbx
    call st_copy
    lea rdi, [rsp+XS_SA]
    mov rsi, [r12+CStmt.e]
    mov edx, 1
    call assume
    lea rdi, [rsp+XS_SB]
    mov rsi, [r12+CStmt.e]
    xor edx, edx
    call assume
    lea rdi, [rsp+XS_SA]
    mov rsi, [r12+CStmt.body]
    mov edx, [r12+CStmt.nbody]
    mov rcx, r13
    call ex_stmts
    lea rdi, [rsp+XS_SB]
    mov rsi, [r12+CStmt.els]
    mov edx, [r12+CStmt.nels]
    mov rcx, r13
    call ex_stmts
    mov rdi, rbx
    lea rsi, [rsp+XS_SA]
    lea rdx, [rsp+XS_SB]
    call join
    jmp .done
.loop:
    mov rdi, rbx
    mov rsi, r12
    call ex_loop
    jmp .done
.break:
    test r13, r13
    je .dead
    lea rdi, [r13+LC.breaks]
    lea rsi, [r13+LC.nbreaks]
    mov rdx, rbx
    call push_state
    jmp .dead
.continue:
    test r13, r13
    je .dead
    lea rdi, [r13+LC.conts]
    lea rsi, [r13+LC.nconts]
    mov rdx, rbx
    call push_state
    jmp .dead
.return:
    call .eval_e
.dead:
    mov byte [rbx+St.dead], 1
    jmp .done
.lock:
    ; the value inside a Mutex is whatever the last holder left there
    call .eval_e
    mov rdi, rbx
    mov rsi, [r12+CStmt.var]
    call forget_root
    mov rdi, rbx
    mov rsi, [r12+CStmt.body]
    mov edx, [r12+CStmt.nbody]
    mov rcx, r13
    call ex_stmts
    mov rdi, rbx
    mov rsi, [r12+CStmt.var]
    call forget_root
    jmp .done
.yield:
    ; other code runs before the generator continues: only its own variables are still known
    call .eval_e
    mov rdi, rbx
    call clobber_heap
    jmp .done
.block:
    mov rdi, rbx
    mov rsi, [r12+CStmt.body]
    mov edx, [r12+CStmt.nbody]
    mov rcx, r13
    call ex_stmts
    jmp .done
.check:
    call .eval_e
    cmp dword [r12+CStmt.stop], STOP_REQUIRES
    je .assume_it
    mov rdi, rbx
    mov rsi, [r12+CStmt.e]
    call prove
    movzx r15d, al                    ; ok
    lea rdi, [rsp+XS_WHY]             ; why = {0}, or the question that failed last
    ZEROB rdi, Missing_size
    test r15d, r15d
    jne .check_effects
    mov rdi, [r12+CStmt.e]
    call plain_cond
    test al, al
    je .check_effects
    lea rdi, [rsp+XS_WHY]
    COPYB rdi, missing, Missing_size
.check_effects:
    ; a test whose condition does something (prints, changes a variable) still has
    ; to run, proved or not
    test r15d, r15d
    je .check_msg
    cmp byte [rbx+St.dead], 0
    jne .check_msg
    mov rdi, [r12+CStmt.e]
    call expr_effects
    test eax, eax
    je .check_msg
    xor r15d, r15d
.check_msg:
    ; the message is only worked out when the test fails, but what it calls and
    ; indexes is looked at all the same
    cmp qword [r12+CStmt.msg], 0
    je .check_record
    lea rdi, [rsp+XS_SA]
    mov rsi, rbx
    call st_copy
    lea rdi, [rsp+XS_L]
    lea rsi, [rsp+XS_SA]
    mov rdx, [r12+CStmt.msg]
    mov ecx, 1
    call ev
.check_record:
    cmp dword [recording_off], 0
    jne .assume_it
    mov [r12+CStmt.proved], r15b
    mov eax, [r12+CStmt.stop]
    cmp eax, STOP_ASSERT
    jne .not_assert
    inc dword [cur_total]
    test r15d, r15d
    je .assert_failed
    inc dword [cur_proved]
    jmp .assume_it
.assert_failed:
    pxor xmm0, xmm0                   ; m = {0}
    movdqu [rsp+XS_M], xmm0
    mov qword [rsp+XS_M+16], 0
    lea rdi, [rsp+XS_M]
    lea rsi, [msg_assert]
    call sb_puts
    lea rsi, [rsp+XS_WHY]
    COPYB missing, rsi, Missing_size
    lea rdi, [rsp+XS_M]
    mov esi, 1
    lea rdx, [str_assert_settle]
    call explain_missing
    lea rdi, [rsp+XS_M]
    lea rsi, [msg_assert_check]
    call sb_puts
    lea rdi, [rsp+XS_M]
    call sb_str
    mov rcx, rax
    mov rdi, [r12+CStmt.loc]
    mov esi, [r12+CStmt.loc+8]
    lea rdx, [fmt_s]
    xor eax, eax
    call error_at
    mov rdi, [rsp+XS_M+SB.data]
    call free
    jmp .assume_it
.not_assert:
    lea rcx, [str_check]
    cmp eax, STOP_ENSURES
    jne .w1
    lea rcx, [str_ensures]
.w1:
    cmp eax, STOP_INVARIANT
    jne .w2
    lea rcx, [str_invariant]
.w2:
    cmp eax, STOP_DECREASES
    jne .w3
    lea rcx, [str_decreases]
.w3:
    mov [rsp+XS_WHAT], rcx
    ; a quantifier that could not be proved is tested with a loop
    test r15d, r15d
    jne .no_warn
    cmp eax, STOP_CHECK
    je .no_warn
    mov rdx, [r12+CStmt.e]
    cmp dword [rdx+CExpr.kind], CE_BLOCK
    jne .no_warn
    mov edx, [rdx+CExpr.index]
    lea rcx, [str_forall]
    cmp edx, QUANT_ALL
    je .warn
    lea rcx, [str_exists]
    cmp edx, QUANT_ANY
    jne .no_warn
.warn:
    mov rdi, [r12+CStmt.loc]
    mov esi, [r12+CStmt.loc+8]
    STRLIT rdx, "this `%s` could not be proved, so the program tests it with a loop every time it gets here"
    xor eax, eax
    call warn_at
.no_warn:
    cmp dword [r12+CStmt.stop], STOP_CHECK
    jne .oblige_check
    test r15d, r15d
    je .assume_it
    inc dword [cur_total]
    inc dword [cur_proved]
    jmp .assume_it
.oblige_check:
    lea rsi, [rsp+XS_WHY]
    COPYB missing, rsi, Missing_size
    lea rdi, [fmt_holds]
    mov rsi, [rsp+XS_WHAT]
    xor eax, eax
    call xfmt
    mov r8, rax
    mov rdi, [r12+CStmt.loc]
    mov esi, [r12+CStmt.loc+8]
    mov edx, r15d
    mov rcx, [rsp+XS_WHAT]
    call oblige_at
.assume_it:
    mov rdi, rbx
    mov rsi, [r12+CStmt.e]
    mov edx, 1
    call assume
.done:
    PLEAVE

; ex_stmt's helper (rsp = ex_stmt's rsp - 8): work out s->e for real
.eval_e:
    sub rsp, 8
    lea rdi, [rsp+16+XS_V]
    mov rsi, rbx
    mov rdx, [r12+CStmt.e]
    mov ecx, 1
    call ev
    add rsp, 8
    ret

section .rodata
str_check:      db "check", 0
str_ensures:    db "ensures", 0
str_invariant:  db "invariant", 0
str_decreases:  db "decreases", 0
str_forall:     db "forall", 0
str_exists:     db "exists", 0
fmt_holds:      db "cannot show that this `%s` holds", 0
msg_assert:     db "cannot prove this `assert`", 10, "note: an `assert` must be shown true when compiling", 0
str_assert_settle: db "add a test, a `requires` or an `invariant` that settles it", 0
msg_assert_check: db 10, "help: or use `check` instead, which tests it while the program runs", 0
msg_need_strict: db "%s", 10, "note: `%s` is strict, so this must be proved when compiling", 10, "help: add a test, a `requires`, or an `invariant` that settles it", 0
section .text

; void ex_stmts(State *st, CStmt **ss, int n, LoopCtx *lc)
;   rdi = st, rsi = ss, edx = n, rcx = lc
;   rbx = st, r12 = ss, r13d = n, r14 = lc, r15d = i
ex_stmts:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov r14, rcx
    xor r15d, r15d
.loop:
    cmp r15d, r13d
    jge .done
    mov rdi, rbx
    mov rsi, [r12+r15*8]
    mov rdx, r14
    call ex_stmt
    inc r15d
    jmp .loop
.done:
    PLEAVE

; ======================================================================== driver and report

; void prove_func(Func *f)
;   Walks one function's body and files its report.
;   rdi = f;  rbx = f, r12d = i, r13 = params[i]->type
;   frame: [rsp] State st, [rsp+48] Key, [rsp+80] Val v
PF_ST     equ 0
PF_KEY    equ 48
PF_V      equ 80
PF_SIZE   equ 224
prove_func:
    PENTER PF_SIZE
    mov rbx, rdi
    ZEROB rsp, St_room
    mov [cur_fn], rbx
    mov dword [prods+V.len], 0
    mov dword [cur_total], 0
    mov dword [cur_proved], 0
    mov dword [cur_left+V.len], 0
    mov al, [opt_strict]
    mov [cur_strict], al
    mov rax, rbx                      ; strict when it, or a function it is written in, is
.strict:
    test rax, rax
    je .strict_done
    cmp byte [rax+Func.is_strict], 0
    je .strict_up
    mov byte [cur_strict], 1
.strict_up:
    cmp byte [rax+Func.is_lambda], 0
    je .strict_done
    mov rax, [rax+Func.outer]
    jmp .strict
.strict_done:
    mov rax, [rbx+Func.module]
    test rax, rax
    je .lib_done
    cmp byte [rax+Module.is_lib], 0
    je .lib_done
    mov byte [cur_strict], 0
.lib_done:
    ; name the parameters' values up front, so every path through the function talks
    ; about the same ones
    mov edi, [rbx+Func.nparams]
    inc edi
    shl rdi, 2
    call xalloc
    mov [rbx+Func.entry_syms], rax
    xor r12d, r12d
.params:
    cmp r12d, [rbx+Func.nparams]
    jge .params_done
    mov rax, [rbx+Func.params]
    mov rax, [rax+r12*8]
    mov r13, [rax+CVar.type]
    mov [rsp+PF_KEY+Key.root], rax
    mov qword [rsp+PF_KEY+Key.nf], 0
    mov qword [rsp+PF_KEY+Key.f+4], 0
    mov rax, [rbx+Func.entry_syms]
    mov dword [rax+r12*4], -1
    mov rdi, r13
    call int_like
    test al, al
    jne .param_named
    mov rdi, r13
    call seq_like
    test al, al
    je .params_next
.param_named:
    lea rdi, [rsp+PF_V]
    lea rsi, [rsp+PF_ST]
    mov rdx, r13
    call fresh_val
    mov rdi, r13
    call seq_like
    lea rdi, [rsp+PF_ST]
    lea rsi, [rsp+PF_KEY]
    lea rdx, [rsp+PF_V+Val.lin]
    movzx ecx, al
    xor r8d, r8d
    call bind_set
    cmp dword [rsp+PF_V+Val.lin+Lin.n], 1
    jne .params_next
    cmp qword [rsp+PF_V+Val.lin+Lin.coef], 1
    jne .params_next
    mov rax, [rsp+PF_V+Val.lin+Lin.c]
    or rax, [rsp+PF_V+Val.lin+Lin.c+8]
    jne .params_next
    mov eax, [rsp+PF_V+Val.lin+Lin.sym]
    mov rcx, [rbx+Func.entry_syms]
    mov [rcx+r12*4], eax
.params_next:
    inc r12d
    jmp .params
.params_done:
    ; strict code states its needs itself, with `requires`
    mov qword [cur_entry], 0
    mov rdi, rbx
    call needs_possible
    test al, al
    je .entry_set
    cmp byte [cur_strict], 0
    jne .entry_set
    mov rax, [rbx+Func.entry_syms]
    mov [cur_entry], rax
.entry_set:
    lea rdi, [rsp+PF_ST]
    mov rsi, [rbx+Func.body]
    mov edx, [rbx+Func.nbody]
    xor ecx, ecx
    call ex_stmts
    mov qword [cur_entry], 0
    mov byte [rbx+Func.prove_done], 1
    ; the report: { f, cur_total, cur_proved, copy of cur_left, cur_left.len }
    xor r13d, r13d
    movsxd r12, dword [cur_left+V.len]
    test r12d, r12d
    je .filed_left
    imul rdi, r12, Left_size
    call xalloc
    mov r13, rax
    mov rdi, rax
    mov rsi, [cur_left+V.data]
    imul rdx, r12, Left_size
    call memcpy
.filed_left:
    lea rdi, [reports]
    mov esi, FR_size
    call vec_slot
    mov [rax+FR.fn], rbx
    mov ecx, [cur_total]
    mov [rax+FR.total], ecx
    mov ecx, [cur_proved]
    mov [rax+FR.proved], ecx
    mov [rax+FR.left], r13
    mov [rax+FR.nleft], r12d
    mov dword [rax+FR.order], 0
    PLEAVE

; int func_pos(Func *f)      f's place in all_funcs (all_funcs.len if absent)
;   rdi = f
func_pos:
    mov rdx, [all_funcs+V.data]
    mov ecx, [all_funcs+V.len]
    xor eax, eax
.loop:
    cmp eax, ecx
    jge .ret
    cmp [rdx+rax*8], rdi
    je .ret
    inc eax
    jmp .loop
.ret:
    ret

; int report_cmp(const void *a, const void *b)     qsort order: by `order`
;   rdi = a, rsi = b
report_cmp:
    mov eax, [rdi+FR.order]
    sub eax, [rsi+FR.order]
    ret

; void callees_expr(CExpr *e, FuncVec *out)      the functions an expression calls directly
;   rdi = e, rsi = out;  rbx = e, r12 = out, r13d = i
callees_expr:
    PENTER 8
    mov rbx, rdi
    mov r12, rsi
    test rbx, rbx
    je .done
    mov eax, [rbx+CExpr.kind]
    cmp eax, CE_CALL
    je .fn
    cmp eax, CE_CALL_VIRT
    je .fn
    cmp eax, CE_CLOSURE
    je .fn
    cmp eax, CE_BLOCK
    jne .parts
    mov rdi, [rbx+CExpr.stmts]
    mov esi, [rbx+CExpr.nstmts]
    mov rdx, r12
    call callees_stmts
    jmp .parts
.fn:
    mov r13, [rbx+CExpr.fn]
    test r13, r13
    je .parts
    mov rdi, r12
    mov esi, 8
    call vec_slot
    mov [rax], r13
.parts:
    mov rdi, [rbx+CExpr.a]
    mov rsi, r12
    call callees_expr
    mov rdi, [rbx+CExpr.b]
    mov rsi, r12
    call callees_expr
    cmp dword [rbx+CExpr.kind], CE_INDEX
    je .args
    mov rdi, [rbx+CExpr.c]
    mov rsi, r12
    call callees_expr
.args:
    xor r13d, r13d
.args_loop:
    cmp r13d, [rbx+CExpr.nargs]
    jge .done
    mov rax, [rbx+CExpr.args]
    mov rdi, [rax+r13*8]
    mov rsi, r12
    call callees_expr
    inc r13d
    jmp .args_loop
.done:
    PLEAVE

; void callees_stmts(CStmt **ss, int n, FuncVec *out)
;   rdi = ss, esi = n, rdx = out;  rbx = ss, r12d = n, r13 = out, r14d = i, r15 = s
callees_stmts:
    PENTER 8
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    xor r14d, r14d
.loop:
    cmp r14d, r12d
    jge .done
    mov r15, [rbx+r14*8]
    mov rdi, [r15+CStmt.e]
    mov rsi, r13
    call callees_expr
    mov rdi, [r15+CStmt.target]
    mov rsi, r13
    call callees_expr
    mov rdi, [r15+CStmt.msg]
    mov rsi, r13
    call callees_expr
    mov rdi, [r15+CStmt.body]
    mov esi, [r15+CStmt.nbody]
    mov rdx, r13
    call callees_stmts
    mov rdi, [r15+CStmt.els]
    mov esi, [r15+CStmt.nels]
    mov rdx, r13
    call callees_stmts
    mov rdi, [r15+CStmt.step]
    mov esi, [r15+CStmt.nstep]
    mov rdx, r13
    call callees_stmts
    inc r14d
    jmp .loop
.done:
    PLEAVE

; void prove_ordered(Func *f)
;   Proves f after the functions it calls, so that what a callee needs is known when
;   its callers are looked at.   rdi = f
;   rbx = f, r12d = i; frame: [rsp] FuncVec cs
prove_ordered:
    PENTER 16
    mov rbx, rdi
    cmp dword [rbx+Func.state], 2
    jne .done
    cmp byte [rbx+Func.prove_done], 0
    jne .done
    mov rax, [rbx+Func.decl]          ; nothing to prove about foreign code
    test rax, rax
    je .not_foreign
    cmp dword [rax+FuncDecl.foreign], 0
    jne .done
.not_foreign:
    ; a circle of calls: this one is finished by whoever started it
    mov rax, [proving+V.data]
    mov ecx, [proving+V.len]
.circle:
    dec ecx
    js .start
    cmp [rax+rcx*8], rbx
    je .done
    jmp .circle
.start:
    lea rdi, [proving]
    mov esi, 8
    call vec_slot
    mov [rax], rbx
    mov qword [rsp+V.data], 0
    mov qword [rsp+V.len], 0
    mov rdi, [rbx+Func.body]
    mov esi, [rbx+Func.nbody]
    lea rdx, [rsp]
    call callees_stmts
    xor r12d, r12d
.callees:
    cmp r12d, [rsp+V.len]
    jge .callees_done
    mov rax, [rsp+V.data]
    mov rdi, [rax+r12*8]
    call prove_ordered
    inc r12d
    jmp .callees
.callees_done:
    dec dword [proving+V.len]
    cmp byte [rbx+Func.prove_done], 0
    jne .done
    mov rdi, rbx
    call prove_func
.done:
    PLEAVE

; void prove_program(void)
;   rbx / r12 / r13 / r14 / r15: loop counters and pointers (see each part)
prove_program:
    PENTER 8
    cmp byte [opt_no_prove], 0
    jne .done
    ; functions that can be reached in ways the prover does not follow keep their own
    ; `requires` tests; a generator's body starts later than its call
    xor r12d, r12d
.funcs:
    cmp r12d, [all_funcs+V.len]
    jge .funcs_done
    mov rax, [all_funcs+V.data]
    mov rbx, [rax+r12*8]
    cmp byte [rbx+Func.has_overrides], 0
    jne .unknown
    cmp qword [rbx+Func.overridden], 0
    jne .unknown
    cmp rbx, [main_func]
    je .unknown
    cmp byte [rbx+Func.is_generator], 0
    je .funcs_next
.unknown:
    mov byte [rbx+Func.unknown_callers], 1
.funcs_next:
    inc r12d
    jmp .funcs
.funcs_done:
    ; methods that implement an interface are called through it
    xor r12d, r12d
.types:
    cmp r12d, [all_types+V.len]
    jge .types_done
    mov rax, [all_types+V.data]
    mov rbx, [rax+r12*8]              ; t
    mov eax, [rbx+Type.kind]
    cmp eax, TY_CLASS
    je .type_kind_ok
    cmp eax, TY_STRUCT
    jne .types_next
.type_kind_ok:
    mov r13, [rbx+Type.info]          ; ti
    test r13, r13
    je .types_next
    cmp dword [r13+TypeInfo.state], 2
    jne .types_next
    mov rdi, rbx
    call type_has_param
    test al, al
    jne .types_next
    xor r14d, r14d                    ; k over interfaces
.ifaces:
    cmp r14d, [r13+TypeInfo.nifaces]
    jge .types_next
    mov rax, [r13+TypeInfo.ifaces]
    mov rdi, [rax+r14*8]
    call type_info
    mov rbx, rax                      ; ii
    xor r15d, r15d                    ; m over its methods
.iface_methods:
    cmp r15d, [rbx+TypeInfo.nmethods]
    jge .ifaces_next
    imul rax, r15, Method_size
    add rax, [rbx+TypeInfo.methods]
    mov rdx, [rax+Method.name]
    xor ecx, ecx                      ; q over the type's methods
.own_methods:
    cmp ecx, [r13+TypeInfo.nmethods]
    jge .iface_methods_next
    imul rax, rcx, Method_size
    add rax, [r13+TypeInfo.methods]
    cmp [rax+Method.name], rdx
    jne .own_next
    mov rax, [rax+Method.impl]
    test rax, rax
    je .own_next
    mov byte [rax+Func.unknown_callers], 1
.own_next:
    inc ecx
    jmp .own_methods
.iface_methods_next:
    inc r15d
    jmp .iface_methods
.ifaces_next:
    inc r14d
    jmp .ifaces
.types_next:
    inc r12d
    jmp .types
.types_done:
    ; callees before callers
    xor r12d, r12d
.order:
    cmp r12d, [all_funcs+V.len]
    jge .order_done
    mov rax, [all_funcs+V.data]
    mov rdi, [rax+r12*8]
    call prove_ordered
    inc r12d
    jmp .order
.order_done:
    mov rdi, [init_func]
    test rdi, rdi
    je .needs
    call prove_func
.needs:
    ; a need that every caller could show proves the obligation it came from
    xor r12d, r12d                    ; i over reports
.rep:
    cmp r12d, [reports+V.len]
    jge .rep_done
    movsxd rbx, r12d
    shl rbx, 5
    add rbx, [reports+V.data]         ; r = &reports[i]
    mov rax, [rbx+FR.fn]
    cmp qword [rax+Func.needs], 0
    je .rep_next
    mov edi, [rbx+FR.nleft]
    inc edi
    call xalloc
    mov r13, rax                      ; gone
    xor r14d, r14d                    ; q
.need:
    mov rax, [rbx+FR.fn]
    mov rax, [rax+Func.needs]
    cmp r14d, [rax+V.len]
    jge .need_done
    imul r15, r14, Need_size
    add r15, [rax+V.data]             ; nd
    mov rax, [r15+Need.node]
    test rax, rax
    je .need_next                     ; passed on from a callee
    mov rdi, [rbx+FR.fn]
    mov esi, r14d
    xor edx, edx
    call need_holds
    test al, al
    je .need_failed
    mov rax, [r15+Need.node]
    mov byte [rax+CExpr.proved], 1
    inc dword [rbx+FR.proved]
    movsxd rax, dword [r15+Need.left_idx]
    mov byte [r13+rax], 1
    jmp .need_next
.need_failed:
    cmp byte [r15+Need.strict], 0
    je .need_next
    mov rdi, [r15+Need.loc]
    mov esi, [r15+Need.loc+8]
    lea rdx, [msg_need_strict]
    mov rcx, [r15+Need.detail]
    mov rax, [rbx+FR.fn]
    mov r8, [rax+Func.name]
    xor eax, eax
    call error_at
.need_next:
    inc r14d
    jmp .need
.need_done:
    ; drop the obligations proved after all from the list of those left
    xor ecx, ecx                      ; k
    xor edx, edx                      ; m
    mov rsi, [rbx+FR.left]
.squeeze:
    cmp ecx, [rbx+FR.nleft]
    jge .squeezed
    cmp byte [r13+rcx], 0
    jne .squeeze_next
    imul rax, rcx, Left_size
    imul rdi, rdx, Left_size
    movdqu xmm0, [rsi+rax]
    movdqu [rsi+rdi], xmm0
    mov r8, [rsi+rax+16]
    mov [rsi+rdi+16], r8
    inc edx
.squeeze_next:
    inc ecx
    jmp .squeeze
.squeezed:
    mov [rbx+FR.nleft], edx
.rep_next:
    inc r12d
    jmp .rep
.rep_done:
    ; the report lists functions in the order they were declared
    xor r12d, r12d
.ord:
    cmp r12d, [reports+V.len]
    jge .ord_done
    movsxd rbx, r12d
    shl rbx, 5
    add rbx, [reports+V.data]
    mov rdi, [rbx+FR.fn]
    mov eax, [all_funcs+V.len]
    cmp rdi, [init_func]
    je .ord_set
    call func_pos
.ord_set:
    mov [rbx+FR.order], eax
    inc r12d
    jmp .ord
.ord_done:
    mov rdi, [reports+V.data]
    movsxd rsi, dword [reports+V.len]
    mov edx, FR_size
    lea rcx, [report_cmp]
    call qsort
    ; a `requires` that every caller was shown to meet needs no test of its own
    xor r12d, r12d
.req:
    cmp r12d, [all_funcs+V.len]
    jge .req_done
    mov rax, [all_funcs+V.data]
    mov rbx, [rax+r12*8]
    cmp dword [rbx+Func.nreq], 0
    je .req_next
    cmp byte [rbx+Func.unknown_callers], 0
    jne .req_next
    cmp byte [rbx+Func.caller_unproved], 0
    jne .req_next
    xor ecx, ecx
.req_mark:
    cmp ecx, [rbx+Func.nreq]
    jge .req_next
    mov rax, [rbx+Func.req]
    mov rax, [rax+rcx*8]
    mov byte [rax+CStmt.proved], 1
    inc ecx
    jmp .req_mark
.req_next:
    inc r12d
    jmp .req
.req_done:
    cmp dword [error_count], 0
    je .done
    mov edi, 1
    call exit
.done:
    PLEAVE

; void prove_report(void)
;   Prints the proof report (`--explain`): per module and function, how many
;   obligations there are, how many were proved, and where the others are; then
;   the totals and the foreign code taken on trust.
;   r12d = module index / import index, r13 = module / import, r14d = report index,
;   rbx = report, r15 = function; frame: totals and a flag
RP_TOTAL  equ 0
RP_PROVED equ 4
RP_LTOT   equ 8
RP_LPROV  equ 12
RP_HEADER equ 16
RP_K      equ 20
RP_SIZE   equ 24
prove_report:
    PENTER RP_SIZE
    mov qword [rsp+RP_TOTAL], 0
    mov qword [rsp+RP_LTOT], 0
    xor r12d, r12d
.mods:
    cmp r12d, [modules+ModuleList.len]
    jge .mods_done
    mov rax, [modules+ModuleList.data]
    mov r13, [rax+r12*8]
    cmp byte [r13+Module.is_lib], 0
    jne .mods_next
    mov dword [rsp+RP_HEADER], 0
    xor r14d, r14d
.funcs:
    cmp r14d, [reports+V.len]
    jge .mods_next
    movsxd rbx, r14d
    shl rbx, 5
    add rbx, [reports+V.data]
    mov r15, [rbx+FR.fn]
    cmp [r15+Func.module], r13
    jne .funcs_next
    cmp r15, [init_func]
    je .funcs_next
    cmp dword [rbx+FR.total], 0
    je .funcs_next
    cmp dword [rsp+RP_HEADER], 0
    jne .named
    mov dword [rsp+RP_HEADER], 1
    STRLIT rdi, `%s\n`
    mov rsi, [r13+Module.path]
    xor eax, eax
    call printf
.named:
    ; the name: parallel task / lambda in its owner, Type.method, or the function
    cmp byte [r15+Func.is_task], 0
    je .not_task
    mov rdi, r15
    call owner_name
    STRLIT rdi, "parallel task in %s"
    mov rsi, rax
    jmp .fmt_name
.not_task:
    cmp byte [r15+Func.is_lambda], 0
    je .not_lambda
    mov rdi, r15
    call owner_name
    STRLIT rdi, "lambda in %s"
    mov rsi, rax
    jmp .fmt_name
.not_lambda:
    mov rax, [r15+Func.owner]
    test rax, rax
    je .plain_name
    mov rax, [rax+Type.decl]
    mov rsi, [rax+TypeDecl.name]
    mov rdx, [r15+Func.name]
    cmp byte [r15+Func.is_ctor], 0
    je .method_name
    STRLIT rdx, "(constructor)"
.method_name:
    STRLIT rdi, "%s.%s"
.fmt_name:
    xor eax, eax
    call xfmt
    mov rsi, rax
    jmp .print_line
.plain_name:
    mov rsi, [r15+Func.name]
.print_line:
    STRLIT rdi, "  %-24s %3d obligation%s %3d proved"
    mov edx, [rbx+FR.total]
    STRLIT rcx, " "
    cmp edx, 1
    je .one
    STRLIT rcx, "s"
.one:
    mov r8d, [rbx+FR.proved]
    xor eax, eax
    call printf
    cmp dword [rbx+FR.nleft], 0
    je .eol
    STRLIT rdi, "  %3d checked  "
    mov esi, [rbx+FR.nleft]
    xor eax, eax
    call printf
    mov dword [rsp+RP_K], 0
.left:
    mov ecx, [rsp+RP_K]
    cmp ecx, [rbx+FR.nleft]
    jge .left_done
    cmp ecx, 6
    jge .left_done
    STRLIT rsi, ""
    test ecx, ecx
    je .first
    STRLIT rsi, ", "
.first:
    imul rax, rcx, Left_size
    add rax, [rbx+FR.left]
    mov edx, [rax+Left.loc+Loc.line]
    mov rcx, [rax+Left.what]
    STRLIT rdi, "%sline %d: %s"
    xor eax, eax
    call printf
    inc dword [rsp+RP_K]
    jmp .left
.left_done:
    cmp dword [rbx+FR.nleft], 6
    jle .eol
    STRLIT rdi, ", ..."
    xor eax, eax
    call printf
.eol:
    STRLIT rdi, `\n`
    xor eax, eax
    call printf
.funcs_next:
    inc r14d
    jmp .funcs
.mods_next:
    inc r12d
    jmp .mods
.mods_done:
    ; the totals, apart for the standard library
    xor r14d, r14d
.sum:
    cmp r14d, [reports+V.len]
    jge .summed
    movsxd rbx, r14d
    shl rbx, 5
    add rbx, [reports+V.data]
    mov eax, [rbx+FR.total]
    mov ecx, [rbx+FR.proved]
    mov rdx, [rbx+FR.fn]
    mov rdx, [rdx+Func.module]
    test rdx, rdx
    je .sum_own
    cmp byte [rdx+Module.is_lib], 0
    je .sum_own
    add [rsp+RP_LTOT], eax
    add [rsp+RP_LPROV], ecx
    jmp .sum_next
.sum_own:
    add [rsp+RP_TOTAL], eax
    add [rsp+RP_PROVED], ecx
.sum_next:
    inc r14d
    jmp .sum
.summed:
    mov esi, [rsp+RP_LTOT]
    test esi, esi
    je .no_lib
    STRLIT rdi, `standard library used: %d obligations, %d proved, %d checked at run time\n`
    mov edx, [rsp+RP_LPROV]
    mov ecx, esi
    sub ecx, edx
    xor eax, eax
    call printf
.no_lib:
    cmp dword [foreign_imports+V.len], 0
    jne .foreign
    STRLIT rdi, `foreign code: none\n`
    xor eax, eax
    call printf
    jmp .total
.foreign:
    ; everything taken on trust is listed
    STRLIT rdi, `foreign code (trusted, not proved):\n`
    xor eax, eax
    call printf
    xor r12d, r12d
.imports:
    cmp r12d, [foreign_imports+V.len]
    jge .total
    mov rax, [foreign_imports+V.data]
    mov r13, [rax+r12*8]              ; im
    cmp dword [r13+ImportDecl.foreign], FOREIGN_PYTHON
    jne .c_import
    STRLIT rdi, "  line %d: Python module "
    mov esi, [r13+ImportDecl.loc+Loc.line]
    xor eax, eax
    call printf
    xor r14d, r14d
.py_path:
    cmp r14d, [r13+ImportDecl.npath]
    jge .py_done
    STRLIT rsi, ""
    test r14d, r14d
    je .py_first
    STRLIT rsi, "."
.py_first:
    mov rax, [r13+ImportDecl.path]
    mov rdx, [rax+r14*8]
    STRLIT rdi, "%s%s"
    xor eax, eax
    call printf
    inc r14d
    jmp .py_path
.py_done:
    STRLIT rdi, `: every value from it is tested when it is converted\n`
    xor eax, eax
    call printf
    jmp .imports_next
.c_import:
    xor r15d, r15d                    ; the `ensures` its functions are trusted with
    xor r14d, r14d
.ens:
    cmp r14d, [r13+ImportDecl.nffuncs]
    jge .ens_done
    mov rax, [r13+ImportDecl.ffuncs]
    mov rax, [rax+r14*8]
    add r15d, [rax+FuncDecl.nensures]
    inc r14d
    jmp .ens
.ens_done:
    STRLIT rdi, "  line %d: %s"
    mov esi, [r13+ImportDecl.loc+Loc.line]
    STRLIT rdx, "C"
    cmp dword [r13+ImportDecl.foreign], FOREIGN_C
    je .lang
    STRLIT rdx, "C++"
.lang:
    xor eax, eax
    call printf
    xor r14d, r14d
.headers:
    cmp r14d, [r13+ImportDecl.nheaders]
    jge .headers_done
    STRLIT rsi, ""
    test r14d, r14d
    je .h_first
    STRLIT rsi, ","
.h_first:
    mov rax, [r13+ImportDecl.headers]
    mov rdx, [rax+r14*8]
    STRLIT rdi, "%s %s"
    xor eax, eax
    call printf
    inc r14d
    jmp .headers
.headers_done:
    STRLIT rdi, `: %d function%s, %d type%s, %d trusted \`ensures\`\n`
    mov esi, [r13+ImportDecl.nffuncs]
    STRLIT rdx, ""
    cmp esi, 1
    je .f_one
    STRLIT rdx, "s"
.f_one:
    mov ecx, [r13+ImportDecl.nftypes]
    STRLIT r8, ""
    cmp ecx, 1
    je .t_one
    STRLIT r8, "s"
.t_one:
    mov r9d, r15d
    xor eax, eax
    call printf
.imports_next:
    inc r12d
    jmp .imports
.total:
    STRLIT rdi, `total: %d obligation%s, %d proved, %d checked at run time\n`
    mov esi, [rsp+RP_TOTAL]
    STRLIT rdx, ""
    cmp esi, 1
    je .tot_one
    STRLIT rdx, "s"
.tot_one:
    mov ecx, [rsp+RP_PROVED]
    mov r8d, esi
    sub r8d, ecx
    xor eax, eax
    call printf
    PLEAVE

section .note.GNU-stack noalloc noexec nowrite progbits
