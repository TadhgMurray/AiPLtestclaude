; Macros and private structure layouts used by asm/x64_gen.asm only.
;
; Conventions (see the head of x64_gen.asm for the whole list):
;   - GENTER n / GLEAVE: every non-leaf function saves rbp, rbx, r12-r15 and keeps
;     rsp 16-byte aligned. [rsp+0 .. rsp+31] is kept free: it is where a Mem argument
;     (passed in memory by the System V rules) is built for the encoder. The
;     function's own locals start at [rsp+LOC].
;   - Emitting an instruction: the register-only encoder functions are called with
;     their arguments in edi, esi, edx, ecx (macro E); the ones that take a Mem go
;     through the helpers callmb / callm (macros X*_B, X*_P).

; ---------------------------------------------------------------- frames

%define LOC 32                      ; first byte of a function's own locals

; GENTER n: prologue; n bytes of locals from [rsp+LOC], rsp stays 16-byte aligned.
%macro GENTER 1
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, ((%1 + LOC + 8 + 15) & ~15) - 8
%endmacro

; GLEAVE: the matching epilogue, including the `ret`.
%macro GLEAVE 0
    lea rsp, [rbp - 40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
%endmacro

; ---------------------------------------------------------------- calling the encoder

; E fn, a1 .. a4: fn(a1, ..., a4) with 32-bit integer arguments in edi, esi, edx, ecx
; (loaded in that order: a later argument must not be one of the earlier registers).
%macro E 1-5
%if %0 > 1
    mov edi, %2
%endif
%if %0 > 2
    mov esi, %3
%endif
%if %0 > 3
    mov edx, %4
%endif
%if %0 > 4
    mov ecx, %5
%endif
    call %1
%endmacro

; MOVRI d, v: x_mov_ri(d, v) with v a 64-bit register or immediate
%macro MOVRI 2
    mov edi, %1
    mov rsi, %2
    call x_mov_ri
%endmacro

; ALURI op, d, v: x_alu_ri(op, d, v) with v a 64-bit register or immediate
%macro ALURI 3
    mov edi, %1
    mov esi, %2
    mov rdx, %3
    call x_alu_ri
%endmacro

; The encoder functions that take a Mem. *_B builds the operand as mb(base, disp);
; *_P takes the address of a Mem that is already built (any addressing form that
; `lea` accepts). Both clobber r10, r11 (and everything a call clobbers).
%macro MB_ARGS 2
    mov r10d, %1
    mov r11d, %2
%endmacro

; x_load(d, mb(base, disp), size, sign)
%macro XLOAD_B 5
    MB_ARGS %2, %3
    mov edi, %1
    mov esi, %4
    mov edx, %5
    lea rax, [rel x_load]
    call callmb
%endmacro
%macro XLOAD_P 4
    lea r11, [%2]
    mov edi, %1
    mov esi, %3
    mov edx, %4
    lea rax, [rel x_load]
    call callm
%endmacro

; x_store(mb(base, disp), s, size)
%macro XSTORE_B 4
    MB_ARGS %1, %2
    mov edi, %3
    mov esi, %4
    lea rax, [rel x_store]
    call callmb
%endmacro
%macro XSTORE_P 3
    lea r11, [%1]
    mov edi, %2
    mov esi, %3
    lea rax, [rel x_store]
    call callm
%endmacro

; x_movf_rm(x, mb(base, disp), f32)
%macro XMOVFRM_B 4
    MB_ARGS %2, %3
    mov edi, %1
    mov esi, %4
    lea rax, [rel x_movf_rm]
    call callmb
%endmacro
%macro XMOVFRM_P 3
    lea r11, [%2]
    mov edi, %1
    mov esi, %3
    lea rax, [rel x_movf_rm]
    call callm
%endmacro

; x_movf_mr(mb(base, disp), x, f32)
%macro XMOVFMR_B 4
    MB_ARGS %1, %2
    mov edi, %3
    mov esi, %4
    lea rax, [rel x_movf_mr]
    call callmb
%endmacro
%macro XMOVFMR_P 3
    lea r11, [%1]
    mov edi, %2
    mov esi, %3
    lea rax, [rel x_movf_mr]
    call callm
%endmacro

; x_mov_mi(mb(base, disp), v, size)
%macro XMOVMI_B 4
    MB_ARGS %1, %2
    mov edi, %3
    mov esi, %4
    lea rax, [rel x_mov_mi]
    call callmb
%endmacro
%macro XMOVMI_P 3
    lea r11, [%1]
    mov edi, %2
    mov esi, %3
    lea rax, [rel x_mov_mi]
    call callm
%endmacro

; x_lea(d, mb(base, disp))
%macro XLEA_B 3
    MB_ARGS %2, %3
    mov edi, %1
    lea rax, [rel x_lea]
    call callmb
%endmacro
%macro XLEA_P 2
    lea r11, [%2]
    mov edi, %1
    lea rax, [rel x_lea]
    call callm
%endmacro

; x_alu_rm(op, d, mb(base, disp))
%macro XALURM_B 4
    MB_ARGS %3, %4
    mov edi, %1
    mov esi, %2
    lea rax, [rel x_alu_rm]
    call callmb
%endmacro
%macro XALURM_P 3
    lea r11, [%3]
    mov edi, %1
    mov esi, %2
    lea rax, [rel x_alu_rm]
    call callm
%endmacro

; x_alu_mi(op, mb(base, disp), v)
%macro XALUMI_B 4
    MB_ARGS %2, %3
    mov edi, %1
    mov esi, %4
    lea rax, [rel x_alu_mi]
    call callmb
%endmacro

; x_inc_m(mb(base, disp))
%macro XINC_B 2
    MB_ARGS %1, %2
    lea rax, [rel x_inc_m]
    call callmb
%endmacro

; x_fop_m(op, d, *m, f32)
%macro XFOPM_P 4
    lea r11, [%3]
    mov edi, %1
    mov esi, %2
    mov edx, %4
    lea rax, [rel x_fop_m]
    call callm
%endmacro

; ---------------------------------------------------------------- labels and the run time

; NEWLABEL: eax = new_label()
%macro NEWLABEL 0
    call new_label
%endmacro

; BIND l: bind_label(l)
%macro BIND 1
    mov edi, %1
    call bind_label
%endmacro

; STR reg, "text": reg = address of a NUL-terminated copy of "text" in .rodata
%macro STR 2
    [section .rodata]
    %%s: db %2, 0
    __SECT__
    lea %1, [rel %%s]
%endmacro

; RT "name": eax = rt("name"), the label of a run-time function
%macro RT 1
    STR rdi, %1
    call rt
%endmacro

; XCALL_RT "name": xcall(rt("name"))
%macro XCALL_RT 1
    RT %1
    mov edi, eax
    call xcall
%endmacro

; X_CALL_RT "name": x_call(rt("name")) (no saving of float registers)
%macro X_CALL_RT 1
    RT %1
    mov edi, eax
    call x_call
%endmacro

; ---------------------------------------------------------------- locations of values (VL)
; typedef struct { LK k; int64_t imm; int off; int32_t disp; int label; int reg; } VL;
; (private to x64_gen.c; laid out as the C compiler lays it out)
%define VL.k        0
%define VL.imm      8
%define VL.off      16
%define VL.disp     20
%define VL.label    24
%define VL.reg      28
%define VL_size     32

; LK: what a VL describes
%define L_NONE  0
%define L_IMM   1
%define L_ADDR  2
%define L_FRAME 3
%define L_IND   4
%define L_ABS   5
%define L_REG   6
%define L_XREG  7
%define L_RMEM  8

; VLSET p, k, off, disp, label, reg: *p = { k, 0, off, disp, label, reg } (imm = 0).
; The operands are 32-bit registers or immediates.
%macro VLSET 6
    mov dword [%1 + VL.k], %2
    mov qword [%1 + VL.imm], 0
    mov dword [%1 + VL.off], %3
    mov dword [%1 + VL.disp], %4
    mov dword [%1 + VL.label], %5
    mov dword [%1 + VL.reg], %6
%endmacro
; *p = lframe(off) / lind(off, disp) / labs_(label, disp) / laddr(label) / lreg(r) / lxreg(x)
%macro LFRAME 2
    VLSET %1, L_FRAME, %2, 0, -1, 0
%endmacro
%macro LIND 3
    VLSET %1, L_IND, %2, %3, -1, 0
%endmacro
%macro LABS 3
    VLSET %1, L_ABS, 0, %3, %2, 0
%endmacro
%macro LADDR 2
    VLSET %1, L_ADDR, 0, 0, %2, 0
%endmacro
%macro LREG 2
    VLSET %1, L_REG, 0, 0, -1, %2
%endmacro
%macro LXREG 2
    VLSET %1, L_XREG, 0, 0, -1, %2
%endmacro
; LIMM p, v: *p = limm(v), v a 64-bit register or a 32-bit immediate
%macro LIMM 2
    VLSET %1, L_IMM, 0, 0, -1, 0
    mov qword [%1 + VL.imm], %2
%endmacro
; VLZERO p: *p = (VL){ 0 }
%macro VLZERO 1
    mov qword [%1], 0
    mov qword [%1 + 8], 0
    mov qword [%1 + 16], 0
    mov qword [%1 + 24], 0
%endmacro
; VLCOPY dst, src: *dst = *src (clobbers r11)
%macro VLCOPY 2
    mov r11, [%2]
    mov [%1], r11
    mov r11, [%2 + 8]
    mov [%1 + 8], r11
    mov r11, [%2 + 16]
    mov [%1 + 16], r11
    mov r11, [%2 + 24]
    mov [%1 + 24], r11
%endmacro

; ---------------------------------------------------------------- private structures of x64_gen.c

; VEC(T) from util.h: { T *data; int len; int cap; }
%define Vec.data    0
%define Vec.len     8
%define Vec.cap     12
%define Vec_size    16

; typedef struct { int file, line, col; } LocKey;
%define LocKey.file 0
%define LocKey.line 4
%define LocKey.col  8
%define LocKey_size 12

; typedef struct { int label, kind, loc, a; int64_t b; } Stub;
%define Stub.label  0
%define Stub.kind   4
%define Stub.loc    8
%define Stub.a      12
%define Stub.b      16
%define Stub_size   24
%define ST_OVERFLOW  0
%define ST_DIV       1
%define ST_SHIFT     2
%define ST_INDEX     3
%define ST_INDEX_END 4
%define ST_FIT       5

; typedef struct { VL loc; Type *t; } RV;   (a value to release)
%define RV.loc      0
%define RV.t        32
%define RV_size     40

; typedef struct Sc { struct Sc *parent; VEC(RV) vars; int kind; int brk, cont; } Sc;
%define Sc.parent   0
%define Sc.vars     8
%define Sc.kind     24
%define Sc.brk      28
%define Sc.cont     32
%define Sc_size     40

; typedef struct { int cls; VL src; bool addr; Type *t; } Arg;   (one argument of a call)
%define Arg.cls     0
%define Arg.src     8
%define Arg.addr    40
%define Arg.t       48
%define Arg_size    56

; typedef struct { int kind; CExpr *arg; VL t; Type *type; } After;
%define After.kind  0
%define After.arg   8
%define After.t     16
%define After.type  48
%define After_size  56
%define AF_WRITEBACK 0
%define AF_RELEASE   1
%define AF_UNIQUE    2

; typedef struct { int kind; Func *f; int label; int rec; } Pending;
%define Pending.kind  0
%define Pending.f     8
%define Pending.label 16
%define Pending.rec   20
%define Pending_size  24

; typedef struct { int size; int *off; int clo; int rec; int drop; } CloInfo;
%define CloInfo.size 0
%define CloInfo.off  8
%define CloInfo.clo  16
%define CloInfo.rec  20
%define CloInfo.drop 24
%define CloInfo_size 32

; typedef struct { int label; VEC(RV) live; } YieldPt;
%define YieldPt.label 0
%define YieldPt.live  8
%define YieldPt_size  24

; typedef struct { CVar *v; double w; bool bad; } Cand;   (register candidates)
%define Cand.v      0
%define Cand.w      8
%define Cand.bad    16
%define Cand_size   24

; typedef struct { int cls; CVar *v; int what; } InArg;
%define InArg.cls   0
%define InArg.v     8
%define InArg.what  16
%define InArg_size  24
%define IN_PARAM 0
%define IN_SRET  1
%define IN_SELF  2
%define IN_THIS  3

; typedef struct { int label; const char *name; } MapEnt;
%define MapEnt.label 0
%define MapEnt.name  8
%define MapEnt_size  16

; flags of the plain-call intrinsics
%define XF_LOC          1
%define XF_TD_ELEM0     2
%define XF_TD_RET_ELEM  4
%define XF_TD_BYTE      8
%define XF_TD_STRING    16
%define XF_ONE          32
%define XF_ZERO         64
%define XF_MAP0         128
