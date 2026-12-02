; Macros and layouts used by asm/check_par.asm only.
;
; Conventions in check_par.asm:
;   - System V AMD64 everywhere, also between its own functions.
;   - A function that calls anything starts with FENTER n / ends with FLEAVE: it saves
;     rbp and the five callee-saved registers, reserves at least n bytes of locals at
;     [rsp], and leaves rsp 16-byte aligned for calls. Functions with many locals name
;     them with LOCAL (see below) and address them as [rbp + name].
;   - A Loc travels in two registers (first eight bytes, then the last four) and sits in
;     memory as 12 bytes; LOCLD loads one.

; ---------------------------------------------------------------- FnCtx and Scope
; The checker's context structure (check.h) holds VEC members, which the generator of
; layouts.inc does not cover, so the offsets used here are written out. (The guard keeps
; layouts.inc's own values should it ever contain them.)
%ifndef FnCtx_size
%define FnCtx_size          320
%define FnCtx.outer         0
%define FnCtx.fn            8
%define FnCtx.mod           16
%define FnCtx.scope         24
%define FnCtx.out           72
%define FnCtx.flow          80
%define FnCtx.loop_depth    176
%define FnCtx.in_ctor       181
%define FnCtx.in_global_init 183
%define FnCtx.cap_outer     192         ; VEC(CVar *)
%define FnCtx.cap_inner     208         ; VEC(CVar *)
%define FnCtx.cap_init      224         ; VEC(CExpr *)
%define FnCtx.is_task       252
%define FnCtx.task_loop_depth 256
%define FnCtx.lock_depth    260
%define FnCtx.ret_type      56
%define Scope.vars          8
%endif

; VEC(T) from util.h: { T *data; int len; int cap; }
%define VEC_data    0
%define VEC_len     8
%define VEC_cap     12
%define VEC_size    16

; ---------------------------------------------------------------- structures private to check_par.c
; Region: the tasks one parallel loop or block starts
;   { Func **tasks; int ntasks; CExpr **closures; CVar *dvars[4]; int ndvars;
;     CStmt *prep; Loc loc; bool is_loop; }
%define Region_size     88
%define Region.tasks    0
%define Region.ntasks   8
%define Region.closures 16
%define Region.dvars    24
%define Region.ndvars   56
%define Region.prep     64
%define Region.loc      72
%define Region.is_loop  84

; TaskB: a task being built
;   { Func *f; FnCtx tc; StmtVec body; CVar *lo, *hi, *chunk; }
%define TaskB_size      368
%define TaskB.f         0
%define TaskB.tc        8
%define TaskB.body      328
%define TaskB.lo        344
%define TaskB.hi        352
%define TaskB.chunk     360

; Red: one `reduce` variable
;   { int op; CExpr *place; Type *t; CVar *accs; CVar *mine; Loc loc; }
%define Red_size        56
%define Red.op          0
%define Red.place       8
%define Red.t           16
%define Red.accs        24
%define Red.mine        32
%define Red.loc         40

; Edge: a call that passes effects on
;   { Func *from, *to; int kind; const char *name; Type *ftype; Loc loc; }
%define Edge_size       56
%define Edge.from       0
%define Edge.to         8
%define Edge.kind       16
%define Edge.name       24
%define Edge.ftype      32
%define Edge.loc        40

; Access: how a task uses an outer variable
;   { CVar *outer, *inner; int task; int kind; CExpr *steps[24]; int nsteps;
;     int nstatic; CVar *own; CExpr *width; Loc loc; }
%define Access_size     256
%define Access.outer    0
%define Access.inner    8
%define Access.task     16
%define Access.kind     20
%define Access.steps    24
%define Access.nsteps   216
%define Access.nstatic  220
%define Access.own      224
%define Access.width    232
%define Access.loc      240
%define MAXSTEPS        24

; Cond: a contract condition to test later
;   { CExpr *c; const char *what; }
%define Cond_size       16
%define Cond.c          0
%define Cond.what       8

; ---------------------------------------------------------------- functions and frames
; FUNC name: the label of a function of this file. Nothing here is exported, except by
; the `global` line at the top of check_par.asm.
%macro FUNC 1
%ifdef DEV
global %1
%endif
%1:
%endmacro

; FENTER n: standard prologue. Saves rbp and all five callee-saved registers and reserves
; at least n bytes of locals at [rsp], keeping rsp 16-byte aligned for calls.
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

; Named frame locals. FRAME_BEGIN, then LOCAL name, size (size a multiple of 8) for each
; local, then FENTER_FRAME. A local is addressed as [rbp + name]; it is an ordinary
; constant, so the same name can be given another place in the next function.
%macro FRAME_BEGIN 1                    ; FRAME_BEGIN prefix: names of the locals start with prefix_
%assign FR_off 40                       ; the saved registers lie above
%define LOCV %1 %+ _loc                 ; the local that holds the Loc (see VLOC)
%endmacro
%macro LOCAL 2
%assign FR_off FR_off + %2
%assign %1 -FR_off
%endmacro
%macro FENTER_FRAME 0
    FENTER (FR_off - 40)
%endmacro

; ---------------------------------------------------------------- strings, locations
; STR reg, "text": reg = address of a NUL-terminated copy of "text" in .rodata
%macro STR 2
    [section .rodata]
    %%s: db %2, 0
    __SECT__
    lea %1, [%%s]
%endmacro

; LOCLD r64, r32, mem: load the Loc stored at the address `mem` (an expression such as
; rbx+CExpr.loc) into a register pair, the way a Loc is passed.
%macro LOCLD 3
    mov %1, [%3]
    mov %2, [%3+8]
%endmacro

; LOCST mem, r64, r32: store a Loc passed in a register pair at the address `mem`.
%macro LOCST 3
    mov [%1], %2
    mov [%1+8], %3
%endmacro

; JCALL reg, target: jump to target if reg holds one of the four call kinds
%macro JCALL 2
    cmp %1, CE_CALL
    je %2
    cmp %1, CE_CALL_VIRT
    je %2
    cmp %1, CE_CALL_IFACE
    je %2
    cmp %1, CE_CALL_CLOSURE
    je %2
%endmacro

; VLOC r64, r32: load the frame local `prefix_loc` (a Loc the function keeps in its frame)
; into a register pair, the way a Loc is passed.
%macro VLOC 2
    mov %1, [rbp + LOCV]
    mov %2, [rbp + LOCV + 8]
%endmacro
