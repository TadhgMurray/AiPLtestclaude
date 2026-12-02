; Macros and local layouts for check_pat.asm.

; FnCtx and Scope are not in layouts.inc (tools/gen_layouts.py skips structures that
; contain a VEC). These are their offsets in src/check.h; each is guarded so that a
; later regeneration of layouts.inc that does contain them wins.
%ifndef FnCtx.outer
%define FnCtx.outer 0
%define FnCtx.mod 16
%define FnCtx.scope 24
%define FnCtx.this_type 40
%define FnCtx.out 72
%define FnCtx.flow 80
%define FnCtx.narrows 160           ; VEC(Narrow): data at +0, len (int) at +8
%endif

; The pattern tests built by lower_pat (TPat in check_pat.c), same layout as the C one.
%define TPat.kind       0           ; TPKind
%define TPat.type       8           ; Type *   type of the value this pattern is matched against
%define TPat.loc        16          ; Loc
%define TPat.tag        28          ; int      TP_BOOL value, TP_ENUM case
%define TPat.var_len    32          ; bool     TP_LIST with `..`
%define TPat.prefix     36          ; int      TP_LIST: sub-patterns before `..`
%define TPat.lo         40          ; int64    TP_NUM: [lo, hi)
%define TPat.hi         48
%define TPat.str        56          ; const char *   TP_STR
%define TPat.slen       64          ; int
%define TPat.cls        72          ; Type *   TP_CLASS
%define TPat.subs       80          ; TPat **
%define TPat.nsubs      88          ; int
%define TPat.names      96          ; const char *names[4]
%define TPat.nnames     128         ; int
%define TPat.rest_name  136         ; const char *
%define TPat.failed     144         ; bool
%define TPat_size       152

%define TP_WILD   0
%define TP_BOOL   1
%define TP_ENUM   2
%define TP_NONE   3
%define TP_SOME   4
%define TP_TUPLE  5
%define TP_STRUCT 6
%define TP_LIST   7
%define TP_NUM    8
%define TP_STR    9
%define TP_CLASS  10

; Bind { const char *name; CExpr *value; Type *type; Loc loc; }
%define Bind.name   0
%define Bind.value  8
%define Bind.type   16
%define Bind.loc    24
%define Bind_size   40

; Ctor, a constructor tried for a column of the pattern matrix.
%define Ctor.kind       0           ; CtorKind
%define Ctor.type       8           ; Type *   type of the matched value
%define Ctor.tag        16          ; int      bool, enum case, list length
%define Ctor.at_least   20          ; bool     CK_LIST: this length or more
%define Ctor.lo         24          ; int64    CK_NUM
%define Ctor.hi         32
%define Ctor.str        40          ; const char *
%define Ctor.slen       48          ; int
%define Ctor.cls        56          ; Type *
%define Ctor.arity      64          ; int
%define Ctor_size       72

%define CK_BOOL   0
%define CK_ENUM   1
%define CK_NONE   2
%define CK_SOME   3
%define CK_TUPLE  4
%define CK_STRUCT 5
%define CK_LIST   6
%define CK_NUM    7
%define CK_STR    8
%define CK_CLASS  9

; Matrix { TPat ***rows; int nrows; int ncols; }   (16 bytes: returned in rax:rdx)
%define Matrix.rows  0
%define Matrix.nrows 8
%define Matrix.ncols 12
%define Matrix_size  16

; VEC(T) { T *data; int len; int cap; }
%define Vec_data 0
%define Vec_len  8
%define Vec_cap  12

%define INT64_MAX_ 0x7fffffffffffffff

; LOC_TO_RDI_RSI addr: pass the Loc at addr as the first argument (rdi, esi).
%macro LOC_TO_RDI_RSI 1
    mov rdi, [%1]
    mov esi, [%1+8]
%endmacro
; ... as the second argument (rsi, edx)
%macro LOC_TO_RSI_RDX 1
    mov rsi, [%1]
    mov edx, [%1+8]
%endmacro
; ... as the third argument (rdx, ecx)
%macro LOC_TO_RDX_RCX 1
    mov rdx, [%1]
    mov ecx, [%1+8]
%endmacro
; ... as the fourth argument (rcx, r8d)
%macro LOC_TO_RCX_R8 1
    mov rcx, [%1]
    mov r8d, [%1+8]
%endmacro
; ... as the fifth argument (r8, r9d)
%macro LOC_TO_R8_R9 1
    mov r8, [%1]
    mov r9d, [%1+8]
%endmacro

; ERROR_AT loc_addr, fmt: error_at(*loc_addr, fmt, rcx, r8, r9, ...) with the variadic
; arguments already in place.
%macro ERROR_AT 2
    mov rdi, [%1]
    mov esi, [%1+8]
    lea rdx, [%2]
    xor eax, eax
    call error_at
%endmacro

; SKIP_IF_PLAIN_WILD reg, label: jump to label when the pattern test in reg is a wildcard
; that gives no name to anything (nothing to test and nothing to bind).
%macro SKIP_IF_PLAIN_WILD 2
    cmp dword [%1+TPat.kind], TP_WILD
    jne %%keep
    cmp dword [%1+TPat.nnames], 0
    je %2
%%keep:
%endmacro
