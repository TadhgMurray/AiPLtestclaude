; emit_c.asm: the code generator that turns the checked program into one C file
; (replaces src/emit_c.c; declarations in src/core.h and src/x64.h).
;
; Global symbols:
;     char *emit_c_program(void);
;     void find_unique_locals(Func *f);      also used by the native code generator
;     bool uq_is_fresh(CExpr *e);            likewise
; and emit_c_program sets foreign_cpp_source (defined with the checker).
;
; Ownership rule used throughout: evaluating an expression gives an *owned* value
; (the caller must release it or hand it on). Function arguments are handed to the
; callee, which releases its parameters when it returns. Run-time library functions
; only borrow what they are given.
;
; Order of evaluation. The output must be the same, byte for byte, as that of the C
; version built with GCC, which works out the arguments of a call from the last to
; the first. Many of those arguments have effects that show in the output: they
; number temporaries (tmpn), register types whose helpers are generated later (need,
; through ctype, td, hname, ...), or write lines. So wherever the C passes several
; such arguments to one call, this file works them out from right to left too.
;
; Conventions: see emit_c_macros.inc (FRAME/UNFRAME frames with rbp-relative locals
; named by local labels, INVOKE/XFMT/SBPF/LINE for calls).

%include "layouts.inc"
%include "macros.inc"
%include "emit_c_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xstrndup, xfmt, sb_putc, sb_puts, sb_putn, sb_printf, sb_str, src_path
extern type_info, type_is_boxed_enum, type_opt_is_pointer, type_is_managed, type_is_number
extern type_is_int, type_is_float, type_is_signed, type_bits, type_str
extern t_void, t_bool, t_int, t_float, t_char, t_string, t_byte, t_f32
extern opt_checked, opt_leak_check, program_uses_threads, program_uses_python, program_uses_weak
extern all_funcs, all_globals, main_func, init_func, foreign_imports, foreign_cpp_source
extern vsnprintf, malloc, free, memcmp, strcmp, strncmp, strlen, strtol

global emit_c_program, find_unique_locals, uq_is_fresh

; ------------------------------------------------------------------ file-local layouts
; struct Lit { const char *s; int len; int id; }: a text literal already written out
%define Lit.s       0
%define Lit.len     8
%define Lit.id      12
%define Lit_size    16

; struct EVar { const char *cname; Type *type; }: something to release at scope exit
; (type NULL: cname is code to run as it is, such as giving a lock back)
%define EVar.cname  0
%define EVar.type   8
%define EVar_size   16

; struct EScope { EScope *parent; VEC(EVar) vars; int kind; int loop_id; }
; kind: 0 block, 1 loop body, 2 function
%define EScope.parent   0
%define EScope.vars     8
%define EScope.kind     24
%define EScope.loop_id  28
%define EScope_size     32

; struct Seq { SB pre, post; VEC(EVar) owned; }: statements to run before and after a
; value; owned lists the temporaries of pre that post releases, so that they can be
; released too if a later operand leaves early (`try`)
%define Seq.pre     0
%define Seq.post    SB_size
%define Seq.owned   (2 * SB_size)
%define Seq_size    (2 * SB_size + VEC_SIZE)

; struct UqDep { CVar *outer, *inner; }
%define UqDep.outer 0
%define UqDep.inner 8
%define UqDep_size  16

section .bss
align 8
s_fwd:          resb SB_size        ; typedef struct Tn Tn;
s_defs:         resb SB_size        ; struct definitions
s_protos:       resb SB_size        ; helper prototypes
s_lits:         resb SB_size        ; text literals
s_statics:      resb SB_size        ; closures, thunks, generator frames
s_helpers:      resb SB_size        ; per-type helper functions
s_fprotos:      resb SB_size        ; function prototypes
s_funcs:        resb SB_size        ; function bodies
s_leaks:        resb SB_size        ; --leak-check: the table of counted classes
s_cpp:          resb SB_size        ; the C++ wrapper file's functions
gen_drop:       resb SB_size        ; generator: the cases of its drop function
o:              resq 1              ; SB *o: where statements currently go
fn:             resq 1              ; Func *fn: the function being written
scope:          resq 1              ; EScope *scope
tmp_counter:    resd 1
loop_counter:   resd 1
gen_nyields:    resd 1
                resd 1
locs:           resb VEC_SIZE       ; VEC(Loc)
lits:           resb VEC_SIZE       ; VEC(Lit)
needed:         resb VEC_SIZE       ; TypeVec: types whose helpers must be written
thunks:         resb VEC_SIZE       ; FuncVec
cpp_types:      resb VEC_SIZE       ; VEC(TypeDecl *)
uq_cands:       resb VEC_SIZE       ; VarVec
uq_bad:         resb VEC_SIZE       ; VarVec
uq_written:     resb VEC_SIZE       ; VarVec
uq_deps:        resb VEC_SIZE       ; VEC(UqDep)

section .rodata
s_empty:        db 0
s_true:         db "true", 0
s_false:        db "false", 0
s_null:         db "NULL", 0
s_zero:         db "0", 0
s_brace0:       db "{0}", 0
s_int64:        db "int64_t", 0
s_void:         db "void", 0
s_ret:          db "ret", 0
s_rel:          db "rel", 0
s_eq:           db "eq", 0
s_hash:         db "hash", 0
s_show:         db "show", 0
s_cmp:          db "cmp", 0
s_comma:        db ", ", 0

section .text

; ======================================================================== basics

; void *vslot(void *vec, int size)
;   Grows a VEC(T) with sizeof(T) == size by one element, as vec_push does (capacity
;   8, then doubling, through xgrow) and returns the address of the new element.
;   rbx = vec, r12 = size, r13d = new capacity
vslot:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    movsxd r12, esi
    mov eax, [rbx + VEC_LEN]
    cmp eax, [rbx + VEC_CAP]
    jne .room
    mov r13d, [rbx + VEC_CAP]
    add r13d, r13d
    jnz .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx + VEC_DATA]
    movsxd rsi, dword [rbx + VEC_CAP]
    imul rsi, r12
    movsxd rdx, r13d
    imul rdx, r12
    call xgrow
    mov [rbx + VEC_DATA], rax
    mov [rbx + VEC_CAP], r13d
.room:
    movsxd rax, dword [rbx + VEC_LEN]
    imul rax, r12
    add rax, [rbx + VEC_DATA]
    inc dword [rbx + VEC_LEN]
    pop r13
    pop r12
    pop rbx
    ret

; void vpush8(void *vec, void *x): vec_push for a vector of pointers. rdi = vec, rsi = x
vpush8:
    push rbx
    mov rbx, rsi
    mov esi, 8
    call vslot
    mov [rax], rbx
    pop rbx
    ret

; static char *tmpn(void): the name of a fresh temporary, "e<n>"
tmpn:
    sub rsp, 8
    inc dword [tmp_counter]
    mov esi, [tmp_counter]
    lea rdi, [fmt_tmpn]
    xor eax, eax
    call xfmt
    add rsp, 8
    ret

section .rodata
fmt_tmpn:   db "e%d", 0
section .text

; static void line(const char *fmt, ...)
;   Formats into a buffer of its own, then appends it and a newline to *o.
;   [rbp+VA_LOCAL1] = fmt, [rbp+VA_LOCAL2] = n, [rbp-248] = buf
line:
    VA_SAVE 1
    VA_COPY
    mov [rbp + VA_LOCAL1], rdi
    mov rdx, rdi                      ; n = vsnprintf(NULL, 0, fmt, ap)
    xor edi, edi
    xor esi, esi
    lea rcx, [rbp + VA_AP]
    call vsnprintf
    movsxd rax, eax
    mov [rbp + VA_LOCAL2], rax
    lea rdi, [rax + 1]                ; buf = malloc(n + 1)
    call malloc
    mov [rbp - 248], rax
    mov rdi, rax                      ; vsnprintf(buf, n + 1, fmt, ap2)
    mov rsi, [rbp + VA_LOCAL2]
    inc rsi
    mov rdx, [rbp + VA_LOCAL1]
    lea rcx, [rbp + VA_AP2]
    call vsnprintf
    mov rdi, [o]                      ; sb_putn(o, buf, n)
    mov rsi, [rbp - 248]
    mov rdx, [rbp + VA_LOCAL2]
    call sb_putn
    mov rdi, [o]                      ; sb_putc(o, '\n')
    mov esi, 10
    call sb_putc
    mov rdi, [rbp - 248]
    call free
    leave
    ret

; ======================================================================== locations and text literals

; static int locid(Loc l)          rdi = file | line << 32, esi = col
;   The index of the location in the table written at the end, looking back over
;   the last eight entries for the same one before adding it.
;   eax = i, r8d = lowest index looked at, r9 = locs.data, r10 = i * 12
locid:
    mov ecx, [locs + VEC_LEN]
    lea eax, [rcx - 1]
    lea r8d, [rcx - 8]
    mov r9, [locs + VEC_DATA]
.look:
    test eax, eax
    js .add
    cmp eax, r8d
    jl .add
    movsxd r10, eax
    imul r10, r10, Loc_size
    cmp [r9 + r10 + Loc.file], rdi    ; file and line together
    jne .next
    cmp [r9 + r10 + Loc.col], esi
    je .found
.next:
    dec eax
    jmp .look
.found:
    ret
.add:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
    lea rdi, [locs]
    mov esi, Loc_size
    call vslot
    mov [rax + Loc.file], rbx
    mov [rax + Loc.col], r12d
    mov eax, [locs + VEC_LEN]
    dec eax
    add rsp, 8
    pop r12
    pop rbx
    ret

; LOCID mem: eax = locid(the Loc stored at mem)
%macro LOCID 1
    mov rdi, [%1]
    mov esi, [%1 + 8]
    call locid
%endmacro

; static char *c_escape(const char *s, int len)
;   The bytes as the inside of a C string literal: printable ones as they are, the
;   rest (and " \ ?) as three-digit octal escapes.
;   rbx = s, r12d = len, r13d = i, [rbp+.b] = SB b
c_escape:
    FRAME 24
.b equ -64
    mov rbx, rdi
    mov r12d, esi
    SB_ZERO .b
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    movzx esi, byte [rbx + r13]
    cmp esi, 32
    jb .esc
    cmp esi, 127
    jae .esc
    cmp esi, '"'
    je .esc
    cmp esi, '\'
    je .esc
    cmp esi, '?'
    je .esc
    lea rdi, [rbp + .b]
    call sb_putc
    jmp .next
.esc:
    lea rdi, [rbp + .b]
    SBPF rdi, `\\%03o`, rsi
.next:
    inc r13d
    jmp .loop
.done:
    mov rdi, [rbp + .b + SB.data]
    test rdi, rdi
    jnz .have
    lea rdi, [s_empty]
.have:
    mov rsi, [rbp + .b + SB.len]
    call xstrndup
    UNFRAME

; static char *strlit(const char *s, int len)
;   The C expression for a text literal; each distinct text is written once to s_lits.
;   rbx = s, r12d = len, r13d = i, r14 = &lits.data[i], r15 = the new Lit's id
strlit:
    FRAME 8
    mov rbx, rdi
    mov r12d, esi
    test esi, esi
    jnz .search
    lea rax, [s_cs_empty_str]
    UNFRAME
.search:
    xor r13d, r13d
.loop:
    cmp r13d, [lits + VEC_LEN]
    jge .add
    movsxd r14, r13d
    shl r14, 4                        ; * Lit_size
    add r14, [lits + VEC_DATA]
    cmp [r14 + Lit.len], r12d
    jne .next
    mov rdi, [r14 + Lit.s]
    mov rsi, rbx
    movsxd rdx, r12d
    call memcmp
    test eax, eax
    jnz .next
    mov eax, [r14 + Lit.id]
    XFMT "((cs_str *)&s%d)", rax
    UNFRAME
.next:
    inc r13d
    jmp .loop
.add:
    mov r15d, [lits + VEC_LEN]
    lea rdi, [lits]
    mov esi, Lit_size
    call vslot
    mov [rax + Lit.s], rbx
    mov [rax + Lit.len], r12d
    mov [rax + Lit.id], r15d
    mov rdi, rbx
    mov esi, r12d
    call c_escape
    SBPF s_lits, `CS_STRLIT(s%d, %d, \"%s\");\n`, r15, r12, rax
    XFMT "((cs_str *)&s%d)", r15
    UNFRAME

section .rodata
s_cs_empty_str: db "cs_empty_str", 0
section .text

; ======================================================================== types

; static bool is_struct_like(Type *t)        rdi = t
;   Is the C type a struct (so it gets a forward typedef)?
is_struct_like:
    mov eax, [rdi + Type.kind]
    cmp eax, TY_TUPLE
    je .yes
    cmp eax, TY_STRUCT
    je .yes
    cmp eax, TY_CLASS
    je .yes
    cmp eax, TY_OPT
    je .opt
    cmp eax, TY_ENUM
    je type_is_boxed_enum             ; tail call
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret
.opt:
    sub rsp, 8
    call type_opt_is_pointer
    xor al, 1
    add rsp, 8
    ret

; static void need(Type *t)        rbx = t
;   Marks t as needing its helper functions (once), with a forward typedef for structs.
need:
    push rbx
    mov rbx, rdi
    test dword [rbx + Type.emit_state], 1
    jnz .done
    or dword [rbx + Type.emit_state], 1
    lea rdi, [needed]
    mov rsi, rbx
    call vpush8
    mov rdi, rbx
    call is_struct_like
    test al, al
    jz .done
    mov eax, [rbx + Type.id]
    SBPF s_fwd, `typedef struct T%d T%d;\n`, rax, rax
.done:
    pop rbx
    ret

; static const char *ctype(Type *t)        rbx = t
;   The C type that holds a value of t. Kinds whose C type is a fixed text are
;   looked up in ctype_names; the others are worked out below.
ctype:
    push rbx
    mov rbx, rdi
    mov eax, [rbx + Type.kind]
    cmp eax, TY_WEAK
    ja .default
    lea rcx, [ctype_names]
    mov rax, [rcx + rax * 8]
    test rax, rax
    jz .special
    pop rbx
    ret
.default:
    lea rax, [s_int64]
    pop rbx
    ret
.special:
    mov eax, [rbx + Type.kind]
    cmp eax, TY_LIST
    je .list
    cmp eax, TY_MAP
    je .map
    cmp eax, TY_SET
    je .map
    cmp eax, TY_TUPLE
    je .tn
    cmp eax, TY_STRUCT
    je .tn
    cmp eax, TY_OPT
    je .opt
    cmp eax, TY_CLASS
    je .class
    cmp eax, TY_ENUM
    je .enum
    cmp eax, TY_INTERFACE
    je .iface
    ; TY_FOREIGN
    mov rax, [rbx + Type.decl]
    cmp dword [rax + TypeDecl.foreign], FOREIGN_CPP
    jne .raw
    lea rax, [s_cs_foreign_p]
    pop rbx
    ret
.raw:
    mov rax, [rax + TypeDecl.foreign_raw]
    pop rbx
    ret
.list:
    mov rdi, rbx
    call need
    lea rax, [s_cs_list_p]
    pop rbx
    ret
.map:
    mov rdi, rbx
    call need
    lea rax, [s_cs_map_p]
    pop rbx
    ret
.iface:
    mov rdi, rbx
    call need
    lea rax, [s_cs_iface]
    pop rbx
    ret
.tn:
    mov rdi, rbx
    call need
    mov eax, [rbx + Type.id]
    XFMT "T%d", rax
    pop rbx
    ret
.class:
    mov rdi, rbx
    call need
    mov eax, [rbx + Type.id]
    XFMT "T%d *", rax
    pop rbx
    ret
.opt:
    mov rdi, rbx
    call need
    mov rdi, rbx
    call type_opt_is_pointer
    test al, al
    jz .tn_named
    mov rdi, [rbx + Type.elem]
    pop rbx
    jmp ctype                         ; tail call: ctype(t->elem)
.tn_named:
    mov eax, [rbx + Type.id]
    XFMT "T%d", rax
    pop rbx
    ret
.enum:
    mov rdi, rbx
    call need
    mov rdi, rbx
    call type_is_boxed_enum
    test al, al
    jz .int32
    mov eax, [rbx + Type.id]
    XFMT "T%d *", rax
    pop rbx
    ret
.int32:
    lea rax, [s_int32]
    pop rbx
    ret

section .rodata
s_cs_foreign_p: db "cs_foreign *", 0
s_cs_list_p:    db "cs_list *", 0
s_cs_map_p:     db "cs_map *", 0
s_cs_iface:     db "cs_iface", 0
s_int32:        db "int32_t", 0
s_uint32:       db "uint32_t", 0
s_bool:         db "bool", 0
s_double:       db "double", 0
s_uint64:       db "uint64_t", 0
s_uint8:        db "uint8_t", 0
s_uint16:       db "uint16_t", 0
s_int8:         db "int8_t", 0
s_int16:        db "int16_t", 0
s_float:        db "float", 0
s_cs_str_p:     db "cs_str *", 0
s_cs_closure_p: db "cs_closure *", 0
s_cs_gen_p:     db "cs_gen *", 0
s_cs_range:     db "cs_range", 0
s_pyobject_p:   db "PyObject *", 0
s_cs_weak_p:    db "cs_weak *", 0
s_cs_mutex_p:   db "cs_mutex *", 0
s_cs_atomic_p:  db "cs_atomic *", 0
align 8
; ctype_names[kind]: the fixed C type of a kind, or 0 when ctype works it out
ctype_names:
    dq s_int64          ; TY_ERROR
    dq s_void           ; TY_VOID
    dq s_bool           ; TY_BOOL
    dq s_int64          ; TY_INT
    dq s_int8           ; TY_I8
    dq s_int16          ; TY_I16
    dq s_int32          ; TY_I32
    dq s_uint8          ; TY_U8
    dq s_uint16         ; TY_U16
    dq s_uint32         ; TY_U32
    dq s_uint64         ; TY_U64
    dq s_double         ; TY_FLOAT
    dq s_float          ; TY_F32
    dq s_uint32         ; TY_CHAR
    dq s_cs_str_p       ; TY_STRING
    dq 0                ; TY_LIST
    dq 0                ; TY_MAP
    dq 0                ; TY_SET
    dq 0                ; TY_TUPLE
    dq 0                ; TY_OPT
    dq s_cs_closure_p   ; TY_FUNC
    dq s_cs_gen_p       ; TY_STREAM
    dq s_cs_range       ; TY_RANGE
    dq 0                ; TY_STRUCT
    dq 0                ; TY_CLASS
    dq 0                ; TY_ENUM
    dq 0                ; TY_INTERFACE
    dq s_int64          ; TY_PARAM
    dq s_int64          ; TY_NONE
    dq s_int64          ; TY_EMPTY_LIST
    dq s_int64          ; TY_EMPTY_BRACES
    dq s_cs_mutex_p     ; TY_MUTEX
    dq s_cs_atomic_p    ; TY_ATOMIC
    dq 0                ; TY_FOREIGN
    dq s_pyobject_p     ; TY_PY
    dq s_cs_weak_p      ; TY_WEAK
%if ($ - ctype_names) != (TY_WEAK + 1) * 8
    %error "ctype_names does not cover every TyKind"
%endif
section .text

; static bool managed(Type *t), named counted here (x64_types.c exports a `managed`):
;   does t hold counted storage? (an error type never does)
counted:
    cmp dword [rdi + Type.kind], TY_ERROR
    je .no
    jmp type_is_managed               ; tail call
.no:
    xor eax, eax
    ret

; static bool is_scalar(Type *t)        rbx = t
;   A number, bool, char or plain enum: compared with the C operators.
is_scalar:
    push rbx
    mov rbx, rdi
    call type_is_number
    test al, al
    jnz .yes
    mov eax, [rbx + Type.kind]
    cmp eax, TY_BOOL
    je .yes
    cmp eax, TY_CHAR
    je .yes
    cmp eax, TY_ENUM
    jne .no
    mov rdi, rbx
    call type_is_boxed_enum
    xor al, 1
    pop rbx
    ret
.yes:
    mov eax, 1
    pop rbx
    ret
.no:
    xor eax, eax
    pop rbx
    ret

; static const char *hname(Type *t, const char *what): "<what>_<id>", e.g. "rel_12"
;   rbx = t, r12 = what
hname:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    call need
    mov eax, [rbx + Type.id]
    XFMT "%s_%d", r12, rax
    add rsp, 8
    pop r12
    pop rbx
    ret

; HNAME t, "what": rax = hname(t, "what")
%macro HNAME 2
    mov rdi, %1
    lea rsi, [%2]
    call hname
%endmacro

; static const char *td(Type *t): "&td_<id>", the run-time description of t   rbx = t
td:
    push rbx
    mov rbx, rdi
    call need
    mov eax, [rbx + Type.id]
    XFMT "&td_%d", rax
    pop rbx
    ret

; static const char *map_tds(Type *mt): the key and value descriptions of a map or set
;   rbx = mt, r12 = td(val)
map_tds:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    cmp dword [rbx + Type.kind], TY_SET
    jne .map
    mov rdi, [rbx + Type.elem]
    call td
    XFMT "%s, NULL", rax
    jmp .done
.map:
    mov rdi, [rbx + Type.val]         ; arguments from right to left
    call td
    mov r12, rax
    mov rdi, [rbx + Type.elem]
    call td
    XFMT "%s, %s", rax, r12
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static char *retain_x(Type *t, const char *v): v with a reference taken, if t is counted
;   rbx = t, r12 = v
retain_x:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    call counted
    mov rcx, r12
    test al, al
    jz .done
    HNAME rbx, s_ret
    XFMT "%s(%s)", rax, r12
    mov rcx, rax
.done:
    mov rax, rcx
    add rsp, 8
    pop r12
    pop rbx
    ret

; static char *release_s(Type *t, const char *v): the statement that lets v go, or ""
;   rbx = t, r12 = v
release_s:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    call counted
    lea rcx, [s_empty]
    test al, al
    jz .done
    HNAME rbx, s_rel
    XFMT "%s(%s);", rax, r12
    mov rcx, rax
.done:
    mov rax, rcx
    add rsp, 8
    pop r12
    pop rbx
    ret

; static const char *zero(Type *t): the C initialiser for a zero value   rbx = t
zero:
    push rbx
    mov rbx, rdi
    call is_scalar
    test al, al
    jnz .zero
    mov eax, [rbx + Type.kind]
    cmp eax, TY_RANGE
    je .braces
    cmp eax, TY_INTERFACE
    je .braces
    cmp eax, TY_TUPLE
    je .braces
    cmp eax, TY_STRUCT
    je .braces
    cmp eax, TY_OPT
    jne .null
    mov rdi, rbx
    call type_opt_is_pointer
    test al, al
    jz .braces
.null:
    lea rax, [s_null]
    pop rbx
    ret
.zero:
    lea rax, [s_zero]
    pop rbx
    ret
.braces:
    lea rax, [s_brace0]
    pop rbx
    ret

; static const char *int_min(Type *t): the smallest value of a signed type
int_min:
    mov eax, [rdi + Type.kind]
    lea rdx, [s_int64_min]
    cmp eax, TY_I8
    lea rcx, [s_int8_min]
    cmove rdx, rcx
    cmp eax, TY_I16
    lea rcx, [s_int16_min]
    cmove rdx, rcx
    cmp eax, TY_I32
    lea rcx, [s_int32_min]
    cmove rdx, rcx
    mov rax, rdx
    ret

; static const char *uint_of(Type *t): the unsigned C type of the same width
uint_of:
    sub rsp, 8
    call type_bits
    add rsp, 8
    lea rdx, [s_uint64]
    cmp eax, 8
    lea rcx, [s_uint8]
    cmove rdx, rcx
    cmp eax, 16
    lea rcx, [s_uint16]
    cmove rdx, rcx
    cmp eax, 32
    lea rcx, [s_uint32]
    cmove rdx, rcx
    mov rax, rdx
    ret

section .rodata
s_int64_min:    db "INT64_MIN", 0
s_int8_min:     db "INT8_MIN", 0
s_int16_min:    db "INT16_MIN", 0
s_int32_min:    db "INT32_MIN", 0
section .text

; ---- struct definitions, in an order where everything held by value comes first

; static void define_dep(Type *t)        rbx = t
;   Something held by value is defined first; anything else just needs its C type.
define_dep:
    push rbx
    mov rbx, rdi
    mov eax, [rbx + Type.kind]
    cmp eax, TY_TUPLE
    je .define
    cmp eax, TY_STRUCT
    je .define
    cmp eax, TY_OPT
    jne .ctype
    call type_opt_is_pointer
    test al, al
    jnz .ctype
.define:
    mov rdi, rbx
    pop rbx
    jmp define_type
.ctype:
    mov rdi, rbx
    pop rbx
    jmp ctype

; static void define_type(Type *t)
;   Writes the struct definition of t to s_defs (once), after those it holds by value.
;   rbx = t, r12 = TypeInfo / loop data, r13d = i, r14d = k, r15 = current case,
;   [rbp+.b] = SB b
define_type:
    FRAME 24
.b equ -64
    mov rbx, rdi
    test dword [rbx + Type.emit_state], 2
    jnz .out
    or dword [rbx + Type.emit_state], 2
    call need
    SB_ZERO .b
    mov eax, [rbx + Type.kind]
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_OPT
    je .opt
    cmp eax, TY_STRUCT
    je .struct
    cmp eax, TY_CLASS
    je .struct
    cmp eax, TY_ENUM
    je .enum
    jmp .out

.tuple:
    xor r13d, r13d
.tdeps:
    cmp r13d, [rbx + Type.nargs]
    jge .tdeps_done
    mov rax, [rbx + Type.args]
    mov rdi, [rax + r13 * 8]
    call define_dep
    inc r13d
    jmp .tdeps
.tdeps_done:
    mov eax, [rbx + Type.id]
    lea rdi, [rbp + .b]
    SBPF rdi, "struct T%d {", rax
    xor r13d, r13d
.tfields:
    cmp r13d, [rbx + Type.nargs]
    jge .tfields_done
    mov rax, [rbx + Type.args]
    mov rdi, [rax + r13 * 8]
    call ctype
    lea rdi, [rbp + .b]
    SBPF rdi, " %s f%d;", rax, r13
    inc r13d
    jmp .tfields
.tfields_done:
    lea rdi, [rbp + .b]
    SBPUTS rdi, ` };\n`
    jmp .write

.opt:
    mov rdi, rbx
    call type_opt_is_pointer
    mov r12d, eax
    mov rdi, [rbx + Type.elem]
    call define_dep
    test r12b, r12b
    jnz .out
    mov rdi, [rbx + Type.elem]
    call ctype
    mov ecx, [rbx + Type.id]
    lea rdi, [rbp + .b]
    SBPF rdi, `struct T%d { bool has; %s v; };\n`, rcx, rax
    jmp .write

.struct:
    mov rdi, rbx
    call type_info
    mov r12, rax
    xor r13d, r13d
.sdeps:
    cmp r13d, [r12 + TypeInfo.nfields]
    jge .sdeps_done
    imul rax, r13, Field_size
    add rax, [r12 + TypeInfo.fields]
    mov rdi, [rax + Field.type]
    call define_dep
    inc r13d
    jmp .sdeps
.sdeps_done:
    lea rax, [s_empty]
    lea rcx, [s_may_alias]
    cmp dword [rbx + Type.kind], TY_CLASS
    cmove rax, rcx
    mov ecx, [rbx + Type.id]
    lea rdi, [rbp + .b]
    SBPF rdi, "struct %sT%d {", rax, rcx
    cmp dword [rbx + Type.kind], TY_CLASS
    jne .snohdr
    lea rdi, [rbp + .b]
    SBPUTS rdi, " cs_obj hdr;"
.snohdr:
    xor r13d, r13d
.sfields:
    cmp r13d, [r12 + TypeInfo.nfields]
    jge .sfields_done
    imul rax, r13, Field_size
    add rax, [r12 + TypeInfo.fields]
    mov rdi, [rax + Field.type]
    call ctype
    lea rdi, [rbp + .b]
    SBPF rdi, " %s f%d;", rax, r13
    inc r13d
    jmp .sfields
.sfields_done:
    cmp dword [rbx + Type.kind], TY_STRUCT
    jne .sclose
    cmp dword [r12 + TypeInfo.nfields], 0
    jne .sclose
    lea rdi, [rbp + .b]
    SBPUTS rdi, " char unused_;"
.sclose:
    lea rdi, [rbp + .b]
    SBPUTS rdi, ` };\n`
    jmp .write

.enum:
    mov rdi, rbx
    call type_is_boxed_enum
    test al, al
    jz .out
    mov rdi, rbx
    call type_info
    mov r12, rax
    xor r13d, r13d                    ; every case's fields first
.edeps_case:
    cmp r13d, [r12 + TypeInfo.ncases]
    jge .edeps_done
    imul r15, r13, Case_size
    add r15, [r12 + TypeInfo.cases]
    xor r14d, r14d
.edeps_field:
    cmp r14d, [r15 + Case.nfields]
    jge .edeps_next
    imul rax, r14, Field_size
    add rax, [r15 + Case.fields]
    mov rdi, [rax + Field.type]
    call define_dep
    inc r14d
    jmp .edeps_field
.edeps_next:
    inc r13d
    jmp .edeps_case
.edeps_done:
    mov eax, [rbx + Type.id]
    lea rdi, [rbp + .b]
    SBPF rdi, "struct T%d { int64_t rc; int32_t tag; union {", rax
    xor r13d, r13d
.ecase:
    cmp r13d, [r12 + TypeInfo.ncases]
    jge .ecase_done
    imul r15, r13, Case_size
    add r15, [r12 + TypeInfo.cases]
    cmp dword [r15 + Case.nfields], 0
    je .ecase_next
    lea rdi, [rbp + .b]
    SBPUTS rdi, " struct {"
    xor r14d, r14d
.efield:
    cmp r14d, [r15 + Case.nfields]
    jge .efield_done
    imul rax, r14, Field_size
    add rax, [r15 + Case.fields]
    mov rdi, [rax + Field.type]
    call ctype
    lea rdi, [rbp + .b]
    SBPF rdi, " %s f%d;", rax, r14
    inc r14d
    jmp .efield
.efield_done:
    lea rdi, [rbp + .b]
    SBPF rdi, " } c%d;", r13
.ecase_next:
    inc r13d
    jmp .ecase
.ecase_done:
    lea rdi, [rbp + .b]
    SBPUTS rdi, ` } u; };\n`

.write:
    lea rdi, [rbp + .b]
    call sb_str
    SBPUTS s_defs, rax
.out:
    UNFRAME

section .rodata
s_may_alias:    db "__attribute__((may_alias)) ", 0
section .text

; ======================================================================== scopes (what to release, and when)

; static void push_escope(int kind, int loop_id)        edi = kind, esi = loop_id
push_escope:
    push rbx
    push r12
    sub rsp, 8
    mov ebx, edi
    mov r12d, esi
    mov edi, EScope_size
    call xalloc
    mov rcx, [scope]
    mov [rax + EScope.parent], rcx
    mov [rax + EScope.kind], ebx
    mov [rax + EScope.loop_id], r12d
    mov [scope], rax
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void scope_add(const char *cname, Type *t): release cname at scope exit if t is counted
;   rbx = cname, r12 = t
scope_add:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rsi
    call counted
    test al, al
    jz .done
    mov rdi, [scope]
    add rdi, EScope.vars
    mov esi, EVar_size
    call vslot
    mov [rax + EVar.cname], rbx
    mov [rax + EVar.type], r12
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void scope_add_action(const char *code): code to run on every way out of the scope
scope_add_action:
    push rbx
    mov rbx, rdi
    mov rdi, [scope]
    add rdi, EScope.vars
    mov esi, EVar_size
    call vslot
    mov [rax + EVar.cname], rbx
    mov qword [rax + EVar.type], 0
    pop rbx
    ret

; static const char *evar_release(EVar *v)
evar_release:
    mov rax, [rdi + EVar.cname]
    mov rcx, [rdi + EVar.type]
    test rcx, rcx
    jz .code
    mov rsi, rax
    mov rdi, rcx
    jmp release_s                     ; tail call
.code:
    ret

; static void release_scope(EScope *s): a line releasing each of its variables, newest first
;   rbx = s, r12d = i
release_scope:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12d, [rbx + EScope.vars + VEC_LEN]
.loop:
    dec r12d
    js .done
    movsxd rdi, r12d
    shl rdi, 4                        ; * EVar_size
    add rdi, [rbx + EScope.vars + VEC_DATA]
    call evar_release
    LINE "%s", rax
    jmp .loop
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void pop_escope(bool emit_release)
pop_escope:
    sub rsp, 8
    test dil, dil
    jz .pop
    mov rdi, [scope]
    call release_scope
.pop:
    mov rax, [scope]
    mov rax, [rax + EScope.parent]
    mov [scope], rax
    add rsp, 8
    ret

; static void release_to_function(void): release every scope out to the function's own
;   rbx = s
release_to_function:
    push rbx
    mov rbx, [scope]
.loop:
    test rbx, rbx
    jz .done
    mov rdi, rbx
    call release_scope
    cmp dword [rbx + EScope.kind], 2
    je .done
    mov rbx, [rbx + EScope.parent]
    jmp .loop
.done:
    pop rbx
    ret

; static void release_locals_only(void): every scope inside the function's own
;   rbx = s
release_locals_only:
    push rbx
    mov rbx, [scope]
.loop:
    test rbx, rbx
    jz .done
    cmp dword [rbx + EScope.kind], 2
    je .done
    mov rdi, rbx
    call release_scope
    mov rbx, [rbx + EScope.parent]
    jmp .loop
.done:
    pop rbx
    ret

; static int release_to_loop(void): release out to the innermost loop body; its id (or 0)
;   rbx = s
release_to_loop:
    push rbx
    mov rbx, [scope]
.loop:
    test rbx, rbx
    jz .none
    mov rdi, rbx
    call release_scope
    cmp dword [rbx + EScope.kind], 1
    je .found
    cmp dword [rbx + EScope.kind], 2
    je .none
    mov rbx, [rbx + EScope.parent]
    jmp .loop
.found:
    mov eax, [rbx + EScope.loop_id]
    pop rbx
    ret
.none:
    xor eax, eax
    pop rbx
    ret

; ======================================================================== per-type helper functions

; static Func *compare_method(Type *t)
;   A struct's or class's `compare(other: Self) -> int` method, or NULL.
;   rbx = t, r12 = TypeInfo, r13d = i, r14 = &methods[i], r15 = impl
compare_method:
    FRAME 8
    mov rbx, rdi
    mov eax, [rbx + Type.kind]
    cmp eax, TY_STRUCT
    je .look
    cmp eax, TY_CLASS
    jne .none
.look:
    call type_info
    mov r12, rax
    xor r13d, r13d
.loop:
    cmp r13d, [r12 + TypeInfo.nmethods]
    jge .none
    imul r14, r13, Method_size
    add r14, [r12 + TypeInfo.methods]
    mov rdi, [r14 + Method.name]
    lea rsi, [s_compare]
    call strcmp
    test eax, eax
    jnz .next
    mov r15, [r14 + Method.impl]
    test r15, r15
    jz .next
    cmp dword [r15 + Func.nparams], 1
    jne .next
    mov rax, [t_int]
    cmp [r15 + Func.ret], rax
    jne .next
    mov rax, [r15 + Func.params]
    mov rax, [rax]
    cmp [rax + CVar.type], rbx
    jne .next
    mov rax, r15
    UNFRAME
.next:
    inc r13d
    jmp .loop
.none:
    xor eax, eax
    UNFRAME

section .rodata
s_compare:      db "compare", 0
section .text

; static bool has_cmp(Type *t), here named has_compare (the native generator has a has_cmp)
;   Can values of t be ordered?   rbx = t, r12d = i
has_compare:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov eax, [rbx + Type.kind]
    cmp eax, TY_CHAR
    je .yes
    cmp eax, TY_STRING
    je .yes
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_LIST
    je .list
    cmp eax, TY_STRUCT
    je .method
    cmp eax, TY_CLASS
    je .method
    call type_is_number
    jmp .done
.tuple:
    xor r12d, r12d
.parts:
    cmp r12d, [rbx + Type.nargs]
    jge .yes
    mov rax, [rbx + Type.args]
    mov rdi, [rax + r12 * 8]
    call has_compare
    test al, al
    jz .done
    inc r12d
    jmp .parts
.list:
    mov rdi, [rbx + Type.elem]
    call has_compare
    jmp .done
.method:
    call compare_method
    test rax, rax
    setnz al
    jmp .done
.yes:
    mov eax, 1
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void gen_helpers(Type *t)
;   Writes the helper functions of t: ret_N / rel_N (take and drop a reference, for
;   counted types), eq_N, hash_N, show_N, cmp_N (when ordered), the type-erased
;   wrappers and the cs_tdesc td_N; for classes and boxed structs also the class
;   description. Prototypes go to s_protos, bodies to s_helpers.
;   rbx = t, r12 = N (t->id), r13 = CT (ctype(t)), r14 = TypeInfo (or NULL),
;   r15 = loop index; the bodies are collected in the SBs .ret .. .cm first.
gen_helpers:
    FRAME 256
.ret    equ -64
.rel    equ -88
.eq     equ -112
.hash   equ -136
.show   equ -160
.cm     equ -184
.m      equ -192          ; bool: t is counted
.cmp    equ -200          ; bool: t is ordered
.n      equ -208          ; number of fields / parts
.k      equ -216
.it     equ -224          ; an interface of t
.ii     equ -232          ; its TypeInfo
.impl   equ -240
.q      equ -248
.tailf  equ -256
.a      equ -264
.cas    equ -272          ; Case *
.tmp    equ -280
.tmp2   equ -288
.tmp3   equ -296
    mov rbx, rdi
    mov r12d, [rbx + Type.id]
    call ctype
    mov r13, rax
    mov rdi, rbx
    call counted
    movzx eax, al
    mov [rbp + .m], rax
    mov rdi, rbx
    call define_type
    cmp byte [rbp + .m], 0
    je .no_ret_proto
    SBPF s_protos, `static %s ret_%d(%s v);\nstatic void rel_%d(%s v);\n`, r13, r12, r13, r12, r13
.no_ret_proto:
    SBPF s_protos, `static bool eq_%d(%s a, %s b);\nstatic uint64_t hash_%d(%s v);\nstatic void show_%d(cs_buf *b, %s v, bool q);\n`, r12, r13, r13, r12, r13, r12, r13
    mov rdi, rbx
    call has_compare
    movzx eax, al
    mov [rbp + .cmp], rax
    test eax, eax
    jz .no_cmp_proto
    SBPF s_protos, `static int cmp_%d(%s a, %s b);\n`, r12, r13, r13
.no_cmp_proto:
    SBPF s_protos, `static const cs_tdesc td_%d;\n`, r12
    SB_ZERO .ret
    SB_ZERO .rel
    SB_ZERO .eq
    SB_ZERO .hash
    SB_ZERO .show
    SB_ZERO .cm

    mov eax, [rbx + Type.kind]
    cmp eax, TY_WEAK
    ja .default
    lea rcx, [gh_cases]
    jmp [rcx + rax * 8]

.bool:
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)v);`
    LSBPUTS .show, `cs_show_bool(b, v);`
    jmp .finish
.int:
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)v);`
    lea rax, [s_show_int]
    lea rcx, [s_show_u64]
    cmp dword [rbx + Type.kind], TY_U64
    cmove rax, rcx
    LSBPUTS .show, rax
    LSBPUTS .cm, `return (a > b) - (a < b);`
    jmp .finish
.float:
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `double d = (double)v; if (d == 0) d = 0; uint64_t u; memcpy(&u, &d, 8); return cs_hash_u64(u);`
    LSBPUTS .show, `cs_show_float(b, (double)v);`
    LSBPUTS .cm, `return (a > b) - (a < b);`
    jmp .finish
.char:
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)v);`
    LSBPUTS .show, `cs_show_char(b, v, q);`
    LSBPUTS .cm, `return (a > b) - (a < b);`
    jmp .finish
.string:
    LSBPUTS .ret, `return cs_str_retain(v);`
    LSBPUTS .rel, `cs_str_release(v);`
    LSBPUTS .eq, `return cs_str_eq(a, b);`
    LSBPUTS .hash, `return cs_str_hash(v);`
    LSBPUTS .show, `cs_show_str(b, v, q);`
    LSBPUTS .cm, `return cs_str_cmp(a, b);`
    jmp .finish
.list:
    mov rdi, [rbx + Type.elem]
    call td
    mov r15, rax                      ; e
    LSBPUTS .ret, `return cs_list_retain(v);`
    LSBPF .rel, `cs_list_release(v, %s);`, r15
    LSBPF .eq, `return cs_list_eq(a, b, %s);`, r15
    LSBPF .hash, `return cs_list_hash(v, %s);`, r15
    LSBPF .show, `cs_list_show(b, v, %s);`, r15
    cmp byte [rbp + .cmp], 0
    je .finish
    LSBPF .cm, `return cs_list_cmp(a, b, %s);`, r15
    jmp .finish
.map:
    mov rdi, rbx
    call map_tds
    mov r15, rax                      ; d
    LSBPUTS .ret, `return cs_map_retain(v);`
    LSBPF .rel, `cs_map_release(v, %s);`, r15
    LSBPF .eq, `return cs_map_eq(a, b, %s);`, r15
    LSBPF .hash, `return cs_map_hash(v, %s);`, r15
    LSBPF .show, `cs_map_show(b, v, %s);`, r15
    jmp .finish
.func:
    LSBPUTS .ret, `return cs_clo_retain(v);`
    LSBPUTS .rel, `cs_clo_release(v);`
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)(uintptr_t)v);`
    LSBPUTS .show, `cs_buf_puts(b, \"<function>\");`
    jmp .finish
.weak:
    LSBPUTS .ret, `return cs_weak_retain(v);`
    LSBPUTS .rel, `cs_weak_release(v);`
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)(uintptr_t)v);`
    LSBPUTS .show, `cs_buf_puts(b, v && v->obj ? \"<weak>\" : \"none\");`
    jmp .finish
.py:
    LSBPUTS .ret, `return cs_py_retain(v);`
    LSBPUTS .rel, `cs_py_release(v);`
    LSBPUTS .eq, `return cs_py_eq(a, b);`
    LSBPUTS .hash, `return cs_py_hash(v);`
    LSBPUTS .show, `cs_py_show(b, v, q);`
    jmp .finish
.foreign:
    cmp byte [rbp + .m], 0
    je .foreign_raw
    LSBPUTS .ret, `return cs_foreign_retain(v);`
    LSBPUTS .rel, `cs_foreign_release(v);`
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)(uintptr_t)v);`
    jmp .foreign_show
.foreign_raw:
    LSBPUTS .eq, `return memcmp(&a, &b, sizeof a) == 0;`
    LSBPUTS .hash, `return cs_hash_bytes((const uint8_t *)&v, (int64_t)sizeof v);`
.foreign_show:
    mov rax, [rbx + Type.decl]
    LSBPF .show, `cs_buf_puts(b, \"<%s>\");`, [rax + TypeDecl.name]
    jmp .finish
.mutex:
    lea r15, [s_mutex]
    jmp .mutex_atomic
.atomic:
    lea r15, [s_atomic]
.mutex_atomic:                        ; r15 = k
    LSBPF .ret, `return cs_%s_retain(v);`, r15
    LSBPF .rel, `cs_%s_release(v);`, r15
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)(uintptr_t)v);`
    LSBPF .show, `cs_buf_puts(b, \"<%s>\");`, r15
    jmp .finish
.stream:
    LSBPUTS .ret, `return cs_gen_retain(v);`
    LSBPUTS .rel, `cs_gen_release(v);`
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)(uintptr_t)v);`
    LSBPUTS .show, `cs_buf_puts(b, \"<stream>\");`
    jmp .finish
.range:
    LSBPUTS .eq, `return a.lo == b.lo && a.hi == b.hi;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)v.lo * 31u + (uint64_t)v.hi);`
    LSBPUTS .show, `cs_show_int(b, v.lo); cs_buf_puts(b, \"..\"); cs_show_int(b, v.hi);`
    jmp .finish
.iface:
    LSBPUTS .ret, `cs_obj_retain(v.obj); return v;`
    LSBPUTS .rel, `cs_obj_release(v.obj);`
    LSBPUTS .eq, `return a.obj == b.obj;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)(uintptr_t)v.obj);`
    LSBPUTS .show, `v.obj->cls->show(b, v.obj);`
    jmp .finish
.default:
    LSBPUTS .eq, `return true;`
    LSBPUTS .hash, `return 0;`
    LSBPUTS .show, `cs_buf_puts(b, \"?\");`
    jmp .finish

; ---- tuples and structs: field by field
.tuple:
    xor r14d, r14d                    ; ti = NULL, n = nargs
    mov eax, [rbx + Type.nargs]
    mov [rbp + .n], rax
    jmp .agg
.struct:
    mov rdi, rbx
    call type_info
    mov r14, rax
    mov eax, [r14 + TypeInfo.nfields]
    mov [rbp + .n], rax
.agg:
    LSBPUTS .eq, `return true`
    LSBPUTS .hash, `uint64_t h = 0x9e3779b97f4a7c15ull;`
    test r14, r14
    jz .agg_paren
    mov rax, [rbx + Type.decl]
    LSBPF .show, `cs_buf_puts(b, \"%s{\");`, [rax + TypeDecl.name]
    jmp .agg_fields
.agg_paren:
    LSBPUTS .show, `cs_buf_putc(b, '(');`
.agg_fields:
    xor r15d, r15d
.agg_field:
    cmp r15d, [rbp + .n]
    jge .agg_fields_done
    test r14, r14                     ; ft = ti ? ti->fields[i].type : t->args[i]
    jz .agg_ft_tuple
    imul rax, r15, Field_size
    add rax, [r14 + TypeInfo.fields]
    mov rax, [rax + Field.type]
    jmp .agg_ft
.agg_ft_tuple:
    mov rax, [rbx + Type.args]
    mov rax, [rax + r15 * 8]
.agg_ft:
    mov [rbp + .tmp], rax             ; .tmp = ft
    mov rdi, rax
    call counted
    test al, al
    jz .agg_not_counted
    HNAME [rbp + .tmp], s_ret
    LSBPF .ret, `%s(v.f%d); `, rax, r15
    HNAME [rbp + .tmp], s_rel
    LSBPF .rel, `%s(v.f%d); `, rax, r15
.agg_not_counted:
    HNAME [rbp + .tmp], s_eq
    LSBPF .eq, ` && %s(a.f%d, b.f%d)`, rax, r15, r15
    HNAME [rbp + .tmp], s_hash
    LSBPF .hash, ` h = cs_hash_u64(h ^ %s(v.f%d));`, rax, r15
    test r15d, r15d
    jz .agg_first
    LSBPUTS .show, ` cs_buf_puts(b, \", \");`
.agg_first:
    test r14, r14
    jz .agg_noname
    imul rax, r15, Field_size
    add rax, [r14 + TypeInfo.fields]
    LSBPF .show, ` cs_buf_puts(b, \"%s: \");`, [rax + Field.name]
.agg_noname:
    HNAME [rbp + .tmp], s_show
    LSBPF .show, ` %s(b, v.f%d, true);`, rax, r15
    cmp byte [rbp + .cmp], 0
    je .agg_next
    test r14, r14
    jnz .agg_next
    HNAME [rbp + .tmp], s_cmp
    LSBPF .cm, `{ int c = %s(a.f%d, b.f%d); if (c) return c; } `, rax, r15, r15
.agg_next:
    inc r15d
    jmp .agg_field
.agg_fields_done:
    test r14, r14
    jz .agg_close
    cmp dword [r14 + TypeInfo.nifaces], 0
    je .agg_close
    call .boxed_struct
.agg_close:
    LSBPUTS .ret, `return v;`
    LSBPUTS .eq, `;`
    LSBPUTS .hash, ` return h;`
    lea rax, [s_close_paren]
    lea rcx, [s_close_brace]
    test r14, r14
    cmovnz rax, rcx
    LSBPUTS .show, rax
    cmp byte [rbp + .cmp], 0
    je .finish
    test r14, r14
    jnz .agg_cmp_method
    LSBPUTS .cm, `return 0;`
    jmp .finish
.agg_cmp_method:
    mov rdi, rbx
    call compare_method
    mov [rbp + .tmp], rax             ; cf
    mov rdi, rbx
    lea rsi, [s_b]
    call retain_x
    mov rcx, [rbp + .tmp]
    LSBPF .cm, `%s x = a; int64_t r = %s(&x, %s); return (r > 0) - (r < 0);`, r13, [rcx + Func.cname], rax
    jmp .finish

; A struct held in an interface variable lives in a counted box: its class
; description, drop and show functions, and a thunk per interface method.
; (A local subroutine of gen_helpers, on its frame: called with one extra return
; address on the stack, so rsp is 8 off and is realigned around the calls.)
.boxed_struct:
    sub rsp, 8
    SBPF s_protos, `struct B%d { cs_obj hdr; %s v; };\nstatic const cs_class cls_%d;\n`, r12, r13, r12
    cmp byte [opt_leak_check], 0
    je .bx_no_leak
    SBPF s_protos, `static int64_t cs_live_%d;\n`, r12
    mov rdi, rbx
    call type_str
    SBPF s_leaks, `    { \"%s (as an interface value)\", &cs_live_%d },\n`, rax, r12
.bx_no_leak:
    mov rdi, rbx
    lea rsi, [s_x_v]
    call release_s
    SBPF s_helpers, `static void dropbox_%d(void *o_) { struct B%d *x = o_; (void)x; %s }\n`, r12, r12, rax
    SBPF s_helpers, `static void showbox_%d(cs_buf *b, void *o_) { struct B%d *x = o_; show_%d(b, x->v, true); }\n`, r12, r12, r12
    xor r15d, r15d                    ; i over the interfaces
.bx_iface:
    cmp r15d, [r14 + TypeInfo.nifaces]
    jge .bx_ifaces_done
    mov rax, [r14 + TypeInfo.ifaces]
    mov rdi, [rax + r15 * 8]
    mov [rbp + .it], rdi
    call type_info
    mov [rbp + .ii], rax
    mov qword [rbp + .k], 0
.bx_method:
    mov eax, [rbp + .k]
    mov rcx, [rbp + .ii]
    cmp eax, [rcx + TypeInfo.nmethods]
    jge .bx_methods_done
    ; impl = the last of t's methods with the interface method's name
    imul rax, rax, Method_size
    add rax, [rcx + TypeInfo.methods]
    mov rdx, [rax + Method.name]
    xor r8d, r8d                      ; impl
    xor ecx, ecx                      ; q
.bx_find:
    cmp ecx, [r14 + TypeInfo.nmethods]
    jge .bx_found
    imul rax, rcx, Method_size
    add rax, [r14 + TypeInfo.methods]
    cmp [rax + Method.name], rdx
    jne .bx_find_next
    mov r8, [rax + Method.impl]
.bx_find_next:
    inc ecx
    jmp .bx_find
.bx_found:
    test r8, r8
    jz .bx_method_next
    mov [rbp + .impl], r8
    mov rdi, [r8 + Func.ret]
    call ctype
    mov rcx, [rbp + .it]
    SBPF s_helpers, `static %s bthunk_%d_%d_%d(void *o_`, rax, r12, [rcx + Type.id], [rbp + .k]
    mov qword [rbp + .a], 0
.bx_param:
    mov rax, [rbp + .impl]
    mov ecx, [rbp + .a]
    cmp ecx, [rax + Func.nparams]
    jge .bx_params_done
    mov rax, [rax + Func.params]
    mov rax, [rax + rcx * 8]
    mov [rbp + .tmp], rax             ; the parameter
    lea rcx, [s_empty]                ; arguments right to left: is_ref ? "*" : "", then ctype
    lea rdx, [s_star]
    cmp byte [rax + CVar.is_ref], 0
    cmovne rcx, rdx
    mov [rbp + .tmp2], rcx
    mov rdi, [rax + CVar.type]
    call ctype
    SBPF s_helpers, `, %s %sa%d`, rax, [rbp + .tmp2], [rbp + .a]
    inc qword [rbp + .a]
    jmp .bx_param
.bx_params_done:
    SBPF s_helpers, `) { struct B%d *x = o_; `, r12
    mov rax, [rbp + .impl]
    mov rdi, [rax + Func.ret]
    cmp rdi, [t_void]
    je .bx_void
    call ctype
    SBPF s_helpers, `%s r = `, rax
.bx_void:
    mov rax, [rbp + .impl]
    SBPF s_helpers, `%s(&x->v`, [rax + Func.cname]
    mov qword [rbp + .a], 0
.bx_arg:
    mov rax, [rbp + .impl]
    mov ecx, [rbp + .a]
    cmp ecx, [rax + Func.nparams]
    jge .bx_args_done
    SBPF s_helpers, `, a%d`, rcx
    inc qword [rbp + .a]
    jmp .bx_arg
.bx_args_done:
    mov rax, [rbp + .impl]
    lea rcx, [s_return_r]
    lea rdx, [s_empty]
    mov rax, [rax + Func.ret]
    cmp rax, [t_void]
    cmove rcx, rdx
    SBPF s_helpers, `); cs_obj_release(o_); %s }\n`, rcx
.bx_method_next:
    inc qword [rbp + .k]
    jmp .bx_method
.bx_methods_done:
    mov rcx, [rbp + .it]
    SBPF s_helpers, `static const void *const itab_%d_%d[] = {`, r12, [rcx + Type.id]
    mov qword [rbp + .k], 0
.bx_entry:
    mov rcx, [rbp + .ii]
    mov eax, [rbp + .k]
    cmp eax, [rcx + TypeInfo.nmethods]
    jge .bx_entries_done
    mov rcx, [rbp + .it]
    SBPF s_helpers, ` (const void *)bthunk_%d_%d_%d,`, r12, [rcx + Type.id], [rbp + .k]
    inc qword [rbp + .k]
    jmp .bx_entry
.bx_entries_done:
    SBPUTS s_helpers, ` 0 };\n`
    inc r15d
    jmp .bx_iface
.bx_ifaces_done:
    SBPF s_helpers, `static const cs_itab_entry itabs_%d[] = {`, r12
    xor r15d, r15d
.bx_itab:
    cmp r15d, [r14 + TypeInfo.nifaces]
    jge .bx_itabs_done
    mov rax, [r14 + TypeInfo.ifaces]
    mov rax, [rax + r15 * 8]
    mov eax, [rax + Type.id]
    SBPF s_helpers, ` { %d, itab_%d_%d },`, rax, r12, rax
    inc r15d
    jmp .bx_itab
.bx_itabs_done:
    SBPUTS s_helpers, ` { 0, 0 } };\n`
    lea rax, [s_empty]
    cmp byte [opt_leak_check], 0
    je .bx_no_live
    XFMT `, &cs_live_%d`, r12
.bx_no_live:
    mov rcx, [rbx + Type.decl]
    SBPF s_helpers, `static const cs_class cls_%d = { NULL, \"%s\", dropbox_%d, showbox_%d, NULL, itabs_%d, %d, sizeof(struct B%d)%s };\n`, r12, [rcx + TypeDecl.name], r12, r12, r12, [r14 + TypeInfo.nifaces], r12, rax
    add rsp, 8
    ret

; ---- optionals
.opt:
    mov rdi, rbx
    call type_opt_is_pointer
    mov r15, [rbx + Type.elem]        ; e
    test al, al
    jz .opt_struct
    cmp byte [rbp + .m], 0
    je .optp_nocount
    HNAME r15, s_ret
    LSBPF .ret, `return %s(v);`, rax
    HNAME r15, s_rel
    LSBPF .rel, `%s(v);`, rax
.optp_nocount:
    HNAME r15, s_eq
    LSBPF .eq, `if (!a || !b) return a == b; return %s(a, b);`, rax
    HNAME r15, s_hash
    LSBPF .hash, `return v ? %s(v) : 7;`, rax
    HNAME r15, s_show
    LSBPF .show, `if (!v) cs_buf_puts(b, \"none\"); else %s(b, v, q);`, rax
    jmp .finish
.opt_struct:
    cmp byte [rbp + .m], 0
    je .opts_nocount
    HNAME r15, s_ret
    LSBPF .ret, `if (v.has) %s(v.v); return v;`, rax
    HNAME r15, s_rel
    LSBPF .rel, `if (v.has) %s(v.v);`, rax
.opts_nocount:
    HNAME r15, s_eq
    LSBPF .eq, `if (!a.has || !b.has) return a.has == b.has; return %s(a.v, b.v);`, rax
    HNAME r15, s_hash
    LSBPF .hash, `return v.has ? %s(v.v) : 7;`, rax
    HNAME r15, s_show
    LSBPF .show, `if (!v.has) cs_buf_puts(b, \"none\"); else %s(b, v.v, q);`, rax
    jmp .finish

; ---- classes
.class:
    mov rdi, rbx
    call type_info
    mov r14, rax
    LSBPF .ret, `return (%s)cs_obj_retain((cs_obj *)v);`, r13
    LSBPUTS .rel, `cs_obj_release((cs_obj *)v);`
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)(uintptr_t)v);`
    LSBPUTS .show, `((cs_obj *)v)->cls->show(b, v);`
    cmp byte [rbp + .cmp], 0
    je .cls_nocmp
    mov rdi, rbx
    call compare_method
    mov [rbp + .tmp], rax             ; cf
    mov rdi, rbx                      ; arguments right to left
    lea rsi, [s_b]
    call retain_x
    mov [rbp + .tmp2], rax
    mov rdi, rbx
    lea rsi, [s_a]
    call retain_x
    mov rcx, [rbp + .tmp]
    LSBPF .cm, `int64_t r = %s(%s, %s); return (r > 0) - (r < 0);`, [rcx + Func.cname], rax, [rbp + .tmp2]
.cls_nocmp:
    SBPF s_protos, `static const cs_class cls_%d;\n`, r12
    cmp byte [opt_leak_check], 0
    je .cls_noleak
    SBPF s_protos, `static int64_t cs_live_%d;\n`, r12
    mov rdi, rbx
    call type_str
    SBPF s_leaks, `    { \"%s\", &cs_live_%d },\n`, rax, r12
.cls_noleak:
    SBPF s_helpers, `static void drop_%d(void *o_) { %so = o_; (void)o;`, r12, r13
    ; the last field holding an object (or an optional one) is released by the caller's loop
    mov qword [rbp + .tailf], -1
    xor r15d, r15d
.cls_tail:
    cmp r15d, [r14 + TypeInfo.nfields]
    jge .cls_tail_done
    imul rax, r15, Field_size
    add rax, [r14 + TypeInfo.fields]
    mov rax, [rax + Field.type]
    cmp dword [rax + Type.kind], TY_CLASS
    je .cls_is_tail
    cmp dword [rax + Type.kind], TY_OPT
    jne .cls_tail_next
    mov rax, [rax + Type.elem]
    cmp dword [rax + Type.kind], TY_CLASS
    jne .cls_tail_next
.cls_is_tail:
    mov [rbp + .tailf], r15
.cls_tail_next:
    inc r15d
    jmp .cls_tail
.cls_tail_done:
    xor r15d, r15d
.cls_rel:
    cmp r15d, [r14 + TypeInfo.nfields]
    jge .cls_rel_done
    cmp r15d, [rbp + .tailf]
    je .cls_rel_next
    imul rax, r15, Field_size
    add rax, [r14 + TypeInfo.fields]
    mov rax, [rax + Field.type]
    mov [rbp + .tmp], rax
    mov rdi, rax
    call counted
    test al, al
    jz .cls_rel_next
    HNAME [rbp + .tmp], s_rel
    SBPF s_helpers, ` %s(o->f%d);`, rax, r15
.cls_rel_next:
    inc r15d
    jmp .cls_rel
.cls_rel_done:
    mov eax, [rbp + .tailf]
    test eax, eax
    js .cls_notail
    SBPF s_helpers, ` cs_obj_tail = (cs_obj *)o->f%d;`, rax
.cls_notail:
    SBPUTS s_helpers, ` }\n`
    mov rax, [rbx + Type.decl]
    SBPF s_helpers, `static void showobj_%d(cs_buf *b, void *o_) { %so = o_; (void)o; cs_buf_puts(b, \"%s{\");`, r12, r13, [rax + TypeDecl.name]
    xor r15d, r15d
.cls_show:
    cmp r15d, [r14 + TypeInfo.nfields]
    jge .cls_show_done
    test r15d, r15d
    jz .cls_show_first
    SBPUTS s_helpers, ` cs_buf_puts(b, \", \");`
.cls_show_first:
    imul rax, r15, Field_size
    add rax, [r14 + TypeInfo.fields]
    mov [rbp + .tmp], rax
    HNAME [rax + Field.type], s_show
    mov rcx, [rbp + .tmp]
    SBPF s_helpers, ` cs_buf_puts(b, \"%s: \"); %s(b, o->f%d, true);`, [rcx + Field.name], rax, r15
    inc r15d
    jmp .cls_show
.cls_show_done:
    SBPUTS s_helpers, ` cs_buf_putc(b, '}'); }\n`
    SBPF s_helpers, `static const void *const vtable_%d[] = {`, r12
    xor r15d, r15d
.cls_vt:
    cmp r15d, [r14 + TypeInfo.nvtable]
    jge .cls_vt_done
    mov rax, [r14 + TypeInfo.vtable]
    mov rax, [rax + r15 * 8]
    lea rcx, [s_zero]
    test rax, rax
    jz .cls_vt_put
    mov rcx, [rax + Func.cname]
.cls_vt_put:
    SBPF s_helpers, ` (const void *)%s,`, rcx
    inc r15d
    jmp .cls_vt
.cls_vt_done:
    SBPUTS s_helpers, ` 0 };\n`
    xor r15d, r15d
.cls_iface:
    cmp r15d, [r14 + TypeInfo.nifaces]
    jge .cls_ifaces_done
    mov rax, [r14 + TypeInfo.ifaces]
    mov rdi, [rax + r15 * 8]
    mov [rbp + .it], rdi
    call type_info
    mov [rbp + .ii], rax
    mov rcx, [rbp + .it]
    SBPF s_helpers, `static const void *const itab_%d_%d[] = {`, r12, [rcx + Type.id]
    mov qword [rbp + .k], 0
.cls_im:
    mov rcx, [rbp + .ii]
    mov eax, [rbp + .k]
    cmp eax, [rcx + TypeInfo.nmethods]
    jge .cls_im_done
    imul rax, rax, Method_size
    add rax, [rcx + TypeInfo.methods]
    mov rdx, [rax + Method.name]
    xor r8d, r8d                      ; impl
    xor ecx, ecx                      ; q
.cls_find:
    cmp ecx, [r14 + TypeInfo.nmethods]
    jge .cls_found
    imul rax, rcx, Method_size
    add rax, [r14 + TypeInfo.methods]
    cmp [rax + Method.name], rdx
    jne .cls_find_next
    movsxd r9, dword [rax + Method.slot]   ; slot >= 0 ? vtable[slot] : impl
    mov r8, [rax + Method.impl]
    test r9d, r9d
    js .cls_find_next
    mov r8, [r14 + TypeInfo.vtable]
    mov r8, [r8 + r9 * 8]
.cls_find_next:
    inc ecx
    jmp .cls_find
.cls_found:
    lea rcx, [s_zero]
    test r8, r8
    jz .cls_im_put
    mov rcx, [r8 + Func.cname]
.cls_im_put:
    SBPF s_helpers, ` (const void *)%s,`, rcx
    inc qword [rbp + .k]
    jmp .cls_im
.cls_im_done:
    SBPUTS s_helpers, ` 0 };\n`
    inc r15d
    jmp .cls_iface
.cls_ifaces_done:
    SBPF s_helpers, `static const cs_itab_entry itabs_%d[] = {`, r12
    xor r15d, r15d
.cls_itab:
    cmp r15d, [r14 + TypeInfo.nifaces]
    jge .cls_itabs_done
    mov rax, [r14 + TypeInfo.ifaces]
    mov rax, [rax + r15 * 8]
    mov eax, [rax + Type.id]
    SBPF s_helpers, ` { %d, itab_%d_%d },`, rax, r12, rax
    inc r15d
    jmp .cls_itab
.cls_itabs_done:
    SBPUTS s_helpers, ` { 0, 0 } };\n`
    mov rdi, [r14 + TypeInfo.parent]
    test rdi, rdi
    jz .cls_noparent
    call need
.cls_noparent:
    ; arguments right to left: the leak counter, then the parent's class
    lea rax, [s_empty]
    cmp byte [opt_leak_check], 0
    je .cls_nolive
    XFMT `, &cs_live_%d`, r12
.cls_nolive:
    mov [rbp + .tmp2], rax
    lea rax, [s_null]
    mov rcx, [r14 + TypeInfo.parent]
    test rcx, rcx
    jz .cls_parent_done
    XFMT `&cls_%d`, [rcx + Type.id]
.cls_parent_done:
    mov rcx, [rbx + Type.decl]
    SBPF s_helpers, `static const cs_class cls_%d = { %s, \"%s\", drop_%d, showobj_%d, vtable_%d, itabs_%d, %d, sizeof(T%d)%s };\n`, r12, rax, [rcx + TypeDecl.name], r12, r12, r12, r12, [r14 + TypeInfo.nifaces], r12, [rbp + .tmp2]
    jmp .finish

; ---- enums
.enum:
    mov rdi, rbx
    call type_info
    mov r14, rax
    mov rdi, rbx
    call type_is_boxed_enum
    test al, al
    jnz .boxed_enum
    LSBPUTS .eq, `return a == b;`
    LSBPUTS .hash, `return cs_hash_u64((uint64_t)v);`
    LSBPUTS .show, `switch (v) {`
    xor r15d, r15d
.plain_case:
    cmp r15d, [r14 + TypeInfo.ncases]
    jge .plain_done
    imul rax, r15, Case_size
    add rax, [r14 + TypeInfo.cases]
    LSBPF .show, ` case %d: cs_buf_puts(b, \"%s\"); break;`, r15, [rax + Case.name]
    inc r15d
    jmp .plain_case
.plain_done:
    LSBPUTS .show, ` }`
    jmp .finish
.boxed_enum:
    LSBPUTS .ret, `if (v && CS_RC(v) >= 0) CS_RC_INC(v); return v;`
    LSBPF .rel, `while (v && CS_RC(v) > 0 && CS_RC_DEC0(v)) { %s next_ = NULL; switch (v->tag) {`, r13
    LSBPUTS .eq, `if (a == b) return true; if (a->tag != b->tag) return false; switch (a->tag) {`
    LSBPUTS .hash, `uint64_t h = cs_hash_u64((uint64_t)v->tag + 1); switch (v->tag) {`
    LSBPUTS .show, `switch (v->tag) {`
    xor r15d, r15d                    ; i over the cases
.ecase:
    cmp r15d, [r14 + TypeInfo.ncases]
    jge .ecases_done
    imul rax, r15, Case_size
    add rax, [r14 + TypeInfo.cases]
    mov [rbp + .cas], rax
    LSBPF .rel, ` case %d:`, r15
    LSBPF .eq, ` case %d: return true`, r15
    LSBPF .hash, ` case %d:`, r15
    mov rax, [rbp + .cas]
    LSBPF .show, ` case %d: cs_buf_puts(b, \"%s\");`, r15, [rax + Case.name]
    mov rax, [rbp + .cas]
    cmp dword [rax + Case.nfields], 0
    je .ec_noparen
    LSBPUTS .show, ` cs_buf_putc(b, '(');`
.ec_noparen:
    ; a long chain (a list built from cases, a deep tree's spine) must not be released by a call per link
    mov qword [rbp + .tailf], -1
    mov rax, [rbp + .cas]
    xor ecx, ecx
.ec_tail:
    cmp ecx, [rax + Case.nfields]
    jge .ec_tail_done
    imul rdx, rcx, Field_size
    add rdx, [rax + Case.fields]
    cmp [rdx + Field.type], rbx
    jne .ec_tail_next
    mov [rbp + .tailf], rcx
.ec_tail_next:
    inc ecx
    jmp .ec_tail
.ec_tail_done:
    mov qword [rbp + .k], 0
.ec_field:
    mov rax, [rbp + .cas]
    mov ecx, [rbp + .k]
    cmp ecx, [rax + Case.nfields]
    jge .ec_fields_done
    imul rdx, rcx, Field_size
    add rdx, [rax + Case.fields]
    mov rdx, [rdx + Field.type]
    mov [rbp + .tmp], rdx             ; ft
    cmp ecx, [rbp + .tailf]
    jne .ec_not_tail
    LSBPF .rel, ` next_ = v->u.c%d.f%d;`, r15, [rbp + .k]
    jmp .ec_rel_done
.ec_not_tail:
    mov rdi, rdx
    call counted
    test al, al
    jz .ec_rel_done
    HNAME [rbp + .tmp], s_rel
    LSBPF .rel, ` %s(v->u.c%d.f%d);`, rax, r15, [rbp + .k]
.ec_rel_done:
    HNAME [rbp + .tmp], s_eq
    LSBPF .eq, ` && %s(a->u.c%d.f%d, b->u.c%d.f%d)`, rax, r15, [rbp + .k], r15, [rbp + .k]
    HNAME [rbp + .tmp], s_hash
    LSBPF .hash, ` h = cs_hash_u64(h ^ %s(v->u.c%d.f%d));`, rax, r15, [rbp + .k]
    cmp dword [rbp + .k], 0
    je .ec_first
    LSBPUTS .show, ` cs_buf_puts(b, \", \");`
.ec_first:
    HNAME [rbp + .tmp], s_show
    LSBPF .show, ` %s(b, v->u.c%d.f%d, true);`, rax, r15, [rbp + .k]
    inc qword [rbp + .k]
    jmp .ec_field
.ec_fields_done:
    mov rax, [rbp + .cas]
    cmp dword [rax + Case.nfields], 0
    je .ec_noclose
    LSBPUTS .show, ` cs_buf_putc(b, ')');`
.ec_noclose:
    LSBPUTS .rel, ` break;`
    LSBPUTS .eq, `;`
    LSBPUTS .hash, ` break;`
    LSBPUTS .show, ` break;`
    mov rax, [rbp + .cas]
    cmp dword [rax + Case.nfields], 0
    jne .ec_next
    SBPF s_protos, `static T%d T%d_c%d;\n`, r12, r12, r15
    SBPF s_helpers, `static T%d T%d_c%d = { -1, %d };\n`, r12, r12, r15, r15
.ec_next:
    inc r15d
    jmp .ecase
.ecases_done:
    LSBPF .rel, ` } cs_small_free(v, sizeof(T%d)); v = next_; }`, r12
    LSBPUTS .eq, ` } return false;`
    LSBPUTS .hash, ` } return h;`
    LSBPUTS .show, ` }`
    ; fall through to .finish

; ---- the functions themselves
.finish:
    cmp byte [rbp + .m], 0
    je .fin_nocount
    LSBSTR .ret
    SBPF s_helpers, `static %s ret_%d(%s v) { %s }\n`, r13, r12, r13, rax
    LSBSTR .rel
    SBPF s_helpers, `static void rel_%d(%s v) { %s }\n`, r12, r13, rax
    SBPF s_helpers, `static void tr_%d(void *p) { ret_%d(*(%s *)p); }\nstatic void tl_%d(void *p) { rel_%d(*(%s *)p); }\n`, r12, r12, r13, r12, r12, r13
.fin_nocount:
    LSBSTR .eq
    SBPF s_helpers, `static bool eq_%d(%s a, %s b) { %s }\n`, r12, r13, r13, rax
    LSBSTR .hash
    SBPF s_helpers, `static uint64_t hash_%d(%s v) { %s }\n`, r12, r13, rax
    LSBSTR .show
    SBPF s_helpers, `static void show_%d(cs_buf *b, %s v, bool q) { (void)q; %s }\n`, r12, r13, rax
    cmp byte [rbp + .cmp], 0
    je .fin_nocmp
    LSBSTR .cm
    SBPF s_helpers, `static int cmp_%d(%s a, %s b) { %s }\nstatic int tc_%d(const void *a, const void *b) { return cmp_%d(*(%s const *)a, *(%s const *)b); }\n`, r12, r13, r13, rax, r12, r12, r13, r13
.fin_nocmp:
    SBPF s_helpers, `static bool te_%d(const void *a, const void *b) { return eq_%d(*(%s const *)a, *(%s const *)b); }\n`, r12, r12, r13, r13
    SBPF s_helpers, `static uint64_t th_%d(const void *a) { return hash_%d(*(%s const *)a); }\n`, r12, r12, r13
    SBPF s_helpers, `static void ts_%d(cs_buf *b, const void *a, bool q) { show_%d(b, *(%s const *)a, q); }\n`, r12, r12, r13
    ; td_N's arguments right to left: tc, tl, tr
    lea rax, [s_zero]
    cmp byte [rbp + .cmp], 0
    je .fin_tc
    XFMT `tc_%d`, r12
.fin_tc:
    mov [rbp + .tmp3], rax
    lea rax, [s_zero]
    cmp byte [rbp + .m], 0
    je .fin_tl
    XFMT `tl_%d`, r12
.fin_tl:
    mov [rbp + .tmp2], rax
    lea rax, [s_zero]
    cmp byte [rbp + .m], 0
    je .fin_tr
    XFMT `tr_%d`, r12
.fin_tr:
    SBPF s_helpers, `static const cs_tdesc td_%d = { sizeof(%s), %s, %s, te_%d, th_%d, ts_%d, %s };\n`, r12, r13, rax, [rbp + .tmp2], r12, r12, r12, [rbp + .tmp3]
    UNFRAME

section .rodata
s_show_int:     db "cs_show_int(b, (int64_t)v);", 0
s_show_u64:     db "cs_show_u64(b, v);", 0
s_mutex:        db "mutex", 0
s_atomic:       db "atomic", 0
s_close_paren:  db " cs_buf_putc(b, ')');", 0
s_close_brace:  db " cs_buf_putc(b, '}');", 0
s_a:            db "a", 0
s_b:            db "b", 0
s_x_v:          db "x->v", 0
s_star:         db "*", 0
s_return_r:     db "return r;", 0
align 8
; gen_helpers' case for each kind
gh_cases:
    dq gen_helpers.default      ; TY_ERROR
    dq gen_helpers.default      ; TY_VOID
    dq gen_helpers.bool         ; TY_BOOL
    dq gen_helpers.int          ; TY_INT
    dq gen_helpers.int          ; TY_I8
    dq gen_helpers.int          ; TY_I16
    dq gen_helpers.int          ; TY_I32
    dq gen_helpers.int          ; TY_U8
    dq gen_helpers.int          ; TY_U16
    dq gen_helpers.int          ; TY_U32
    dq gen_helpers.int          ; TY_U64
    dq gen_helpers.float        ; TY_FLOAT
    dq gen_helpers.float        ; TY_F32
    dq gen_helpers.char         ; TY_CHAR
    dq gen_helpers.string       ; TY_STRING
    dq gen_helpers.list         ; TY_LIST
    dq gen_helpers.map          ; TY_MAP
    dq gen_helpers.map          ; TY_SET
    dq gen_helpers.tuple        ; TY_TUPLE
    dq gen_helpers.opt          ; TY_OPT
    dq gen_helpers.func         ; TY_FUNC
    dq gen_helpers.stream       ; TY_STREAM
    dq gen_helpers.range        ; TY_RANGE
    dq gen_helpers.struct       ; TY_STRUCT
    dq gen_helpers.class        ; TY_CLASS
    dq gen_helpers.enum         ; TY_ENUM
    dq gen_helpers.iface        ; TY_INTERFACE
    dq gen_helpers.default      ; TY_PARAM
    dq gen_helpers.default      ; TY_NONE
    dq gen_helpers.default      ; TY_EMPTY_LIST
    dq gen_helpers.default      ; TY_EMPTY_BRACES
    dq gen_helpers.mutex        ; TY_MUTEX
    dq gen_helpers.atomic       ; TY_ATOMIC
    dq gen_helpers.foreign      ; TY_FOREIGN
    dq gen_helpers.py           ; TY_PY
    dq gen_helpers.weak         ; TY_WEAK
%if ($ - gh_cases) != (TY_WEAK + 1) * 8
    %error "gh_cases does not cover every TyKind"
%endif
section .text

; ======================================================================== expressions

; Sets of expression kinds, as bit masks over CEKind (every kind is below 64).
%define BIT(k) (1 << (k))
%define LIT_KINDS   (BIT(CE_INT) | BIT(CE_FLOAT) | BIT(CE_BOOL) | BIT(CE_NONE) | BIT(CE_STR))
%define WRAP_KINDS  (BIT(CE_FIELD) | BIT(CE_TUPLE_GET) | BIT(CE_OPT_GET) | BIT(CE_ENUM_GET) | BIT(CE_UPCAST) | BIT(CE_DOWNCAST))
%define CALL_KINDS  (BIT(CE_CALL) | BIT(CE_CALL_VIRT) | BIT(CE_CALL_IFACE) | BIT(CE_CALL_CLOSURE) | BIT(CE_BLOCK))

; KIND_IN reg, mask: CF = 1 when the kind in reg (a 64-bit register holding a
; zero-extended kind) is in the set. Uses r11.
%macro KIND_IN 2
    mov r11, %2
    bt r11, %1
%endmacro

; static bool chk(CExpr *e)
;   An obligation is tested at run time unless it was proved (or --checked asks for every test anyway).
chk:
    xor eax, eax
    cmp byte [rdi + CExpr.checked], 0
    je .done
    mov al, 1
    cmp byte [rdi + CExpr.proved], 0
    je .done
    mov al, [opt_checked]
.done:
    ret

; static bool par_chk(CExpr *e)
;   In a parallel task: the index must stay in the pass's own stripe, unless that was proved.
par_chk:
    xor eax, eax
    cmp byte [rdi + CExpr.par_check], 0
    je .done
    mov al, 1
    cmp byte [rdi + CExpr.par_proved], 0
    je .done
    mov al, [opt_checked]
.done:
    ret

; static const char *cv(CVar *v): the C name of a variable ("(*name)" for a ref)
cv:
    mov rax, [rdi + CVar.cname]
    cmp byte [rdi + CVar.is_ref], 0
    jne .ref
    ret
.ref:
    sub rsp, 8
    XFMT "(*%s)", rax
    add rsp, 8
    ret

; static bool is_lit(CExpr *e)
is_lit:
    mov ecx, [rdi + CExpr.kind]
    KIND_IN rcx, LIT_KINDS
    setc al
    ret

; static bool is_path(CExpr *e): a literal, a variable, or a part of a path
is_path:
    mov ecx, [rdi + CExpr.kind]
    KIND_IN rcx, LIT_KINDS | BIT(CE_VAR)
    jc .yes
    KIND_IN rcx, WRAP_KINDS
    jc .part
    cmp ecx, CE_INDEX
    je .index
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret
.part:
    mov rdi, [rdi + CExpr.a]
    jmp is_path                       ; tail call
.index:
    push rbx
    mov rbx, rdi
    mov rdi, [rbx + CExpr.a]
    call is_path
    test al, al
    jz .index_done
    mov rdi, [rbx + CExpr.b]
    call is_path
.index_done:
    pop rbx
    ret

; static char *none_x(Type *t): `none` of an optional type   rbx = t, r12d = is pointer
none_x:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    call type_opt_is_pointer
    mov r12d, eax
    mov rdi, rbx
    call ctype
    test r12b, r12b
    jz .struct
    XFMT "((%s)NULL)", rax
    jmp .done
.struct:
    XFMT "((%s){0})", rax
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static char *lit_x(CExpr *e): the C text of a literal   rbx = e, r12 = e->type
lit_x:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, [rbx + CExpr.type]
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INT
    je .int
    cmp eax, CE_FLOAT
    je .float
    cmp eax, CE_BOOL
    je .bool
    cmp eax, CE_NONE
    je .none
    cmp eax, CE_STR
    je .str
.zero:
    lea rax, [s_zero]
    jmp .done
.int:
    mov eax, [r12 + Type.kind]
    cmp eax, TY_INT
    je .int64
    cmp eax, TY_U64
    je .u64
    cmp eax, TY_ERROR
    je .zero
    mov rdi, r12
    call ctype
    XFMT "((%s)%lldLL)", rax, [rbx + CExpr.ival]
    jmp .done
.int64:
    mov rax, [rbx + CExpr.ival]
    mov rcx, 0x8000000000000000
    cmp rax, rcx
    je .int64_min
    XFMT "INT64_C(%lld)", rax
    jmp .done
.int64_min:
    lea rax, [s_int64_min]
    jmp .done
.u64:
    XFMT "UINT64_C(%llu)", [rbx + CExpr.ival]
    jmp .done
.float:
    movsd xmm0, [rbx + CExpr.fval]
    ucomisd xmm0, xmm0
    jp .nan
    movapd xmm1, xmm0                 ; d - d is NaN only for an infinity
    subsd xmm1, xmm0
    ucomisd xmm1, xmm1
    jp .inf
    lea rdi, [fmt_hexfloat]           ; xfmt("%a", d)
    mov eax, 1
    call xfmt
    jmp .float_type
.nan:
    lea rax, [s_nan]
    jmp .float_type
.inf:
    lea rax, [s_inf]
    xorpd xmm1, xmm1
    ucomisd xmm0, xmm1
    ja .float_type
    lea rax, [s_minus_inf]
.float_type:
    cmp r12, [t_f32]
    jne .done
    XFMT "((float)%s)", rax
    jmp .done
.bool:
    lea rax, [s_true]
    cmp qword [rbx + CExpr.ival], 0
    jne .done
    lea rax, [s_false]
    jmp .done
.none:
    mov rdi, r12
    call none_x
    jmp .done
.str:
    mov rdi, [rbx + CExpr.sval]
    mov esi, [rbx + CExpr.slen]
    call strlit
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

section .rodata
fmt_hexfloat:   db "%a", 0
s_nan:          db "NAN", 0
s_inf:          db "INFINITY", 0
s_minus_inf:    db "(-INFINITY)", 0
s_lo:           db "lo", 0
s_hi:           db "hi", 0
section .text

; static char *peek(CExpr *e): a borrowed look at a path: no reference is taken.
;   rbx = e, r12 = l, r13 = i / idx, r14d = loc, r15 = scratch
peek:
    FRAME 8
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    KIND_IN rax, LIT_KINDS
    jc .lit
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_TUPLE_GET
    je .tuple_get
    cmp eax, CE_OPT_GET
    je .opt_get
    cmp eax, CE_ENUM_GET
    je .enum_get
    cmp eax, CE_UPCAST
    je .cast
    cmp eax, CE_DOWNCAST
    je .cast
    cmp eax, CE_INDEX
    je .index
    lea rax, [s_zero]
    UNFRAME
.lit:
    call lit_x
    UNFRAME
.var:
    mov rdi, [rbx + CExpr.var]
    call cv
    UNFRAME
.field:
    mov rdi, [rbx + CExpr.a]
    call peek
    mov rcx, [rbx + CExpr.a]
    mov rcx, [rcx + CExpr.type]
    cmp dword [rcx + Type.kind], TY_CLASS
    jne .dot_f
    XFMT "%s->f%d", rax, [rbx + CExpr.index]
    UNFRAME
.dot_f:
    XFMT "%s.f%d", rax, [rbx + CExpr.index]
    UNFRAME
.tuple_get:
    mov rcx, [rbx + CExpr.a]
    mov rcx, [rcx + CExpr.type]
    cmp dword [rcx + Type.kind], TY_RANGE
    jne .field_tuple
    mov rdi, [rbx + CExpr.a]
    call peek
    lea rcx, [s_lo]
    lea rdx, [s_hi]
    cmp dword [rbx + CExpr.index], 0
    cmovne rcx, rdx
    XFMT "%s.%s", rax, rcx
    UNFRAME
.field_tuple:
    mov rdi, [rbx + CExpr.a]
    call peek
    jmp .dot_f
.opt_get:
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call type_opt_is_pointer
    mov r12d, eax
    mov rdi, [rbx + CExpr.a]
    call peek
    test r12b, r12b
    jnz .out
    XFMT "%s.v", rax
.out:
    UNFRAME
.enum_get:
    mov rdi, [rbx + CExpr.a]
    call peek
    XFMT "%s->u.c%d.f%d", rax, [rbx + CExpr.index], [rbx + CExpr.index2]
    UNFRAME
.cast:
    mov rdi, [rbx + CExpr.a]          ; arguments right to left
    call peek
    mov r12, rax
    mov rdi, [rbx + CExpr.type]
    call ctype
    XFMT "((%s)%s)", rax, r12
    UNFRAME
.index:
    mov rdi, [rbx + CExpr.a]
    call peek
    mov r12, rax                      ; l
    mov rdi, [rbx + CExpr.b]
    call peek
    mov r13, rax                      ; i
    LOCID rbx + CExpr.loc
    mov r14d, eax                     ; loc
    mov rdi, rbx
    call chk
    mov r15d, eax
    cmp dword [rbx + CExpr.index2], 0
    je .from_start
    test r15b, r15b
    jz .end_plain
    XFMT "cs_idx_end(%s, %s->len, %d)", r13, r12, r14
    mov r13, rax
    jmp .stripe
.end_plain:
    XFMT "(%s->len - %s)", r12, r13
    mov r13, rax
    jmp .stripe
.from_start:
    test r15b, r15b
    jz .stripe
    call .is_str
    lea rcx, [s_false]
    lea rdx, [s_true]
    test al, al
    cmovnz rcx, rdx
    XFMT "cs_idx(%s, %s->len, %d, %s)", r13, r12, r14, rcx
    mov r13, rax
.stripe:
    mov rdi, rbx
    call par_chk
    test al, al
    jz .access
    mov rdi, [rbx + CExpr.c]          ; arguments right to left
    call ex
    mov r15, rax
    mov rdi, [rbx + CExpr.var]
    call cv
    XFMT "cs_stripe(%s, %s, %s, %d)", r13, rax, r15, r14
    mov r13, rax
.access:
    call .is_str
    test al, al
    jz .list
    XFMT "%s->d[%s]", r12, r13
    UNFRAME
.list:
    mov rdi, [rbx + CExpr.type]
    call ctype
    XFMT "((%s *)%s->data)[%s]", rax, r12, r13
    UNFRAME
; al = (e->a->type == t_string); a leaf, rbx = e
.is_str:
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp rax, [t_string]
    sete al
    ret

; static char *wrap(Type *rt, Seq *q, char *value)
;   The value with q's statements before (and after) it, as a statement expression.
;   rbx = rt, r12 = q, r13 = value, r14 = r
wrap:
    FRAME 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rax, rdx
    mov rcx, [r12 + Seq.pre + SB.len]
    or rcx, [r12 + Seq.post + SB.len]
    jz .out
    cmp rbx, [t_void]
    jne .value
    lea rdi, [r12 + Seq.post]
    call sb_str
    mov r14, rax
    lea rdi, [r12 + Seq.pre]
    call sb_str
    XFMT "({ %s %s; %s })", rax, r13, r14
    jmp .out
.value:
    cmp qword [r12 + Seq.post + SB.len], 0
    jne .with_post
    lea rdi, [r12 + Seq.pre]
    call sb_str
    XFMT "({ %s %s; })", rax, r13
    jmp .out
.with_post:
    call tmpn
    mov r14, rax
    lea rdi, [r12 + Seq.post]         ; arguments right to left
    call sb_str
    mov r15, rax
    mov rdi, rbx
    call ctype
    mov rbx, rax
    lea rdi, [r12 + Seq.pre]
    call sb_str
    XFMT "({ %s %s %s = %s; %s %s; })", rax, rbx, r14, r13, r15, r14
.out:
    UNFRAME

; the intrinsics that only look at their operands (all below 64)
%define PURE_INTRS (BIT(I_LEN) | BIT(I_LIST_CONCAT) | BIT(I_LIST_REPEAT) | BIT(I_LIST_CONTAINS) | BIT(I_STR_CONCAT) | BIT(I_STR_CONTAINS) | \
    BIT(I_STR_DECODE) | BIT(I_STR_CHARLEN) | BIT(I_STR_FROM_BYTES) | BIT(I_STR_BYTES) | BIT(I_STR_FROM_CHAR) | \
    BIT(I_MAP_HAS) | BIT(I_MAP_GETOPT) | BIT(I_MAP_CAP) | BIT(I_MAP_LIVE) | BIT(I_MAP_KEY_AT) | BIT(I_MAP_VAL_AT) | \
    BIT(I_RANGE_HAS) | BIT(I_PARSE_INT) | BIT(I_PARSE_FLOAT) | BIT(I_ABS) | BIT(I_CMATH))

; static bool has_effects(CExpr *e): can working this out change a variable or
;   anything reachable from one?   rbx = e, r12d = i
has_effects:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    test rdi, rdi
    jz .no
    mov ecx, [rbx + CExpr.kind]
    KIND_IN rcx, CALL_KINDS
    jc .yes
    cmp ecx, CE_INTR
    jne .parts
    mov eax, [rbx + CExpr.op]         ; an intrinsic outside this set changes something
    cmp eax, 64
    jae .yes
    mov r11, PURE_INTRS
    bt r11, rax
    jnc .yes
.parts:
    mov rdi, [rbx + CExpr.a]
    call has_effects
    test al, al
    jnz .yes
    mov rdi, [rbx + CExpr.b]
    call has_effects
    test al, al
    jnz .yes
    mov rdi, [rbx + CExpr.c]
    call has_effects
    test al, al
    jnz .yes
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .no
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12 * 8]
    call has_effects
    test al, al
    jnz .yes
    inc r12d
    jmp .args
.yes:
    mov eax, 1
    jmp .done
.no:
    xor eax, eax
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void seq_own(Seq *q, const char *cname, Type *t): q's post releases cname
;   rbx = cname, r12 = t
seq_own:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rsi
    mov r12, rdx
    add rdi, Seq.owned
    mov esi, EVar_size
    call vslot
    mov [rax + EVar.cname], rbx
    mov [rax + EVar.type], r12
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void scope_add_seq(Seq *q, int from)
;   q's temporaries from `from` on are released if what follows leaves early.
;   rbx = q, r12d = i
scope_add_seq:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
.loop:
    cmp r12d, [rbx + Seq.owned + VEC_LEN]
    jge .done
    movsxd rax, r12d
    shl rax, 4                        ; * EVar_size
    add rax, [rbx + Seq.owned + VEC_DATA]
    mov rdi, [rax + EVar.cname]
    mov rsi, [rax + EVar.type]
    call scope_add
    inc r12d
    jmp .loop
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; SCOPE_SEQ q, from: push_escope(0, 0); scope_add_seq(q, from)   (q: an address expression)
%macro SCOPE_SEQ 2
    xor edi, edi
    xor esi, esi
    call push_escope
    lea rdi, [%1]
    mov esi, %2
    call scope_add_seq
%endmacro

; POP_SCOPE: pop_escope(false)
%macro POP_SCOPE 0
    xor edi, edi
    call pop_escope
%endmacro

; static bool can_leave(CExpr *e): can working out e leave early (it holds a block
;   that returns: `try`)?   rbx = e, r12d = i
can_leave:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    test rdi, rdi
    jz .no
    cmp dword [rbx + CExpr.kind], CE_BLOCK
    jne .parts
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call stmts_leave
    test al, al
    jnz .yes
.parts:
    mov rdi, [rbx + CExpr.a]
    call can_leave
    test al, al
    jnz .yes
    mov rdi, [rbx + CExpr.b]
    call can_leave
    test al, al
    jnz .yes
    mov rdi, [rbx + CExpr.c]
    call can_leave
    test al, al
    jnz .yes
    xor r12d, r12d
.args:
    cmp r12d, [rbx + CExpr.nargs]
    jge .no
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12 * 8]
    call can_leave
    test al, al
    jnz .yes
    inc r12d
    jmp .args
.yes:
    mov eax, 1
    jmp .done
.no:
    xor eax, eax
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static bool stmts_leave(CStmt **ss, int n): does one of them return (or hold
;   something that can leave early)?   rbx = ss, r12d = n, r13d = i, r14 = s
stmts_leave:
    FRAME 8
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.stmt:
    cmp r13d, r12d
    jge .no
    mov r14, [rbx + r13 * 8]
    mov eax, [r14 + CStmt.kind]
    cmp eax, CS_RETURN
    je .yes
    cmp eax, CS_TAILCALL
    je .yes
    mov rdi, [r14 + CStmt.e]
    call can_leave
    test al, al
    jnz .yes
    mov rdi, [r14 + CStmt.target]
    call can_leave
    test al, al
    jnz .yes
    mov rdi, [r14 + CStmt.msg]
    call can_leave
    test al, al
    jnz .yes
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call stmts_leave
    test al, al
    jnz .yes
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call stmts_leave
    test al, al
    jnz .yes
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call stmts_leave
    test al, al
    jnz .yes
    inc r13d
    jmp .stmt
.yes:
    mov eax, 1
    UNFRAME
.no:
    xor eax, eax
    UNFRAME

; static bool is_quiet_path(CExpr *e): a path that can be read without any test that
;   might stop the program.   rbx = e
is_quiet_path:
    push rbx
    mov rbx, rdi
    mov ecx, [rbx + CExpr.kind]
    cmp ecx, CE_VAR
    je .yes
    KIND_IN rcx, WRAP_KINDS
    jc .part
    cmp ecx, CE_INDEX
    jne .no
    call chk
    test al, al
    jnz .no
    mov rdi, rbx
    call par_chk
    test al, al
    jnz .no
    mov rdi, [rbx + CExpr.a]
    call is_quiet_path
    test al, al
    jz .no
    mov rdi, [rbx + CExpr.b]
    call is_lit
    test al, al
    jnz .yes
    mov rdi, [rbx + CExpr.b]
    call is_quiet_path
    jmp .done
.part:
    mov rdi, [rbx + CExpr.a]
    call is_quiet_path
    jmp .done
.yes:
    mov eax, 1
    jmp .done
.no:
    xor eax, eax
.done:
    pop rbx
    ret

; static void borrow_all(CExpr **es, int n, char **codes, Seq *q)
;   Works out operands left to right for a use that only looks at them. Paths after
;   the last operand that has an effect are read in place.
;   rbx = es, r12d = n, r13 = codes, r14 = q, r15d = i
borrow_all:
    FRAME 40
.last   equ -48
.eff    equ -56
.e      equ -64
.t      equ -72
.x      equ -80
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov r14, rcx
    mov qword [rbp + .last], -1
    mov qword [rbp + .eff], -1
    xor r15d, r15d
.scan:
    cmp r15d, r12d
    jge .scanned
    mov rdi, [rbx + r15 * 8]
    call is_path
    test al, al
    jnz .scan_path
    mov [rbp + .last], r15
.scan_path:
    mov rdi, [rbx + r15 * 8]
    call has_effects
    test al, al
    jz .scan_next
    mov [rbp + .eff], r15
.scan_next:
    inc r15d
    jmp .scan
.scanned:
    xor edi, edi
    xor esi, esi
    call push_escope
    xor r15d, r15d
.each:
    cmp r15d, r12d
    jge .done
    mov rdi, [rbx + r15 * 8]
    mov [rbp + .e], rdi
    call is_lit
    test al, al
    jz .not_lit
    mov rdi, [rbp + .e]
    call lit_x
    jmp .store
.not_lit:
    cmp r15d, [rbp + .last]
    jg .peek
    cmp r15d, [rbp + .eff]
    jle .temp
    mov rdi, [rbp + .e]
    mov rdi, [rdi + CExpr.type]
    call counted
    test al, al
    jz .temp
    mov rdi, [rbp + .e]
    call is_quiet_path
    test al, al
    jz .temp
.peek:
    mov rdi, [rbp + .e]
    call peek
    jmp .store
.temp:
    call tmpn
    mov [rbp + .t], rax
    mov rdi, [rbp + .e]               ; arguments right to left
    call ex
    mov [rbp + .x], rax
    mov rdi, [rbp + .e]
    mov rdi, [rdi + CExpr.type]
    call ctype
    lea rcx, [r14 + Seq.pre]
    SBPF rcx, "%s %s = %s; ", rax, [rbp + .t], [rbp + .x]
    mov rdi, [rbp + .e]
    mov rdi, [rdi + CExpr.type]
    call counted
    test al, al
    jz .no_post
    mov rdi, [rbp + .e]
    mov rdi, [rdi + CExpr.type]
    mov rsi, [rbp + .t]
    call release_s
    lea rcx, [r14 + Seq.post]
    SBPF rcx, "%s ", rax
    mov rdi, r14
    mov rsi, [rbp + .t]
    mov rdx, [rbp + .e]
    mov rdx, [rdx + CExpr.type]
    call seq_own
.no_post:
    mov rsi, [rbp + .e]
    mov rsi, [rsi + CExpr.type]
    mov rdi, [rbp + .t]
    call scope_add
    mov rax, [rbp + .t]
.store:
    mov [r13 + r15 * 8], rax
    inc r15d
    jmp .each
.done:
    xor edi, edi
    call pop_escope
    UNFRAME

; static char *borrow1(CExpr *e, Seq *q)
borrow1:
    sub rsp, 24
    mov [rsp], rdi                    ; es = &e, codes = &c
    mov rcx, rsi
    mov rdi, rsp
    mov esi, 1
    lea rdx, [rsp + 8]
    call borrow_all
    mov rax, [rsp + 8]
    add rsp, 24
    ret

; static char *addr_of(CExpr *e, Seq *q): an addressable copy of a borrowed operand
;   rbx = e, r12 = q, r13 = t, r14 = the value
addr_of:
    FRAME 8
    mov rbx, rdi
    mov r12, rsi
    call tmpn
    mov r13, rax
    mov rdi, rbx
    call is_path
    test al, al
    jz .owned
    mov rdi, rbx                      ; arguments right to left
    call peek
    mov r14, rax
    mov rdi, [rbx + CExpr.type]
    call ctype
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "%s %s = %s; ", rax, r13, r14
    jmp .done
.owned:
    mov rdi, rbx
    call ex
    mov r14, rax
    mov rdi, [rbx + CExpr.type]
    call ctype
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "%s %s = %s; ", rax, r13, r14
    mov rdi, [rbx + CExpr.type]
    call counted
    test al, al
    jz .done
    mov rdi, [rbx + CExpr.type]
    mov rsi, r13
    call release_s
    lea rcx, [r12 + Seq.post]
    SBPF rcx, "%s ", rax
    mov rdi, r12
    mov rsi, r13
    mov rdx, [rbx + CExpr.type]
    call seq_own
.done:
    XFMT "&%s", r13
    UNFRAME

; static bool through_object(CExpr *p): does the place lie in a global or behind an object?
through_object:
.loop:
    mov eax, [rdi + CExpr.kind]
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
    jmp .yes
.field:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    je .yes
.down:
    mov rdi, [rdi + CExpr.a]
    jmp .loop
.var:
    mov rax, [rdi + CExpr.var]
    movzx eax, byte [rax + CVar.is_global]
    ret
.yes:
    mov eax, 1
    ret

; static bool is_place(CExpr *p): can the expression be written to?
is_place:
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_VAR
    je .yes
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .index
    cmp eax, CE_MAP_GET
    je .down
    cmp eax, CE_TUPLE_GET
    je .down
    cmp eax, CE_OPT_GET
    je .down
    xor eax, eax
    ret
.field:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    je .yes
    jmp .down
.index:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .no
.down:
    mov rdi, [rdi + CExpr.a]
    jmp is_place
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static char *lv(CExpr *p, Seq *q)
;   The C lvalue for a place that is about to be changed. Storage shared with other
;   values is made private first; those statements go to q->pre.
;   rbx = p, r12 = q, r13 = l / m, r14 = i / k, r15d = loc
lv:
    FRAME 32
.slot   equ -48
.x      equ -56
.y      equ -64
.qm     equ -72           ; q's owned temporaries before this place's base
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_TUPLE_GET
    je .tuple_get
    cmp eax, CE_OPT_GET
    je .opt_get
    cmp eax, CE_INDEX
    je .index
    cmp eax, CE_MAP_GET
    je .map_get
    lea rax, [s_null_lvalue]
    UNFRAME
.var:
    mov rdi, [rbx + CExpr.var]
    call cv
    UNFRAME
.field:
    mov rdi, [rbx + CExpr.a]
    mov rax, [rdi + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    jne .tuple_get
    mov rsi, r12
    call borrow1
    XFMT "%s->f%d", rax, [rbx + CExpr.index]
    UNFRAME
.tuple_get:
    mov rdi, [rbx + CExpr.a]
    mov rsi, r12
    call lv
    XFMT "%s.f%d", rax, [rbx + CExpr.index]
    UNFRAME
.opt_get:
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call type_opt_is_pointer
    mov r13d, eax
    mov rdi, [rbx + CExpr.a]
    mov rsi, r12
    call lv
    test r13b, r13b
    jnz .out
    XFMT "%s.v", rax
.out:
    UNFRAME
.index:
    mov eax, [r12 + Seq.owned + VEC_LEN]
    mov [rbp + .qm], rax
    mov rdi, [rbx + CExpr.a]
    mov rsi, r12
    call lv
    mov r13, rax                      ; l
    call tmpn
    mov r14, rax                      ; i
    LOCID rbx + CExpr.loc
    mov r15d, eax                     ; loc
    SCOPE_SEQ r12, [rbp + .qm]        ; released if the index leaves early
    mov rdi, [rbx + CExpr.b]
    call ex
    mov [rbp + .x], rax
    POP_SCOPE
    mov rax, [rbp + .x]
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "int64_t %s = %s; ", r14, rax
    mov rax, [rbx + CExpr.a]          ; a variable whose storage is never shared needs no test
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .cow
    mov rax, [rax + CExpr.var]
    cmp byte [rax + CVar.unique], 0
    jne .no_cow
.cow:
    cmp byte [rbx + CExpr.no_cow], 0
    jne .no_cow
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    mov rdi, [rax + Type.elem]
    call td
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "cs_list_unique(&%s, %s); ", r13, rax
.no_cow:
    mov rdi, rbx
    call par_chk
    test al, al
    jz .no_stripe
    mov rdi, [rbx + CExpr.c]          ; arguments right to left
    call ex
    mov [rbp + .x], rax
    mov rdi, [rbx + CExpr.var]
    call cv
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "cs_stripe(%s, %s, %s, %d); ", r14, rax, [rbp + .x], r15
.no_stripe:
    mov rdi, rbx
    call chk
    cmp dword [rbx + CExpr.index2], 0
    je .from_start
    test al, al
    jz .end_plain
    XFMT "cs_idx_end(%s, %s->len, %d)", r14, r13, r15
    jmp .end_set
.end_plain:
    XFMT "%s->len - %s", r13, r14
.end_set:
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "%s = %s; ", r14, rax
    jmp .access
.from_start:
    test al, al
    jz .access
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "cs_idx(%s, %s->len, %d, false); ", r14, r13, r15
.access:
    mov rdi, [rbx + CExpr.type]
    call ctype
    XFMT "((%s *)%s->data)[%s]", rax, r13, r14
    UNFRAME
.map_get:
    mov eax, [r12 + Seq.owned + VEC_LEN]
    mov [rbp + .qm], rax
    mov rdi, [rbx + CExpr.a]
    mov rsi, r12
    call lv
    mov r13, rax                      ; m
    mov r15, [rbx + CExpr.a]
    mov r15, [r15 + CExpr.type]       ; mt
    call tmpn
    mov r14, rax                      ; k
    call tmpn
    mov [rbp + .slot], rax
    SCOPE_SEQ r12, [rbp + .qm]        ; released if the key leaves early
    mov rdi, [rbx + CExpr.b]
    call ex
    mov [rbp + .x], rax
    POP_SCOPE
    mov rdi, [r15 + Type.elem]
    call ctype
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "%s %s = %s; ", rax, r14, [rbp + .x]
    mov rdi, r15
    call map_tds
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "cs_map_unique(&%s, %s); ", r13, rax
    mov rdi, [r15 + Type.elem]        ; arguments right to left
    mov rsi, r14
    call release_s
    mov [rbp + .x], rax
    LOCID rbx + CExpr.loc
    mov [rbp + .y], rax
    mov rdi, r15
    call map_tds
    mov rbx, rax
    mov rdi, [r15 + Type.val]
    call ctype
    lea rcx, [r12 + Seq.pre]
    SBPF rcx, "%s *%s = cs_map_get(%s, &%s, %s, %d); %s ", rax, [rbp + .slot], r13, r14, rbx, [rbp + .y], [rbp + .x]
    XFMT "(*%s)", [rbp + .slot]
    UNFRAME

section .rodata
s_null_lvalue:  db "(*(int64_t *)0)", 0
section .text

; static const char *fnptr_cast(Type *ret, const char *first, CExpr **args, int from,
;                               int nargs, bool *refs)
;   The cast of a function pointer to the type of the call: "(R (*)(first, A1, A2))".
;   rbx = ret / i, r12 = args, r13d = nargs, r14 = refs, r15 = the SB b at [rbp+.b]
fnptr_cast:
    FRAME 32
.b      equ -64
.from   equ -72
    mov [rbp + .from], rcx
    mov rbx, rdi
    mov r12, rdx
    mov r13d, r8d
    mov r14, r9
    mov r15, rsi                      ; first
    SB_ZERO .b
    mov rdi, rbx
    call ctype
    LSBPF .b, "(%s (*)(%s", rax, r15
    movsxd rbx, dword [rbp + .from]
.arg:
    cmp ebx, r13d
    jge .done
    lea r15, [s_empty]
    test r14, r14
    jz .no_ref
    cmp byte [r14 + rbx], 0
    je .no_ref
    lea r15, [s_sp_star]
.no_ref:
    mov rax, [r12 + rbx * 8]
    mov rdi, [rax + CExpr.type]
    call ctype
    LSBPF .b, ", %s%s", rax, r15
    inc ebx
    jmp .arg
.done:
    LSBPUTS .b, "))"
    mov rdi, [rbp + .b + SB.data]
    mov rsi, [rbp + .b + SB.len]
    call xstrndup
    UNFRAME

section .rodata
s_sp_star:      db " *", 0
section .text

; static void need_thunk(Func *f)
;   A function used as a value gets a thunk with the closure calling convention and a
;   static closure clo_<id> (once).   rbx = f, r12d = i, [rbp+.b] = SB b
need_thunk:
    FRAME 24
.b      equ -64
    mov rbx, rdi
    xor r12d, r12d
.seen:
    cmp r12d, [thunks + VEC_LEN]
    jge .new
    mov rax, [thunks + VEC_DATA]
    cmp [rax + r12 * 8], rbx
    je .out
    inc r12d
    jmp .seen
.new:
    lea rdi, [thunks]
    mov rsi, rbx
    call vpush8
    SB_ZERO .b
    mov rdi, [rbx + Func.ret]
    call ctype
    LSBPF .b, "static %s thunk_%d(cs_closure *self_", rax, [rbx + Func.id]
    xor r12d, r12d
.param:
    cmp r12d, [rbx + Func.nparams]
    jge .params_done
    mov rax, [rbx + Func.params]
    mov rax, [rax + r12 * 8]
    mov rdi, [rax + CVar.type]
    call ctype
    LSBPF .b, ", %s a%d", rax, r12
    inc r12d
    jmp .param
.params_done:
    lea rax, [s_return_sp]
    lea rcx, [s_empty]
    mov rdx, [rbx + Func.ret]
    cmp rdx, [t_void]
    cmove rax, rcx
    LSBPF .b, ") { (void)self_; %s%s(", rax, [rbx + Func.cname]
    xor r12d, r12d
.arg:
    cmp r12d, [rbx + Func.nparams]
    jge .args_done
    lea rax, [s_empty]
    lea rcx, [s_comma]
    test r12d, r12d
    cmovnz rax, rcx
    LSBPF .b, "%sa%d", rax, r12
    inc r12d
    jmp .arg
.args_done:
    mov rax, [rbx + Func.decl]
    test rax, rax
    jz .not_foreign
    cmp dword [rax + FuncDecl.foreign], 0
    je .not_foreign
    lea rax, [s_empty]
    lea rcx, [s_comma]
    cmp dword [rbx + Func.nparams], 0
    cmovne rax, rcx
    LSBPF .b, "%s-1", rax
.not_foreign:
    LSBPF .b, `); }\nstatic cs_closure clo_%d = { -1, (void *)thunk_%d, NULL, 0 };\n`, [rbx + Func.id], [rbx + Func.id]
    LSBSTR .b
    SBPUTS s_statics, rax
.out:
    UNFRAME

section .rodata
s_return_sp:    db "return ", 0
section .text

; static char *call_x(CExpr *e): a call of a known function (CE_CALL, CE_CALL_VIRT)
;   rbx = e, r12 = f, r13 = a (the argument codes), r14d = i, r15 = arg
call_x:
    FRAME 256
.q      equ -104           ; Seq (64 bytes: -104 .. -41)
.after  equ -128          ; SB
.args   equ -152          ; SB
.wq     equ -216          ; Seq
.n      equ -224
.is_new equ -232
.recv   equ -240          ; has_recv
.seq    equ -248
.t      equ -256
.l      equ -264
.x      equ -272
.y      equ -280
.ob     equ -288          ; the object of a constructor, made early (or 0)
.qm     equ -296
    mov rbx, rdi
    mov r12, [rbx + CExpr.fn]
    ZERO .q, Seq_size
    ZERO .after, SB_size
    ZERO .args, SB_size
    mov eax, [rbx + CExpr.nargs]
    mov [rbp + .n], rax
    ; is_new = f->is_ctor && n == f->nparams; has_recv = f->is_method && !is_new
    xor ecx, ecx
    cmp byte [r12 + Func.is_ctor], 0
    je .set_new
    cmp eax, [r12 + Func.nparams]
    sete cl
.set_new:
    mov [rbp + .is_new], rcx
    xor edx, edx
    cmp byte [r12 + Func.is_method], 0
    je .set_recv
    test ecx, ecx
    sete dl
.set_recv:
    mov [rbp + .recv], rdx
    movsxd rdi, dword [rbp + .n]
    lea rdi, [rdi * 8 + 16]
    call xalloc
    mov r13, rax
    ; seq = n >= 2 && some argument is not a path or is passed by ref
    xor r15d, r15d                    ; nonsimple
    xor r14d, r14d
.count:
    cmp r14d, [rbp + .n]
    jge .counted
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r14 * 8]
    call is_path
    test al, al
    jz .nonsimple
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    jz .count_next
    cmp byte [rax + r14], 0
    je .count_next
.nonsimple:
    inc r15d
.count_next:
    inc r14d
    jmp .count
.counted:
    xor eax, eax
    cmp dword [rbp + .n], 2
    jl .set_seq
    test r15d, r15d
    setnz al
.set_seq:
    mov [rbp + .seq], rax
    ; the object is made before its arguments: it is released if one of them leaves early
    mov qword [rbp + .ob], 0
    cmp byte [rbp + .is_new], 0
    je .no_early_object
    xor r14d, r14d
.early_object:
    cmp r14d, [rbp + .n]
    jge .no_early_object
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r14 * 8]
    call can_leave
    inc r14d
    test al, al
    jz .early_object
    call tmpn
    mov [rbp + .ob], rax
.no_early_object:
    xor edi, edi
    xor esi, esi
    call push_escope
    mov rdi, [rbp + .ob]
    test rdi, rdi
    jz .no_ob_scope
    mov rsi, [r12 + Func.owner]
    call scope_add
.no_ob_scope:
    xor r14d, r14d
.arg:
    cmp r14d, [rbp + .n]
    jge .args_done
    mov rax, [rbx + CExpr.args]
    mov r15, [rax + r14 * 8]
    test r14d, r14d
    jnz .not_recv
    cmp byte [rbp + .recv], 0
    je .not_recv
    cmp byte [r12 + Func.is_ctor], 0
    je .recv_method
    mov rdi, r15                      ; super(...): the object under construction
    call peek
    mov [r13], rax
    jmp .arg_next
.recv_method:
    mov rax, [r12 + Func.owner]
    cmp dword [rax + Type.kind], TY_STRUCT
    jne .not_recv
    ; a struct method works on its struct through a pointer
    mov rdi, r15
    call is_place
    test al, al
    jz .recv_copy
    mov rdi, r15
    call through_object
    test al, al
    jnz .recv_copy
    mov rdi, r15
    lea rsi, [rbp + .q]
    call .ptr_to_place
    mov [r13], rax
    jmp .arg_next
.recv_copy:
    call .copy_in
    mov rsi, [r15 + CExpr.type]       ; released if a later argument leaves early
    mov rdi, [rbp + .t]
    call scope_add
    mov rcx, [rbp + .t]
    XFMT "&%s", rcx
    mov [r13], rax
    cmp byte [rbx + CExpr.by_copy], 0
    je .recv_release
    mov rdi, r15
    call is_place
    test al, al
    jz .recv_release
    call .copy_back                   ; write the changed copy back
    jmp .arg_next
.recv_release:
    mov rdi, [r15 + CExpr.type]
    mov rsi, [rbp + .t]
    call release_s
    LSBPF .after, "%s ", rax
    jmp .arg_next
.not_recv:
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    jz .plain
    cmp byte [rax + r14], 0
    je .plain
    mov rdi, r15                      ; by ref
    call through_object
    test al, al
    jnz .ref_copy
    mov rdi, r15
    call .ptr_to_place
    mov [r13 + r14 * 8], rax
    ; the callee may have left shared storage in a list this function keeps private
    cmp dword [r15 + CExpr.kind], CE_VAR
    jne .arg_next
    mov rax, [r15 + CExpr.var]
    cmp byte [rax + CVar.unique], 0
    je .arg_next
    mov rax, [r15 + CExpr.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .arg_next
    mov rdi, [rax + Type.elem]
    call td
    LSBPF .after, "cs_list_unique(&%s, %s); ", [rbp + .l], rax
    jmp .arg_next
.ref_copy:                            ; copy in, copy out
    call .copy_in
    mov rsi, [r15 + CExpr.type]       ; released if a later argument leaves early
    mov rdi, [rbp + .t]
    call scope_add
    mov rcx, [rbp + .t]
    XFMT "&%s", rcx
    mov [r13 + r14 * 8], rax
    call .copy_back
    jmp .arg_next
.plain:
    cmp byte [rbp + .seq], 0
    je .direct
    mov rdi, r15
    call is_lit
    test al, al
    jnz .direct
    call .copy_in
    mov rsi, [r15 + CExpr.type]
    mov rdi, [rbp + .t]
    call scope_add
    mov rax, [rbp + .t]
    mov [r13 + r14 * 8], rax
    jmp .arg_next
.direct:
    mov rdi, r15
    call ex
    mov [r13 + r14 * 8], rax
.arg_next:
    inc r14d
    jmp .arg

; .copy_in: t = tmpn(); q.pre += "<ctype> t = <ex(arg)>; " (arg in r15; [rbp+.t] = t)
.copy_in:
    sub rsp, 8
    call tmpn
    mov [rbp + .t], rax
    mov rdi, r15                      ; arguments right to left
    call ex
    mov [rbp + .x], rax
    mov rdi, [r15 + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, [rbp + .t], [rbp + .x]
    add rsp, 8
    ret

; .ptr_to_place: l = lv(arg, &q); pt = tmpn(); q.pre += "<ctype> *pt = &l; "; rax = pt
;   (arg in r15; [rbp+.l] = l)
.ptr_to_place:
    sub rsp, 8
    mov eax, [rbp + .q + Seq.owned + VEC_LEN]
    mov [rbp + .qm], rax
    mov rdi, r15
    lea rsi, [rbp + .q]
    call lv
    mov [rbp + .l], rax
    lea rdi, [rbp + .q]               ; released if a later argument leaves early
    mov esi, [rbp + .qm]
    call scope_add_seq
    call tmpn
    mov [rbp + .x], rax
    mov rdi, [r15 + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s *%s = &%s; ", rax, [rbp + .x], [rbp + .l]
    mov rax, [rbp + .x]
    add rsp, 8
    ret

; .copy_back: after += "{ <wq.pre> <release l> l = t; <wq.post> } " for the place in r15
.copy_back:
    sub rsp, 8
    ZERO .wq, Seq_size
    mov rdi, r15
    lea rsi, [rbp + .wq]
    call lv
    mov [rbp + .l], rax
    lea rdi, [rbp + .wq + Seq.post]   ; arguments right to left
    call sb_str
    mov [rbp + .x], rax
    mov rdi, [r15 + CExpr.type]
    mov rsi, [rbp + .l]
    call release_s
    mov [rbp + .y], rax
    lea rdi, [rbp + .wq + Seq.pre]
    call sb_str
    LSBPF .after, "{ %s %s %s = %s; %s } ", rax, [rbp + .y], [rbp + .l], [rbp + .t], [rbp + .x]
    add rsp, 8
    ret

.args_done:
    xor edi, edi
    call pop_escope
    LSBSTR .after
    LSBPUTS .q + Seq.post, rax
    xor r14d, r14d
.join:
    cmp r14d, [rbp + .n]
    jge .joined
    lea rax, [s_empty]
    lea rcx, [s_comma]
    test r14d, r14d
    cmovnz rax, rcx
    LSBPF .args, "%s%s", rax, [r13 + r14 * 8]
    inc r14d
    jmp .join
.joined:
    mov rax, [r12 + Func.decl]
    test rax, rax
    jz .not_foreign
    cmp dword [rax + FuncDecl.foreign], 0
    je .not_foreign
    ; a stop inside names the call, not the declaration
    LOCID rbx + CExpr.loc
    lea rcx, [s_empty]
    lea rdx, [s_comma]
    cmp dword [rbp + .n], 0
    cmovne rcx, rdx
    LSBPF .args, "%s%d", rcx, rax
.not_foreign:
    cmp byte [rbp + .is_new], 0
    je .not_new
    ; create an object, then run the constructor on it
    mov r15, [r12 + Func.owner]       ; ct
    mov r14, [rbp + .ob]              ; ob (made above when an argument can leave early)
    test r14, r14
    jnz .have_ob
    call tmpn
    mov r14, rax
.have_ob:
    LSBSTR .args                      ; arguments right to left
    mov [rbp + .x], rax
    lea rax, [s_empty]
    lea rcx, [s_comma]
    cmp dword [rbp + .n], 0
    cmovne rax, rcx
    mov [rbp + .l], rax
    LSBSTR .q + Seq.pre
    mov [rbp + .t], rax
    mov rdi, r15
    call ctype
    mov ecx, [r15 + Type.id]
    XFMT "({ %s%s = cs_small_alloc0(sizeof(T%d)); ((cs_obj *)%s)->rc = 1; ((cs_obj *)%s)->cls = &cls_%d; CS_LEAK_NEW(&cls_%d); %s %s(%s%s%s); %s; })", rax, r14, rcx, r14, r14, rcx, rcx, [rbp + .t], [r12 + Func.cname], r14, [rbp + .l], [rbp + .x], r14
    UNFRAME
.not_new:
    cmp dword [rbx + CExpr.kind], CE_CALL_VIRT
    jne .direct_call
    cmp byte [r12 + Func.has_overrides], 0
    je .direct_call
    ; the receiver is needed twice: once to find the method, once as the argument
    call tmpn
    mov r15, rax                      ; r
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    mov rdi, [rax + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, r15, [r13]
    ZERO .args, SB_size               ; args2 (args is not needed any more)
    LSBPUTS .args, r15
    mov r14d, 1
.args2:
    cmp r14d, [rbp + .n]
    jge .args2_done
    LSBPF .args, ", %s", [r13 + r14 * 8]
    inc r14d
    jmp .args2
.args2_done:
    mov rax, [rbx + CExpr.args]       ; arguments right to left
    mov rax, [rax]
    mov rdi, [rax + CExpr.type]
    call ctype
    INVOKE fnptr_cast, [r12 + Func.ret], rax, [rbx + CExpr.args], 1, [rbp + .n], [rbx + CExpr.refs]
    movsxd rcx, dword [r12 + Func.slot]
    XFMT "(%s((cs_obj *)%s)->cls->vtable[%d])", rax, r15, rcx
    mov r14, rax                      ; callee
    LSBSTR .args
    XFMT "%s(%s)", r14, rax
    mov rdx, rax
    mov rdi, [r12 + Func.ret]
    lea rsi, [rbp + .q]
    call wrap
    UNFRAME
.direct_call:
    LSBSTR .args
    XFMT "%s(%s)", [r12 + Func.cname], rax
    mov rdx, rax
    mov rdi, [r12 + Func.ret]
    cmp byte [r12 + Func.is_ctor], 0
    je .wrap
    mov rdi, [t_void]
.wrap:
    lea rsi, [rbp + .q]
    call wrap
    UNFRAME

; static char *map_put_x(char *m, Type *mt, CExpr *key, char *val)
;   Statements putting key (and the owned value in C variable val; NULL for a set)
;   into the map whose lvalue is m.
;   rbx = m, r12 = mt, r13 = key, r14 = val, r15 = k, [rbp+.b] = SB b
map_put_x:
    FRAME 64
.b      equ -64
.ex     equ -72
.slot   equ -80
.x      equ -88
.y      equ -96
.z      equ -104
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    SB_ZERO .b
    call tmpn
    mov r15, rax
    call tmpn
    mov [rbp + .ex], rax
    call tmpn
    mov [rbp + .slot], rax
    mov rdi, r13                      ; arguments right to left
    call ex
    mov [rbp + .x], rax
    mov rdi, [r12 + Type.elem]
    call ctype
    LSBPF .b, "%s %s = %s; bool %s; ", rax, r15, [rbp + .x], [rbp + .ex]
    cmp dword [r12 + Type.kind], TY_SET
    jne .map
    mov rdi, [r12 + Type.elem]
    mov rsi, r15
    call release_s
    mov [rbp + .x], rax
    mov rdi, r12
    call map_tds
    LSBPF .b, "cs_map_put(&%s, &%s, %s, &%s); if (%s) { %s } ", rbx, r15, rax, [rbp + .ex], [rbp + .ex], [rbp + .x]
    jmp .done
.map:
    XFMT "(*%s)", [rbp + .slot]
    mov rsi, rax
    mov rdi, [r12 + Type.val]
    call release_s
    mov [rbp + .x], rax
    mov rdi, [r12 + Type.elem]
    mov rsi, r15
    call release_s
    mov [rbp + .y], rax
    mov rdi, r12
    call map_tds
    mov [rbp + .z], rax
    mov rdi, [r12 + Type.val]
    call ctype
    LSBPF .b, "%s *%s = cs_map_put(&%s, &%s, %s, &%s); if (%s) { %s %s } *%s = %s; ", rax, [rbp + .slot], rbx, r15, [rbp + .z], [rbp + .ex], [rbp + .ex], [rbp + .y], [rbp + .x], [rbp + .slot], r14
.done:
    mov rdi, [rbp + .b + SB.data]
    mov rsi, [rbp + .b + SB.len]
    call xstrndup
    UNFRAME

; ======================================================================== foreign code

; C functions are called directly; the header that declares them is included at the top
; of the generated file. C++ is reached through a wrapper file that this compiler also
; writes: one `extern "C"` function per declaration, built with the C++ compiler.

; static const char *cpp_elem(Type *t): the fixed-width names are the same in C++
cpp_elem:
    jmp ctype

; static void cpp_type(TypeDecl *d)
;   A C++ type used by value: allocation and deletion wrappers (once).   rbx = d, r12d = i
cpp_type:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    xor r12d, r12d
.seen:
    cmp r12d, [cpp_types + VEC_LEN]
    jge .new
    mov rax, [cpp_types + VEC_DATA]
    cmp [rax + r12 * 8], rbx
    je .done
    inc r12d
    jmp .seen
.new:
    lea rdi, [cpp_types]
    mov rsi, rbx
    call vpush8
    mov rax, [rbx + TypeDecl.name]
    SBPF s_protos, `extern void *csw_new_%s(int loc);\nextern void csw_del_%s(void *p);\n`, rax, rax
    SBPF s_cpp, `typedef %s csw_T_%s;\n`, [rbx + TypeDecl.foreign_raw], [rbx + TypeDecl.name]
    mov rax, [rbx + TypeDecl.name]
    SBPF s_cpp, `extern \"C\" void *csw_new_%s(int loc_) { CSW_TRY return new csw_T_%s(); CSW_CATCH return 0; }\n`, rax, rax
    mov rax, [rbx + TypeDecl.name]
    SBPF s_cpp, `extern \"C\" void csw_del_%s(void *p) { delete (csw_T_%s *)p; }\n`, rax, rax
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static char *foreign_expr(FuncDecl *d, char **args, int n)
;   The call written out from the declaration: `name(a1, a2)`, `a0.name(a1)`, or the
;   given expression with $n filled in.
;   rbx = d, r12 = args, r13d = n, r14 = c (template) / i, r15d = off / first,
;   [rbp+.b] = SB b
foreign_expr:
    FRAME 40
.b      equ -64
.end    equ -72
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    SB_ZERO .b
    xor r15d, r15d                    ; $0 is the object of a method; parameters start at $1
    cmp qword [rbx + FuncDecl.recv_type], 0
    jne .have_off
    inc r15d
.have_off:
    mov r14, [rbx + FuncDecl.tmpl]
    test r14, r14
    jz .plain
.tmpl:
    movzx esi, byte [r14]
    test esi, esi
    jz .done
    cmp esi, '$'
    je .dollar
    lea rdi, [rbp + .b]
    call sb_putc
    inc r14
    jmp .tmpl
.dollar:
    lea rdi, [r14 + 1]
    lea rsi, [rbp + .end]
    mov edx, 10
    call strtol
    sub eax, r15d                     ; k
    lea rcx, [s_zero]
    test eax, eax
    js .put_arg
    cmp eax, r13d
    jge .put_arg
    mov rcx, [r12 + rax * 8]
.put_arg:
    LSBPF .b, "(%s)", rcx
    mov r14, [rbp + .end]             ; c = end - 1, then c++
    jmp .tmpl
.plain:
    xor r15d, r15d                    ; first
    cmp qword [rbx + FuncDecl.recv_type], 0
    je .function
    LSBPF .b, "%s.%s(", [r12], [rbx + FuncDecl.name]
    mov r15d, 1
    jmp .args
.function:
    LSBPF .b, "%s(", [rbx + FuncDecl.name]
.args:
    mov r14d, r15d
.arg:
    cmp r14d, r13d
    jge .args_done
    lea rax, [s_empty]
    lea rcx, [s_comma]
    cmp r14d, r15d
    cmovg rax, rcx
    LSBPF .b, "%s%s", rax, [r12 + r14 * 8]
    inc r14d
    jmp .arg
.args_done:
    lea rdi, [rbp + .b]
    mov esi, ')'
    call sb_putc
.done:
    mov rdi, [rbp + .b + SB.data]
    mov rsi, [rbp + .b + SB.len]
    call xstrndup
    UNFRAME

; static char *foreign_call_c(CExpr *e)
;   Inside a C function's wrapper: the call with the wrapper's parameters converted.
;   rbx = f, r12 = args, r13d = i, r14 = the parameter, r15 = its name / the call
foreign_call_c:
    FRAME 24
.t      equ -48
.x      equ -56
.y      equ -64
    mov rbx, [rdi + CExpr.fn]
    movsxd rdi, dword [rbx + Func.nparams]
    lea rdi, [rdi * 8 + 8]
    call xalloc
    mov r12, rax
    xor r13d, r13d
.param:
    cmp r13d, [rbx + Func.nparams]
    jge .params_done
    mov rax, [rbx + Func.params]
    mov r14, [rax + r13 * 8]
    mov r15, [r14 + CVar.cname]
    mov rax, [r14 + CVar.type]
    mov [rbp + .t], rax
    cmp dword [rax + Type.kind], TY_LIST
    jne .not_list
    mov rdi, [rax + Type.elem]        ; arguments right to left: ctype, then td
    call ctype
    mov [rbp + .x], rax
    cmp byte [r14 + CVar.is_ref], 0
    je .list_value
    mov rax, [rbp + .t]
    mov rdi, [rax + Type.elem]
    call td
    XFMT "(cs_list_unique(%s, %s), (%s *)(*%s)->data)", r15, rax, [rbp + .x], r15
    jmp .store
.list_value:
    XFMT "((%s *)%s->data)", [rbp + .x], r15
    jmp .store
.not_list:
    mov rax, r15
    cmp byte [r14 + CVar.is_ref], 0
    jne .store
    mov rcx, [rbp + .t]
    cmp rcx, [t_string]
    jne .not_string
    XFMT "cs_c_str(%s, loc_)", r15
    jmp .store
.not_string:
    cmp dword [rcx + Type.kind], TY_OPT
    jne .store
    mov rdx, [rcx + Type.elem]
    cmp rdx, [t_string]
    jne .opt
    XFMT "(%s ? cs_c_str(%s, loc_) : NULL)", r15, r15
    jmp .store
.opt:
    XFMT "(%s.has ? %s.v : NULL)", r15, r15
.store:
    mov [r12 + r13 * 8], rax
    inc r13d
    jmp .param
.params_done:
    mov rdi, [rbx + Func.decl]
    mov rsi, r12
    mov edx, [rbx + Func.nparams]
    call foreign_expr
    mov r15, rax                      ; call
    mov r14, [rbx + Func.ret]         ; rt
    cmp r14, [t_void]
    jne .not_void
    XFMT "(void)(%s)", r15
    UNFRAME
.not_void:
    cmp r14, [t_bool]
    jne .not_bool
    XFMT "((%s) != 0)", r15
    UNFRAME
.not_bool:
    cmp r14, [t_string]
    jne .not_str
    XFMT "cs_str_from_c(%s, loc_)", r15
    UNFRAME
.not_str:
    cmp dword [r14 + Type.kind], TY_OPT
    jne .not_opt
    mov rax, [r14 + Type.elem]
    cmp rax, [t_string]
    jne .opt_ret
    XFMT "cs_str_from_c_opt(%s)", r15
    UNFRAME
.opt_ret:
    call tmpn
    mov r13, rax                      ; r
    mov rdi, r14                      ; arguments right to left
    call ctype
    mov [rbp + .x], rax
    mov rdi, [r14 + Type.elem]
    call ctype
    XFMT "({ %s %s = %s; (%s){ %s != NULL, %s }; })", rax, r13, r15, [rbp + .x], r13, r13
    UNFRAME
.not_opt:
    mov rax, r15
    cmp dword [r14 + Type.kind], TY_FOREIGN
    je .out
    mov rdi, r14
    call ctype
    XFMT "((%s)(%s))", rax, r15
.out:
    UNFRAME

; static char *foreign_call_cpp(CExpr *e)
;   Inside a C++ function's wrapper: writes the extern "C" function of the wrapper file
;   (to s_cpp, its prototype to s_protos) and gives the call of it.
;   rbx = f, r12 = args, r13d = i, r14 = the parameter, r15 = rt
foreign_call_cpp:
    FRAME 152
.proto  equ -64
.cdef   equ -88
.cargs  equ -112
.pre    equ -136
.cret   equ -144
.name   equ -152          ; the parameter's C name
.t      equ -160
.x      equ -168
.call   equ -176
.r      equ -184
.n      equ -192
    mov rbx, [rdi + CExpr.fn]
    mov r15, [rbx + Func.ret]
    SB_ZERO .proto
    SB_ZERO .cdef
    SB_ZERO .cargs
    SB_ZERO .pre
    movsxd rdi, dword [rbx + Func.nparams]
    lea rdi, [rdi * 8 + 8]
    call xalloc
    mov r12, rax
    ; the C type of the result as the wrapper gives it
    lea rax, [s_void]
    cmp r15, [t_void]
    je .have_cret
    lea rax, [s_char_p]
    cmp r15, [t_string]
    je .have_cret
    lea rax, [s_void_p]
    cmp dword [r15 + Type.kind], TY_FOREIGN
    je .have_cret
    cmp dword [r15 + Type.kind], TY_LIST
    jne .cret_ctype
    mov rdi, [r15 + Type.elem]
    call cpp_elem
    XFMT "%s *", rax
    jmp .have_cret
.cret_ctype:
    mov rdi, r15
    call ctype
.have_cret:
    mov [rbp + .cret], rax
    xor r13d, r13d
.param:
    cmp r13d, [rbx + Func.nparams]
    jge .params_done
    mov rax, [rbx + Func.params]
    mov r14, [rax + r13 * 8]
    mov rax, [r14 + CVar.cname]
    mov [rbp + .name], rax
    mov rax, [r14 + CVar.type]
    mov [rbp + .t], rax
    XFMT "a%d", r13
    mov [r12 + r13 * 8], rax
    mov rax, [rbp + .t]
    cmp rax, [t_string]
    je .p_string
    cmp dword [rax + Type.kind], TY_LIST
    je .p_list
    cmp dword [rax + Type.kind], TY_FOREIGN
    je .p_foreign
    cmp byte [r14 + CVar.is_ref], 0
    jne .p_ref
    mov rdi, rax
    call ctype
    LSBPF .proto, "%s a%d, ", rax, r13
    LSBPF .cargs, "%s, ", [rbp + .name]
    jmp .p_next
.p_string:
    LSBPF .proto, "const char *p%d, int64_t n%d, ", r13, r13
    LSBPF .cargs, "(const char *)%s->d, %s->len, ", [rbp + .name], [rbp + .name]
    LSBPF .pre, "std::string a%d(p%d, (size_t)n%d); ", r13, r13, r13
    jmp .p_next
.p_list:
    mov rdi, [rax + Type.elem]
    call cpp_elem
    LSBPF .proto, "const %s *p%d, int64_t n%d, ", rax, r13, r13
    mov rax, [rbp + .t]
    mov rdi, [rax + Type.elem]
    call ctype
    LSBPF .cargs, "(const %s *)%s->data, %s->len, ", rax, [rbp + .name], [rbp + .name]
    mov rax, [rbp + .t]
    mov rdi, [rax + Type.elem]
    call cpp_elem
    LSBPF .pre, "std::vector<%s> a%d(p%d, p%d + n%d); ", rax, r13, r13, r13, r13
    jmp .p_next
.p_foreign:
    mov rdi, [rax + Type.decl]
    call cpp_type
    LSBPF .proto, "void *p%d, ", r13
    XFMT "%s)", [rbp + .name]
    lea rcx, [s_open_paren]
    lea rdx, [s_open_deref]
    cmp byte [r14 + CVar.is_ref], 0
    cmovne rcx, rdx
    LSBPF .cargs, "%s%s->obj, ", rcx, rax
    mov rax, [rbp + .t]
    mov rax, [rax + Type.decl]
    mov rax, [rax + TypeDecl.name]
    LSBPF .pre, "csw_T_%s &a%d = *(csw_T_%s *)p%d; ", rax, r13, rax, r13
    jmp .p_next
.p_ref:
    mov rdi, rax
    call ctype
    LSBPF .proto, "%s *p%d, ", rax, r13
    LSBPF .cargs, "%s, ", [rbp + .name]
    mov rdi, [rbp + .t]
    call ctype
    LSBPF .pre, "%s &a%d = *p%d; ", rax, r13, r13
.p_next:
    inc r13d
    jmp .param
.params_done:
    cmp r15, [t_string]
    je .len_param
    cmp dword [r15 + Type.kind], TY_LIST
    jne .no_len_param
.len_param:
    LSBPUTS .proto, "int64_t *len_, "
.no_len_param:
    LSBPUTS .proto, "int loc_"
    LSBSTR .proto
    SBPF s_protos, `extern %s csw_%d(%s);\n`, [rbp + .cret], [rbx + Func.id], rax
    mov rdi, [rbx + Func.decl]
    mov rsi, r12
    mov edx, [rbx + Func.nparams]
    call foreign_expr
    mov [rbp + .call], rax
    LSBSTR .pre                       ; arguments right to left
    mov [rbp + .x], rax
    LSBSTR .proto
    LSBPF .cdef, `extern \"C\" %s csw_%d(%s) { CSW_TRY %s`, [rbp + .cret], [rbx + Func.id], rax, [rbp + .x]
    cmp r15, [t_void]
    jne .cd_not_void
    LSBPF .cdef, "%s; return;", [rbp + .call]
    jmp .cd_done
.cd_not_void:
    cmp r15, [t_string]
    jne .cd_not_str
    LSBPF .cdef, "std::string r_ = %s; char *b_ = (char *)malloc(r_.size() + 1); memcpy(b_, r_.data(), r_.size()); *len_ = (int64_t)r_.size(); return b_;", [rbp + .call]
    jmp .cd_done
.cd_not_str:
    cmp dword [r15 + Type.kind], TY_LIST
    jne .cd_not_list
    mov rdi, [r15 + Type.elem]
    call cpp_elem
    LSBPF .cdef, "auto &&c_ = %s; std::vector<%s> r_(c_.begin(), c_.end()); %s *b_ = (%s *)malloc(r_.size() * sizeof(%s) + 1); if (!r_.empty()) memcpy(b_, r_.data(), r_.size() * sizeof(%s)); *len_ = (int64_t)r_.size(); return b_;", [rbp + .call], rax, rax, rax, rax, rax
    jmp .cd_done
.cd_not_list:
    cmp dword [r15 + Type.kind], TY_FOREIGN
    jne .cd_cast
    mov rdi, [r15 + Type.decl]
    call cpp_type
    mov rax, [r15 + Type.decl]
    LSBPF .cdef, "return new csw_T_%s(%s);", [rax + TypeDecl.name], [rbp + .call]
    jmp .cd_done
.cd_cast:
    LSBPF .cdef, "return (%s)(%s);", [rbp + .cret], [rbp + .call]
.cd_done:
    lea rax, [s_return_0]
    lea rcx, [s_empty]
    cmp r15, [t_void]
    cmove rax, rcx
    LSBPF .cdef, ` CSW_CATCH %s}\n`, rax
    LSBSTR .cdef
    SBPUTS s_cpp, rax
    call tmpn
    mov [rbp + .r], rax
    call tmpn
    mov [rbp + .n], rax
    call tmpn
    mov r14, rax                      ; v
    cmp r15, [t_string]
    jne .ret_not_str
    LSBSTR .cargs
    mov rcx, [rbp + .n]
    mov rdx, [rbp + .r]
    XFMT "({ int64_t %s; char *%s = csw_%d(%s&%s, loc_); cs_str *%s = cs_str_new(%s, %s); free(%s); %s; })", rcx, rdx, [rbx + Func.id], rax, rcx, r14, rdx, rcx, rdx, r14
    UNFRAME
.ret_not_str:
    cmp dword [r15 + Type.kind], TY_LIST
    jne .ret_not_list
    ; arguments right to left: ctype(elem), td(elem), the arguments, ctype(elem)
    mov rdi, [r15 + Type.elem]
    call ctype
    mov r13, rax
    mov rdi, [r15 + Type.elem]
    call td
    mov [rbp + .x], rax
    LSBSTR .cargs
    mov [rbp + .t], rax
    mov rdi, [r15 + Type.elem]
    call ctype
    mov rcx, [rbp + .n]
    mov rdx, [rbp + .r]
    XFMT "({ int64_t %s; %s *%s = csw_%d(%s&%s, loc_); cs_list *%s = cs_list_new(%s, %s); if (%s) memcpy(%s->data, %s, (size_t)%s * sizeof(%s)); %s->len = %s; free(%s); %s; })", rcx, rax, rdx, [rbx + Func.id], [rbp + .t], rcx, r14, [rbp + .x], rcx, rcx, r14, rdx, rcx, r13, r14, rcx, rdx, r14
    UNFRAME
.ret_not_list:
    cmp dword [r15 + Type.kind], TY_FOREIGN
    jne .ret_plain
    LSBSTR .cargs
    mov rcx, [r15 + Type.decl]
    XFMT "cs_foreign_new(csw_%d(%sloc_), csw_del_%s)", [rbx + Func.id], rax, [rcx + TypeDecl.name]
    UNFRAME
.ret_plain:
    LSBSTR .cargs
    XFMT "csw_%d(%sloc_)", [rbx + Func.id], rax
    UNFRAME

section .rodata
s_char_p:       db "char *", 0
s_void_p:       db "void *", 0
s_open_paren:   db "(", 0
s_open_deref:   db "(*", 0
s_return_0:     db "return 0; ", 0
section .text

; static char *foreign_call_x(CExpr *e)
foreign_call_x:
    mov rax, [rdi + CExpr.fn]
    mov rax, [rax + Func.decl]
    cmp dword [rax + FuncDecl.foreign], FOREIGN_CPP
    je foreign_call_cpp
    jmp foreign_call_c

; ---- Python. For every CSafe type that crosses over, two functions: topy_N makes a
; Python copy of a value, frompy_N tests a Python value and makes a CSafe one from it.

; static void py_helpers(Type *t)
;   rbx = t, r12 = N, r13 = CT, r14 = the element / loop index, r15 = scratch,
;   [rbp+.to], [rbp+.from] = the two bodies
py_helpers:
    FRAME 120
.to     equ -64
.from   equ -88
.x      equ -96
.y      equ -104
.z      equ -112
.w      equ -120
.v      equ -128
.u      equ -136
.s      equ -144
.r      equ -152
.p      equ -160
    mov rbx, rdi
    test dword [rbx + Type.emit_state], 4
    jnz .out
    or dword [rbx + Type.emit_state], 4
    mov r12d, [rbx + Type.id]
    call ctype
    mov r13, rax
    SBPF s_protos, `static PyObject *topy_%d(%s v, int loc);\nstatic %s frompy_%d(PyObject *o, int loc);\n`, r12, r13, r13, r12
    SB_ZERO .to
    SB_ZERO .from
    mov eax, [rbx + Type.kind]
    cmp eax, TY_PY
    je .py
    cmp eax, TY_BOOL
    je .bool
    cmp eax, TY_U64
    je .u64
    cmp eax, TY_INT
    je .int
    cmp eax, TY_I8
    je .int
    cmp eax, TY_I16
    je .int
    cmp eax, TY_I32
    je .int
    cmp eax, TY_U8
    je .int
    cmp eax, TY_U16
    je .int
    cmp eax, TY_U32
    je .int
    cmp eax, TY_FLOAT
    je .float
    cmp eax, TY_F32
    je .float
    cmp eax, TY_CHAR
    je .char
    cmp eax, TY_STRING
    je .string
    cmp eax, TY_LIST
    je .list
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_OPT
    je .opt
    cmp eax, TY_MAP
    je .map
    LSBPUTS .to, `cs_stopf(loc, \"internal error: this type cannot cross to Python\");`
    LSBPUTS .from, `cs_stopf(loc, \"internal error: this type cannot cross from Python\");`
    jmp .write
.py:
    LSBPUTS .to, `return cs_py_retain(v);`
    LSBPUTS .from, `return cs_py_retain(o);`
    jmp .write
.bool:
    LSBPUTS .to, `return PyBool_FromLong(v);`
    LSBPUTS .from, `return cs_py_to_bool(o, loc);`
    jmp .write
.u64:
    LSBPUTS .to, `return cs_py_check(PyLong_FromUnsignedLongLong(v), loc);`
    LSBPUTS .from, `return cs_py_to_u64(o, loc);`
    jmp .write
.int:
    mov rdi, rbx
    call type_bits
    mov r14d, eax                     ; bits
    mov rdi, rbx
    call type_is_signed
    mov r15d, eax                     ; sg
    LSBPUTS .to, `return cs_py_check(PyLong_FromLongLong((long long)v), loc);`
    mov rdi, rbx
    call type_str
    cmp r14d, 64
    jne .int_narrow
    LSBPF .from, `return cs_py_to_int(o, INT64_MIN, INT64_MAX, \"%s\", loc);`, rax
    jmp .write
.int_narrow:
    test r15b, r15b
    jz .int_unsigned
    lea ecx, [r14 - 1]
    LSBPF .from, `return (%s)cs_py_to_int(o, -(INT64_C(1) << %d), (INT64_C(1) << %d) - 1, \"%s\", loc);`, r13, rcx, rcx, rax
    jmp .write
.int_unsigned:
    LSBPF .from, `return (%s)cs_py_to_int(o, 0, (INT64_C(1) << %d) - 1, \"%s\", loc);`, r13, r14, rax
    jmp .write
.float:
    LSBPUTS .to, `return cs_py_check(PyFloat_FromDouble((double)v), loc);`
    LSBPF .from, `return (%s)cs_py_to_float(o, loc);`, r13
    jmp .write
.char:
    LSBPUTS .to, `return cs_py_check(PyUnicode_FromOrdinal((int)v), loc);`
    LSBPUTS .from, `return cs_py_to_char(o, loc);`
    jmp .write
.string:
    LSBPUTS .to, `return cs_py_from_str(v, loc);`
    LSBPUTS .from, `return cs_py_to_str(o, loc);`
    jmp .write
.list:
    mov r14, [rbx + Type.elem]        ; et
    mov rdi, r14
    call py_helpers
    mov rdi, r14
    call ctype
    LSBPF .to, `PyObject *l = cs_py_check(PyList_New((Py_ssize_t)v->len), loc); for (int64_t i = 0; i < v->len; i++) PyList_SET_ITEM(l, i, topy_%d(((%s *)v->data)[i], loc)); return l;`, [r14 + Type.id], rax
    mov rdi, r14                      ; arguments right to left
    call ctype
    mov [rbp + .x], rax
    mov rdi, r14
    call td
    LSBPF .from, `PyObject *f = cs_py_items(o, \"a list\", loc); int64_t n = (int64_t)PySequence_Fast_GET_SIZE(f); cs_list *l = cs_list_new(%s, n); for (int64_t i = 0; i < n; i++) { ((%s *)l->data)[i] = frompy_%d(PySequence_Fast_GET_ITEM(f, i), loc); l->len = i + 1; } Py_DECREF(f); return l;`, rax, [rbp + .x], [r14 + Type.id]
    jmp .write
.tuple:
    LSBPF .to, `PyObject *t = cs_py_check(PyTuple_New(%d), loc);`, [rbx + Type.nargs]
    LSBPF .from, `PyObject *f = cs_py_items(o, \"a tuple\", loc); if (PySequence_Fast_GET_SIZE(f) != %d) cs_stopf(loc, \"a Python sequence of %%d items cannot become a tuple of %d\", (int)PySequence_Fast_GET_SIZE(f)); %s r;`, [rbx + Type.nargs], [rbx + Type.nargs], r13
    xor r14d, r14d
.tuple_part:
    cmp r14d, [rbx + Type.nargs]
    jge .tuple_done
    mov rax, [rbx + Type.args]
    mov r15, [rax + r14 * 8]
    mov rdi, r15
    call py_helpers
    LSBPF .to, ` PyTuple_SET_ITEM(t, %d, topy_%d(v.f%d, loc));`, r14, [r15 + Type.id], r14
    LSBPF .from, ` r.f%d = frompy_%d(PySequence_Fast_GET_ITEM(f, %d), loc);`, r14, [r15 + Type.id], r14
    inc r14d
    jmp .tuple_part
.tuple_done:
    LSBPUTS .to, ` return t;`
    LSBPUTS .from, ` Py_DECREF(f); return r;`
    jmp .write
.opt:
    mov r14, [rbx + Type.elem]        ; et
    mov rdi, r14
    call py_helpers
    mov rdi, rbx
    call type_opt_is_pointer
    test al, al
    jz .opt_struct
    LSBPF .to, `if (!v) Py_RETURN_NONE; return topy_%d(v, loc);`, [r14 + Type.id]
    LSBPF .from, `if (o == Py_None) return NULL; return frompy_%d(o, loc);`, [r14 + Type.id]
    jmp .write
.opt_struct:
    LSBPF .to, `if (!v.has) Py_RETURN_NONE; return topy_%d(v.v, loc);`, [r14 + Type.id]
    LSBPF .from, `if (o == Py_None) return (%s){0}; return (%s){ true, frompy_%d(o, loc) };`, r13, r13, [r14 + Type.id]
    jmp .write
.map:
    mov r14, [rbx + Type.elem]        ; kt
    mov r15, [rbx + Type.val]         ; vt
    mov rdi, r14
    call py_helpers
    mov rdi, r15
    call py_helpers
    mov rdi, rbx                      ; arguments right to left
    call map_tds
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    mov [rbp + .y], rax
    mov rdi, rbx
    call map_tds
    mov [rbp + .z], rax
    mov rdi, r14
    call ctype
    mov [rbp + .w], rax
    mov rdi, rbx
    call map_tds
    LSBPF .to, `PyObject *d = cs_py_check(PyDict_New(), loc); int64_t n = cs_map_cap(v); for (int64_t i = 0; i < n; i++) { if (!cs_map_live(v, i, %s)) continue; PyObject *k = topy_%d(*(%s *)cs_map_key_at(v, i, %s), loc), *x = topy_%d(*(%s *)cs_map_val_at(v, i, %s), loc); if (PyDict_SetItem(d, k, x) != 0) cs_py_fail(loc); Py_DECREF(k); Py_DECREF(x); } return d;`, rax, [r14 + Type.id], [rbp + .w], [rbp + .z], [r15 + Type.id], [rbp + .y], [rbp + .x]
    mov rdi, r15                      ; arguments right to left
    lea rsi, [s_deref_slot]
    call release_s
    mov [rbp + .x], rax
    mov rdi, r14
    lea rsi, [s_kk]
    call release_s
    mov [rbp + .y], rax
    mov rdi, rbx
    call map_tds
    mov [rbp + .z], rax
    mov rdi, r15
    call ctype
    mov [rbp + .w], rax
    mov rdi, r14
    call ctype
    LSBPF .from, `if (!PyDict_Check(o)) cs_py_wrong(o, \"a map\", loc); cs_map *m = cs_map_new(); PyObject *k, *x; Py_ssize_t pos = 0; while (PyDict_Next(o, &pos, &k, &x)) { %s kk = frompy_%d(k, loc); bool ex; %s *slot = cs_map_put(&m, &kk, %s, &ex); if (ex) { %s %s } *slot = frompy_%d(x, loc); } return m;`, rax, [r14 + Type.id], [rbp + .w], [rbp + .z], [rbp + .y], [rbp + .x], [r15 + Type.id]
.write:
    LSBSTR .to
    SBPF s_helpers, `static PyObject *topy_%d_(%s v, int loc) { %s }\n`, r12, r13, rax
    SBPF s_helpers, `static PyObject *topy_%d(%s v, int loc) { CS_PY_IN; PyObject *r_ = topy_%d_(v, loc); CS_PY_OUT; return r_; }\n`, r12, r13, r12
    LSBSTR .from
    SBPF s_helpers, `static %s frompy_%d_(PyObject *o, int loc) { %s }\n`, r13, r12, rax
    SBPF s_helpers, `static %s frompy_%d(PyObject *o, int loc) { CS_PY_IN; %s r_ = frompy_%d_(o, loc); CS_PY_OUT; return r_; }\n`, r13, r12, r13, r12
.out:
    UNFRAME

section .rodata
s_deref_slot:   db "(*slot)", 0
s_kk:           db "kk", 0
section .text

; static const char *py_cmp_name(int op)
py_cmp_name:
    lea rax, [s_py_ge]
    cmp edi, OP_EQ
    lea rcx, [s_py_eq]
    cmove rax, rcx
    cmp edi, OP_NE
    lea rcx, [s_py_ne]
    cmove rax, rcx
    cmp edi, OP_LT
    lea rcx, [s_py_lt]
    cmove rax, rcx
    cmp edi, OP_LE
    lea rcx, [s_py_le]
    cmove rax, rcx
    cmp edi, OP_GT
    lea rcx, [s_py_gt]
    cmove rax, rcx
    ret

section .rodata
s_py_eq:        db "Py_EQ", 0
s_py_ne:        db "Py_NE", 0
s_py_lt:        db "Py_LT", 0
s_py_le:        db "Py_LE", 0
s_py_gt:        db "Py_GT", 0
s_py_ge:        db "Py_GE", 0
section .text

; ======================================================================== intrinsics

; Intrinsics that only look at their operands and call one run-time function with
; them: borrow the first n operands, format "fmt" with their codes (and then the
; location, where the format has a %d for it), and wrap the result as type rsel.
; Each record: dd op, dd n, dd rsel, dd 0, dq fmt.
RS_ETYPE    equ 0                     ; the expression's own type
RS_INT      equ 1
RS_BOOL     equ 2
RS_VOID     equ 3
RS_STRING   equ 4
RS_CHAR     equ 5
%define SIMPLE_size 24

%macro SIMPLE 4
    [section .rodata]
    %%fmt: db %4, 0
    [section .data]
    dd %1, %2, %3, 0
    dq %%fmt
    __SECT__
%endmacro

section .data
align 8
simple_intrs:
section .text
    SIMPLE I_STR_CONCAT,   2, RS_STRING, `cs_str_concat(%s, %s)`
    SIMPLE I_STR_CONTAINS, 2, RS_BOOL,   `cs_str_contains(%s, %s)`
    SIMPLE I_STR_DECODE,   2, RS_CHAR,   `cs_str_decode(%s, %s)`
    SIMPLE I_STR_CHARLEN,  2, RS_INT,    `cs_str_charlen(%s, %s)`
    SIMPLE I_STR_FROM_CHAR, 1, RS_STRING, `cs_str_from_char(%s)`
    SIMPLE I_MAP_CAP,      1, RS_INT,    `cs_map_cap(%s)`
    SIMPLE I_EXIT,         1, RS_VOID,   `(fflush(stdout), exit((int)%s))`
    SIMPLE I_SLEEP,        1, RS_VOID,   `cs_sleep(%s)`
    SIMPLE I_SEED,         1, RS_VOID,   `cs_seed(%s)`
    SIMPLE I_APPEND_FILE,  2, RS_BOOL,   `cs_append_file(%s, %s)`
    SIMPLE I_FILE_EXISTS,  1, RS_BOOL,   `cs_file_exists(%s)`
    SIMPLE I_REMOVE_FILE,  1, RS_BOOL,   `cs_remove_file(%s)`
    SIMPLE I_PY_GETITEM,   2, RS_ETYPE,  `cs_py_getitem(%s, %s, %d)`
    SIMPLE I_PY_SETITEM,   3, RS_VOID,   `cs_py_setitem(%s, %s, %s, %d)`
    SIMPLE I_PY_LEN,       1, RS_INT,    `cs_py_len(%s, %d)`
    SIMPLE I_PY_ITER,      1, RS_ETYPE,  `cs_py_iter(%s, %d)`
    SIMPLE I_PY_NEXT,      1, RS_ETYPE,  `cs_py_next(%s, %d)`
    SIMPLE I_WEAK_NEW,     1, RS_ETYPE,  `cs_weak_of((cs_obj *)%s)`
    SIMPLE I_PY_ATTEMPT,   1, RS_ETYPE,  `cs_py_attempt(%s)`
    SIMPLE I_PAR_FOR,      2, RS_VOID,   `cs_parallel_for(%s, %s)`
    SIMPLE I_PAR_RUN,      1, RS_VOID,   `cs_parallel_run(%s)`
    SIMPLE I_PAR_CHUNKS,   1, RS_INT,    `cs_par_chunks(%s)`
    SIMPLE I_ATOMIC_NEW,   1, RS_ETYPE,  `cs_atomic_new(%s)`
    SIMPLE I_ATOMIC_GET,   1, RS_INT,    `cs_atomic_get(%s)`
    SIMPLE I_ATOMIC_ADD,   2, RS_INT,    `cs_atomic_add(%s, %s)`
    SIMPLE I_ATOMIC_SET,   2, RS_VOID,   `cs_atomic_set(%s, %s)`
    SIMPLE I_ENV,          1, RS_ETYPE,  `cs_env(%s)`
    SIMPLE I_READ_FILE,    1, RS_ETYPE,  `cs_read_file(%s)`
    SIMPLE I_WRITE_FILE,   2, RS_BOOL,   `cs_write_file(%s, %s)`
section .data
    dd -1, 0, 0, 0                    ; end of the table
    dq 0
section .text

; static Type *rsel_type(int rsel, CExpr *e): the type a SIMPLE record names
rsel_type:
    mov rax, [rsi + CExpr.type]
    cmp edi, RS_INT
    cmove rax, [t_int]
    cmp edi, RS_BOOL
    cmove rax, [t_bool]
    cmp edi, RS_VOID
    cmove rax, [t_void]
    cmp edi, RS_STRING
    cmove rax, [t_string]
    cmp edi, RS_CHAR
    cmove rax, [t_char]
    ret

; static char *intr_x(CExpr *e): a call of an intrinsic
;   rbx = e, r12 = e->args, r13d = loc, r14/r15 = scratch,
;   [rbp+.q] = Seq q, [rbp+.c] = char *c[4]
intr_x:
    FRAME 200
.q      equ -104           ; Seq (64 bytes)
.c      equ -136          ; char *c[4] (32 bytes)
.x      equ -144
.y      equ -152
.z      equ -160
.w      equ -168
.v      equ -176
.u      equ -184
.s      equ -192
.r      equ -200
.p      equ -208
.vx     equ -216
.kx     equ -224
.ct     equ -232
.tdx    equ -240
    mov rbx, rdi
    ZERO .q, Seq_size
    ZERO .c, 32
    LOCID rbx + CExpr.loc
    mov r13d, eax
    mov r12, [rbx + CExpr.args]
    ; the simple ones first
    lea r14, [simple_intrs]
    mov eax, [rbx + CExpr.op]
.find:
    mov ecx, [r14]
    cmp ecx, -1
    je .not_simple
    cmp ecx, eax
    je .simple
    add r14, SIMPLE_size
    jmp .find
.simple:
    mov esi, [r14 + 4]
    call .borrow
    mov rax, [r14 + 16]               ; fmt
    mov ecx, [r14 + 4]
    cmp ecx, 1
    je .simple1
    cmp ecx, 2
    je .simple2
    XFMT rax, [rbp + .c], [rbp + .c + 8], [rbp + .c + 16], r13
    jmp .simple_wrap
.simple1:
    XFMT rax, [rbp + .c], r13
    jmp .simple_wrap
.simple2:
    XFMT rax, [rbp + .c], [rbp + .c + 8], r13
.simple_wrap:
    mov r15, rax
    mov edi, [r14 + 8]
    mov rsi, rbx
    call rsel_type
    mov rdi, rax
    mov rdx, r15
    jmp .wrap_rdi
.not_simple:
    cmp eax, I_PY_ATTEMPT
    ja .zero
    lea rcx, [intr_cases]
    jmp [rcx + rax * 8]

; .borrow (esi = n): borrow_all(e->args, n, c, &q)
.borrow:
    sub rsp, 8
    mov rdi, r12
    lea rdx, [rbp + .c]
    lea rcx, [rbp + .q]
    call borrow_all
    add rsp, 8
    ret

; ways out: wrap(type, &q, value)
.wrap_etype:                          ; rdx = value
    mov rdi, [rbx + CExpr.type]
    jmp .wrap_rdi
.wrap_int:
    mov rdi, [t_int]
    jmp .wrap_rdi
.wrap_bool:
    mov rdi, [t_bool]
    jmp .wrap_rdi
.wrap_void:
    mov rdi, [t_void]
    jmp .wrap_rdi
.wrap_string:
    mov rdi, [t_string]
.wrap_rdi:
    lea rsi, [rbp + .q]
    call wrap
    UNFRAME
.zero:
    lea rax, [s_zero]
    UNFRAME
.done:
    UNFRAME

.len:
    mov esi, 1
    call .borrow
    mov rax, [r12]
    mov rax, [rax + CExpr.type]
    mov eax, [rax + Type.kind]
    cmp eax, TY_MAP
    je .len_map
    cmp eax, TY_SET
    je .len_map
    cmp eax, TY_RANGE
    je .len_range
    XFMT "%s->len", [rbp + .c]
    jmp .ret_int
.len_map:
    XFMT "%s->count", [rbp + .c]
    jmp .ret_int
.len_range:
    XFMT "cs_range_len(%s)", [rbp + .c]
.ret_int:
    mov rdx, rax
    jmp .wrap_int

; et (the element type of the list operand) into r15
.elem_type:
    mov r15, [r12]
    mov r15, [r15 + CExpr.type]
    mov r15, [r15 + Type.elem]
    ret

; l = lv(a[0], &q) into r14
.lv0:
    sub rsp, 8
    mov rdi, [r12]
    lea rsi, [rbp + .q]
    call lv
    mov r14, rax
    add rsp, 8
    ret

.list_push:
    call .elem_type
    call .lv0
    call tmpn
    mov [rbp + .v], rax
    SCOPE_SEQ rbp + .q, 0             ; what the place needed is released if the value leaves early
    mov rdi, [r12 + 8]
    call ex
    mov [rbp + .x], rax
    POP_SCOPE
    mov rdi, r15
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, [rbp + .v], [rbp + .x]
    mov rdi, r15
    call td
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    XFMT "*(%s *)cs_list_push_slot(&%s, %s) = %s", rax, r14, [rbp + .x], [rbp + .v]
    mov rdx, rax
    jmp .wrap_void

.list_pop:
    call .elem_type
    call .lv0
    call tmpn
    mov [rbp + .r], rax
    mov rdi, r15
    call td
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    LSBPF .q + Seq.pre, "%s %s; cs_list_pop(&%s, %s, &%s, %d); ", rax, [rbp + .r], r14, [rbp + .x], [rbp + .r], r13
    mov rdx, [rbp + .r]
    mov rdi, r15
    jmp .wrap_rdi

.list_insert:
    call .elem_type
    call .lv0
    call tmpn
    mov [rbp + .p], rax               ; i
    call tmpn
    mov [rbp + .v], rax
    SCOPE_SEQ rbp + .q, 0
    mov rdi, [r12 + 16]               ; arguments right to left
    call ex
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    mov [rbp + .y], rax
    mov rdi, [r12 + 8]
    call ex
    mov [rbp + .kx], rax
    POP_SCOPE
    LSBPF .q + Seq.pre, "int64_t %s = %s; %s %s = %s; ", [rbp + .p], [rbp + .kx], [rbp + .y], [rbp + .v], [rbp + .x]
    mov rdi, r15
    call td
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    XFMT "*(%s *)cs_list_insert_slot(&%s, %s, %s, %d) = %s", rax, r14, [rbp + .x], [rbp + .p], r13, [rbp + .v]
    mov rdx, rax
    jmp .wrap_void

.list_remove_at:
    call .elem_type
    call .lv0
    call tmpn
    mov [rbp + .r], rax
    call tmpn
    mov [rbp + .p], rax               ; i
    mov rdi, r15                      ; arguments right to left
    call td
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    mov [rbp + .y], rax
    SCOPE_SEQ rbp + .q, 0
    mov rdi, [r12 + 8]
    call ex
    mov [rbp + .kx], rax
    POP_SCOPE
    mov rax, [rbp + .kx]
    LSBPF .q + Seq.pre, "int64_t %s = %s; %s %s; cs_list_remove_at(&%s, %s, %s, &%s, %d); ", [rbp + .p], rax, [rbp + .y], [rbp + .r], r14, [rbp + .x], [rbp + .p], [rbp + .r], r13
    mov rdx, [rbp + .r]
    mov rdi, r15
    jmp .wrap_rdi

.list_clear:
    call .lv0
    call .elem_type
    mov rdi, r15
    call td
    XFMT "cs_list_clear(&%s, %s)", r14, rax
    mov rdx, rax
    jmp .wrap_void

.list_unique:
    call .lv0
    call .elem_type
    mov rdi, r15
    call td
    XFMT "cs_list_unique(&%s, %s)", r14, rax
    mov rdx, rax
    jmp .wrap_void

.list_concat:
    mov esi, 2
    call .borrow
    mov rdi, [rbx + CExpr.type]
    mov rdi, [rdi + Type.elem]
    call td
    XFMT "cs_list_concat(%s, %s, %s)", [rbp + .c], [rbp + .c + 8], rax
    mov rdx, rax
    jmp .wrap_etype

.list_repeat:
    mov esi, 2
    call .borrow
    mov rdi, [rbx + CExpr.type]
    mov rdi, [rdi + Type.elem]
    call td
    XFMT "cs_list_repeat(%s, %s, %s, %d)", [rbp + .c], [rbp + .c + 8], rax, r13
    mov rdx, rax
    jmp .wrap_etype

.list_contains:
    mov rdi, [r12]
    lea rsi, [rbp + .q]
    call borrow1
    mov r14, rax
    SCOPE_SEQ rbp + .q, 0             ; the list is released if the element leaves early
    mov rdi, [r12 + 8]
    lea rsi, [rbp + .q]
    call addr_of
    mov [rbp + .x], rax
    POP_SCOPE
    call .elem_type
    mov rdi, r15
    call td
    XFMT "cs_list_contains(%s, %s, %s)", r14, [rbp + .x], rax
    mov rdx, rax
    jmp .wrap_bool

.str_from_bytes:
    mov esi, 1
    call .borrow
    mov rax, [rbp + .c]
    XFMT "cs_str_new(%s->data, %s->len)", rax, rax
    mov rdx, rax
    jmp .wrap_string

.str_bytes:
    mov esi, 1
    call .borrow
    call tmpn
    mov r14, rax                      ; l
    mov rdi, [t_byte]
    call td
    mov rcx, [rbp + .c]
    LSBPF .q + Seq.pre, "cs_list *%s = cs_list_new(%s, %s->len); if (%s->len) memcpy(%s->data, %s->d, (size_t)%s->len); %s->len = %s->len; ", r14, rax, rcx, rcx, r14, rcx, rcx, r14, rcx
    mov rdx, r14
    jmp .wrap_etype

.map_has:
    mov rdi, [r12]
    lea rsi, [rbp + .q]
    call borrow1
    mov r14, rax
    SCOPE_SEQ rbp + .q, 0             ; the map is released if the key leaves early
    mov rdi, [r12 + 8]
    lea rsi, [rbp + .q]
    call addr_of
    mov r15, rax
    POP_SCOPE
    mov rdi, [r12]
    mov rdi, [rdi + CExpr.type]
    call map_tds
    XFMT "cs_map_has(%s, %s, %s)", r14, r15, rax
    mov rdx, rax
    jmp .wrap_bool

.map_getopt:
    mov rdi, [r12]
    lea rsi, [rbp + .q]
    call borrow1
    mov r14, rax                      ; m
    SCOPE_SEQ rbp + .q, 0             ; the map is released if the key leaves early
    mov rdi, [r12 + 8]
    lea rsi, [rbp + .q]
    call addr_of
    mov [rbp + .x], rax               ; k
    POP_SCOPE
    call tmpn
    mov [rbp + .p], rax
    mov r15, [r12]
    mov r15, [r15 + CExpr.type]       ; mt
    mov rdi, r15                      ; arguments right to left
    call map_tds
    mov [rbp + .y], rax
    mov rdi, [r15 + Type.val]
    call ctype
    LSBPF .q + Seq.pre, "%s *%s = cs_map_find(%s, %s, %s); ", rax, [rbp + .p], r14, [rbp + .x], [rbp + .y]
    XFMT "(*%s)", [rbp + .p]
    mov rsi, rax
    mov rdi, [r15 + Type.val]
    call retain_x
    mov r14, rax                      ; got
    mov rdi, [rbx + CExpr.type]
    call type_opt_is_pointer
    test al, al
    jz .getopt_struct
    XFMT "(%s ? %s : NULL)", [rbp + .p], r14
    mov rdx, rax
    jmp .wrap_etype
.getopt_struct:
    mov rdi, [rbx + CExpr.type]       ; arguments right to left
    call ctype
    mov [rbp + .y], rax
    mov rdi, [rbx + CExpr.type]
    call ctype
    XFMT "(%s ? (%s){ true, %s } : (%s){0})", [rbp + .p], rax, r14, [rbp + .y]
    mov rdx, rax
    jmp .wrap_etype

.map_set:
    mov r15, [r12]
    mov r15, [r15 + CExpr.type]       ; mt
    call .lv0                         ; m
    call tmpn
    mov [rbp + .v], rax
    call tmpn                         ; the key is worked out before the value, as written
    mov [rbp + .p], rax               ; kt
    SCOPE_SEQ rbp + .q, 0             ; released if the key or the value leaves early
    xor edi, edi
    xor esi, esi
    call push_escope
    mov rdi, [rbp + .p]               ; (the key, if the value does)
    mov rsi, [r15 + Type.elem]
    call scope_add
    mov rdi, [r12 + 16]               ; arguments right to left
    call ex
    mov [rbp + .x], rax
    POP_SCOPE
    mov rdi, [r15 + Type.val]
    call ctype
    mov [rbp + .y], rax
    mov rdi, [r12 + 8]
    call ex
    mov [rbp + .z], rax
    POP_SCOPE
    mov rdi, [r15 + Type.elem]
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; %s %s = %s; ", rax, [rbp + .p], [rbp + .z], [rbp + .y], [rbp + .v], [rbp + .x]
    call tmpn
    mov [rbp + .u], rax               ; ex_
    call tmpn
    mov [rbp + .s], rax               ; slot
    XFMT "(*%s)", [rbp + .s]          ; arguments right to left
    mov rsi, rax
    mov rdi, [r15 + Type.val]
    call release_s
    mov [rbp + .x], rax
    mov rdi, [r15 + Type.elem]
    mov rsi, [rbp + .p]
    call release_s
    mov [rbp + .y], rax
    mov rdi, r15
    call map_tds
    mov [rbp + .z], rax
    mov rdi, [r15 + Type.val]
    call ctype
    LSBPF .q + Seq.pre, "bool %s; %s *%s = cs_map_put(&%s, &%s, %s, &%s); if (%s) { %s %s } ", [rbp + .u], rax, [rbp + .s], r14, [rbp + .p], [rbp + .z], [rbp + .u], [rbp + .u], [rbp + .y], [rbp + .x]
    XFMT "*%s = %s", [rbp + .s], [rbp + .v]
    mov rdx, rax
    jmp .wrap_void

.map_remove:
    mov r15, [r12]
    mov r15, [r15 + CExpr.type]
    call .lv0
    SCOPE_SEQ rbp + .q, 0
    mov rdi, [r12 + 8]
    lea rsi, [rbp + .q]
    call addr_of
    mov [rbp + .x], rax
    POP_SCOPE
    mov rdi, r15
    call map_tds
    XFMT "cs_map_remove(&%s, %s, %s)", r14, [rbp + .x], rax
    mov rdx, rax
    jmp .wrap_void

.map_clear:
    call .lv0
    mov rdi, [r12]
    mov rdi, [rdi + CExpr.type]
    call map_tds
    XFMT "cs_map_clear(&%s, %s)", r14, rax
    mov rdx, rax
    jmp .wrap_void

.map_live:
    mov esi, 2
    call .borrow
    mov rdi, [r12]
    mov rdi, [rdi + CExpr.type]
    call map_tds
    XFMT "cs_map_live(%s, %s, %s)", [rbp + .c], [rbp + .c + 8], rax
    mov rdx, rax
    jmp .wrap_bool

.map_key_at:
.map_val_at:
    mov esi, 2
    call .borrow
    mov r14, [r12]
    mov r14, [r14 + CExpr.type]       ; mt
    lea rax, [s_key]
    mov r15, [r14 + Type.elem]        ; rt
    cmp dword [rbx + CExpr.op], I_MAP_KEY_AT
    je .at_have
    lea rax, [s_val]
    mov r15, [r14 + Type.val]
.at_have:
    mov [rbp + .x], rax
    mov rdi, r14                      ; arguments right to left
    call map_tds
    mov [rbp + .y], rax
    mov rdi, r15
    call ctype
    XFMT "(*(%s *)cs_map_%s_at(%s, %s, %s))", rax, [rbp + .x], [rbp + .c], [rbp + .c + 8], [rbp + .y]
    mov rsi, rax
    mov rdi, r15
    call retain_x
    mov rdx, rax
    mov rdi, r15
    jmp .wrap_rdi

.set_add:
    call .lv0
    SCOPE_SEQ rbp + .q, 0
    mov rsi, [r12]
    mov rsi, [rsi + CExpr.type]
    mov rdi, r14
    mov rdx, [r12 + 8]
    xor ecx, ecx
    call map_put_x
    mov [rbp + .x], rax
    POP_SCOPE
    LSBPUTS .q + Seq.pre, [rbp + .x]
    lea rdx, [s_void0]
    jmp .wrap_void

.range_has:
    mov esi, 2
    call .borrow
    call tmpn
    mov r14, rax                      ; r
    call tmpn
    mov r15, rax                      ; x
    LSBPF .q + Seq.pre, "cs_range %s = %s; int64_t %s = %s; ", r14, [rbp + .c], r15, [rbp + .c + 8]
    XFMT "(%s >= %s.lo && %s < %s.hi)", r15, r14, r15, r14
    mov rdx, rax
    jmp .wrap_bool

.print:
    mov esi, 1
    call .borrow
    lea rax, [s_true]
    lea rcx, [s_false]
    cmp dword [rbx + CExpr.op], I_PRINT
    cmovne rax, rcx
    XFMT "cs_print(%s, %s)", [rbp + .c], rax
    mov rdx, rax
    jmp .wrap_void

.read_line:
    lea rax, [s_cs_read_line]
    UNFRAME
.clock:
    lea rax, [s_cs_clock]
    UNFRAME
.now:
    lea rax, [s_cs_now]
    UNFRAME
.random:
    lea rax, [s_cs_random]
    UNFRAME

.parse:
    mov esi, 1
    call .borrow
    call tmpn
    mov r14, rax                      ; v
    call tmpn
    mov r15, rax                      ; ok
    lea rax, [s_int64]
    lea rcx, [s_int]
    cmp dword [rbx + CExpr.op], I_PARSE_INT
    je .parse_have
    lea rax, [s_double]
    lea rcx, [s_float]
.parse_have:
    LSBPF .q + Seq.pre, "%s %s = 0; bool %s = cs_parse_%s(%s, &%s); ", rax, r14, r15, rcx, [rbp + .c], r14
    mov rdi, [rbx + CExpr.type]
    call ctype
    XFMT "((%s){ %s, %s })", rax, r15, r14
    mov rdx, rax
    jmp .wrap_etype

.abs:
    mov esi, 1
    call .borrow
    mov r15, [rbx + CExpr.type]       ; t
    mov rdi, r15
    call type_is_float
    test al, al
    jz .abs_int
    XFMT "fabs(%s)", [rbp + .c]
    mov rdx, rax
    jmp .wrap_etype
.abs_int:
    mov rdi, r15
    call type_is_signed
    mov rdx, [rbp + .c]
    test al, al
    jz .wrap_etype
    call tmpn
    mov r14, rax                      ; v
    mov rdi, r15
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, r14, [rbp + .c]
    mov rdi, r15                      ; arguments right to left
    call int_min
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    XFMT "(%s < 0 ? CS_NEG(%s, %s, %s, %d) : %s)", r14, rax, [rbp + .x], r14, r13, r14
    mov rdx, rax
    jmp .wrap_etype

.cmath:
    mov esi, [rbx + CExpr.nargs]
    call .borrow
    cmp dword [rbx + CExpr.nargs], 1
    jne .cmath2
    XFMT "%s(%s)", [rbx + CExpr.sval], [rbp + .c]
    jmp .cmath_wrap
.cmath2:
    XFMT "%s(%s, %s)", [rbx + CExpr.sval], [rbp + .c], [rbp + .c + 8]
.cmath_wrap:
    mov rdx, rax
    mov rdi, [t_float]
    jmp .wrap_rdi

.args:
    mov rdi, [t_string]
    call td
    XFMT "cs_args(%s)", rax
    UNFRAME

.list_dir:
    mov esi, 1
    call .borrow
    mov rdi, [t_string]
    call td
    XFMT "cs_list_dir(%s, %s)", [rbp + .c], rax
    mov rdx, rax
    jmp .wrap_etype

; c_escape(e->sval, e->slen) into rax
.escaped_name:
    sub rsp, 8
    mov rdi, [rbx + CExpr.sval]
    mov esi, [rbx + CExpr.slen]
    call c_escape
    add rsp, 8
    ret

.py_import:
    call .escaped_name
    XFMT `cs_py_import(\"%s\", %d)`, rax, r13
    UNFRAME

.py_getattr:
    mov esi, 1
    call .borrow
    call .escaped_name
    XFMT `cs_py_getattr(%s, \"%s\", %d)`, [rbp + .c], rax, r13
    mov rdx, rax
    jmp .wrap_etype

.py_setattr:
    mov esi, 2
    call .borrow
    call .escaped_name
    XFMT `cs_py_setattr(%s, \"%s\", %s, %d)`, [rbp + .c], rax, [rbp + .c + 8], r13
    mov rdx, rax
    jmp .wrap_void

.py_call:
    movsxd rdi, dword [rbx + CExpr.nargs]
    lea rdi, [rdi * 8 + 8]
    call xalloc
    mov r14, rax                      ; cc
    mov rdi, r12
    mov esi, [rbx + CExpr.nargs]
    mov rdx, r14
    lea rcx, [rbp + .q]
    call borrow_all
    ZERO .c, 32                       ; the SB args (in c's room, which is not used here)
    mov r15d, 1
.py_call_arg:
    cmp r15d, [rbx + CExpr.nargs]
    jge .py_call_args_done
    lea rax, [s_empty]
    lea rcx, [s_comma]
    cmp r15d, 1
    cmovg rax, rcx
    LSBPF .c, "%s%s", rax, [r14 + r15 * 8]
    inc r15d
    jmp .py_call_arg
.py_call_args_done:
    cmp dword [rbx + CExpr.nargs], 1
    jne .py_call_some
    XFMT "cs_py_call(%s, NULL, 0, %d)", [r14], r13
    mov rdx, rax
    jmp .wrap_etype
.py_call_some:
    LSBSTR .c
    mov ecx, [rbx + CExpr.nargs]
    dec ecx
    XFMT "cs_py_call(%s, (PyObject *[]){ %s }, %d, %d)", [r14], rax, rcx, r13
    mov rdx, rax
    jmp .wrap_etype

.py_to:
    mov rdi, [rbx + CExpr.type]
    call py_helpers
    mov esi, 1
    call .borrow
    mov rax, [rbx + CExpr.type]
    XFMT "frompy_%d(%s, %d)", [rax + Type.id], [rbp + .c], r13
    mov rdx, rax
    jmp .wrap_etype

.py_from:
    mov rdi, [r12]
    mov rdi, [rdi + CExpr.type]
    call py_helpers
    mov esi, 1
    call .borrow
    mov rax, [r12]
    mov rax, [rax + CExpr.type]
    XFMT "topy_%d(%s, %d)", [rax + Type.id], [rbp + .c], r13
    mov rdx, rax
    jmp .wrap_etype

.py_binop:
    mov esi, 2
    call .borrow
    mov eax, [rbx + CExpr.ival]
    mov ecx, '%'
    cmp eax, OP_ADD
    mov edx, '+'
    cmove ecx, edx
    cmp eax, OP_SUB
    mov edx, '-'
    cmove ecx, edx
    cmp eax, OP_MUL
    mov edx, '*'
    cmove ecx, edx
    cmp eax, OP_DIV
    mov edx, '/'
    cmove ecx, edx
    XFMT "cs_py_binop('%c', %s, %s, %d)", rcx, [rbp + .c], [rbp + .c + 8], r13
    mov rdx, rax
    jmp .wrap_etype

.py_cmp:
    mov esi, 2
    call .borrow
    mov edi, [rbx + CExpr.ival]
    call py_cmp_name
    XFMT "cs_py_cmp(%s, %s, %s, %d)", rax, [rbp + .c], [rbp + .c + 8], r13
    mov rdx, rax
    jmp .wrap_bool

.weak_get:
    mov esi, 1
    call .borrow
    mov rdi, [rbx + CExpr.type]
    call ctype
    XFMT "((%s)cs_weak_get(%s))", rax, [rbp + .c]
    mov rdx, rax
    jmp .wrap_etype

.foreign:
    mov rdi, rbx
    call foreign_call_x
    UNFRAME

.cpp_new:
    mov r14, [rbx + CExpr.type]
    mov r14, [r14 + Type.decl]        ; d
    mov rdi, r14
    call cpp_type
    mov rax, [r14 + TypeDecl.name]
    XFMT "cs_foreign_new(csw_new_%s(%d), csw_del_%s)", rax, r13, rax
    UNFRAME

.list_extend:
    call tmpn
    mov r15, rax                      ; other
    mov rdi, [r12 + 8]
    call ex
    LSBPF .q + Seq.pre, "cs_list *%s = %s; ", r15, rax
    mov rdi, [r12 + 8]
    mov rdi, [rdi + CExpr.type]
    mov rsi, r15
    call release_s
    LSBPF .q + Seq.post, "%s ", rax
    mov rdi, [r12 + 8]
    mov rdi, [rdi + CExpr.type]
    call counted
    test al, al
    jz .extend_place
    lea rdi, [rbp + .q]
    mov rsi, r15
    mov rdx, [r12 + 8]
    mov rdx, [rdx + CExpr.type]
    call seq_own
.extend_place:
    SCOPE_SEQ rbp + .q, 0             ; the list to add is released if the place leaves early
    call .lv0
    POP_SCOPE
    mov rax, [r12]
    mov rax, [rax + CExpr.type]
    mov rdi, [rax + Type.elem]
    call td
    XFMT "cs_list_extend(&%s, %s, %s)", r14, r15, rax
    mov rdx, rax
    jmp .wrap_void

.mutex_new:
    call tmpn
    mov r15, rax                      ; v
    mov rdi, [r12]                    ; arguments right to left
    call ex
    mov [rbp + .x], rax
    mov rdi, [r12]
    mov rdi, [rdi + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, r15, [rbp + .x]
    mov rdi, [r12]
    mov rdi, [rdi + CExpr.type]
    call td
    XFMT "cs_mutex_new(%s, &%s)", rax, r15
    mov rdx, rax
    jmp .wrap_etype

.stream_next:
    ; the stream is held for the length of the call: the generator's body is free to drop other holders
    mov r15, [rbx + CExpr.type]       ; ot
    call tmpn
    mov r14, rax                      ; g
    call tmpn
    mov [rbp + .r], rax
    LOCID rbx + CExpr.loc             ; arguments right to left
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    mov [rbp + .y], rax
    mov rdi, [r12]
    call ex
    mov rdx, [rbp + .r]
    mov rdi, r15
    push rax
    push rdx
    call type_opt_is_pointer
    pop rdx
    pop rcx
    test al, al
    jz .next_struct
    XFMT "({ cs_gen *%s = %s; %s %s = NULL; if (!cs_gen_next(%s, &%s, %d)) %s = NULL; cs_gen_release(%s); %s; })", r14, rcx, [rbp + .y], rdx, r14, rdx, [rbp + .x], rdx, r14, rdx
    UNFRAME
.next_struct:
    XFMT "({ cs_gen *%s = %s; %s %s = {0}; %s.has = cs_gen_next(%s, &%s.v, %d); cs_gen_release(%s); %s; })", r14, rcx, [rbp + .y], rdx, rdx, r14, rdx, [rbp + .x], r14, rdx
    UNFRAME

section .rodata
s_key:          db "key", 0
s_val:          db "val", 0
s_void0:        db "(void)0", 0
s_int:          db "int", 0
s_cs_read_line: db "cs_read_line()", 0
s_cs_clock:     db "cs_clock()", 0
s_cs_now:       db "cs_now()", 0
s_cs_random:    db "cs_random()", 0
align 8
; intr_x's case for each intrinsic that is not in simple_intrs
intr_cases:
    dq intr_x.len               ; I_LEN
    dq intr_x.list_push         ; I_LIST_PUSH
    dq intr_x.list_pop          ; I_LIST_POP
    dq intr_x.list_insert       ; I_LIST_INSERT
    dq intr_x.list_remove_at    ; I_LIST_REMOVE_AT
    dq intr_x.list_clear        ; I_LIST_CLEAR
    dq intr_x.list_concat       ; I_LIST_CONCAT
    dq intr_x.list_repeat       ; I_LIST_REPEAT
    dq intr_x.list_contains     ; I_LIST_CONTAINS
    dq intr_x.zero              ; I_LIST_LAST
    dq intr_x.zero              ; I_STR_CONCAT (simple)
    dq intr_x.zero              ; I_STR_CONTAINS (simple)
    dq intr_x.zero              ; I_STR_DECODE (simple)
    dq intr_x.zero              ; I_STR_CHARLEN (simple)
    dq intr_x.str_from_bytes    ; I_STR_FROM_BYTES
    dq intr_x.str_bytes         ; I_STR_BYTES
    dq intr_x.zero              ; I_STR_FROM_CHAR (simple)
    dq intr_x.zero              ; I_STR_CMP
    dq intr_x.map_has           ; I_MAP_HAS
    dq intr_x.map_getopt        ; I_MAP_GETOPT
    dq intr_x.map_set           ; I_MAP_SET
    dq intr_x.map_remove        ; I_MAP_REMOVE
    dq intr_x.map_clear         ; I_MAP_CLEAR
    dq intr_x.zero              ; I_MAP_CAP (simple)
    dq intr_x.map_live          ; I_MAP_LIVE
    dq intr_x.map_key_at        ; I_MAP_KEY_AT
    dq intr_x.map_val_at        ; I_MAP_VAL_AT
    dq intr_x.set_add           ; I_SET_ADD
    dq intr_x.range_has         ; I_RANGE_HAS
    dq intr_x.print             ; I_PRINT
    dq intr_x.print             ; I_WRITE
    dq intr_x.read_line         ; I_READ_LINE
    dq intr_x.parse             ; I_PARSE_INT
    dq intr_x.parse             ; I_PARSE_FLOAT
    dq intr_x.abs               ; I_ABS
    dq intr_x.cmath             ; I_CMATH
    dq intr_x.zero              ; I_EXIT (simple)
    dq intr_x.args              ; I_ARGS
    dq intr_x.clock             ; I_CLOCK
    dq intr_x.zero              ; I_ENV (simple)
    dq intr_x.zero              ; I_READ_FILE (simple)
    dq intr_x.zero              ; I_WRITE_FILE (simple)
    dq intr_x.random            ; I_RANDOM
    dq intr_x.stream_next       ; I_STREAM_NEXT
    dq intr_x.zero              ; I_PAR_FOR (simple)
    dq intr_x.zero              ; I_PAR_RUN (simple)
    dq intr_x.zero              ; I_PAR_CHUNKS (simple)
    dq intr_x.list_unique       ; I_LIST_UNIQUE
    dq intr_x.list_extend       ; I_LIST_EXTEND
    dq intr_x.mutex_new         ; I_MUTEX_NEW
    dq intr_x.zero              ; I_ATOMIC_NEW (simple)
    dq intr_x.zero              ; I_ATOMIC_ADD (simple)
    dq intr_x.zero              ; I_ATOMIC_GET (simple)
    dq intr_x.zero              ; I_ATOMIC_SET (simple)
    dq intr_x.zero              ; I_SLEEP (simple)
    dq intr_x.now               ; I_NOW
    dq intr_x.zero              ; I_SEED (simple)
    dq intr_x.list_dir          ; I_LIST_DIR
    dq intr_x.zero              ; I_APPEND_FILE (simple)
    dq intr_x.zero              ; I_FILE_EXISTS (simple)
    dq intr_x.zero              ; I_REMOVE_FILE (simple)
    dq intr_x.zero              ; I_WEAK_NEW (simple)
    dq intr_x.weak_get          ; I_WEAK_GET
    dq intr_x.foreign           ; I_FOREIGN
    dq intr_x.cpp_new           ; I_CPP_NEW
    dq intr_x.py_import         ; I_PY_IMPORT
    dq intr_x.py_getattr        ; I_PY_GETATTR
    dq intr_x.py_setattr        ; I_PY_SETATTR
    dq intr_x.py_call           ; I_PY_CALL
    dq intr_x.zero              ; I_PY_GETITEM (simple)
    dq intr_x.zero              ; I_PY_SETITEM (simple)
    dq intr_x.py_to             ; I_PY_TO
    dq intr_x.py_from           ; I_PY_FROM
    dq intr_x.py_binop          ; I_PY_BINOP
    dq intr_x.py_cmp            ; I_PY_CMP
    dq intr_x.zero              ; I_PY_LEN (simple)
    dq intr_x.zero              ; I_PY_ITER (simple)
    dq intr_x.zero              ; I_PY_NEXT (simple)
    dq intr_x.zero              ; I_PY_ATTEMPT (simple)
%if ($ - intr_cases) != (I_PY_ATTEMPT + 1) * 8
    %error "intr_cases does not cover every intrinsic"
%endif
section .text

; ======================================================================== conversions, text building, blocks

; Bounds for conversions: rows of dd kind, dd 0, dq lo, dq hi; a row with kind -1
; ends a table and gives the bounds for every other kind.
%macro BOUNDS 3
    [section .rodata]
    %%lo: db %2, 0
    %%hi: db %3, 0
    [section .data]
    dd %1, 0
    dq %%lo, %%hi
    __SECT__
%endmacro

section .data
align 8
f2i_bounds:                           ; a float made whole, to each integer type
section .text
    BOUNDS TY_I8,  "-128.0", "127.0"
    BOUNDS TY_I16, "-32768.0", "32767.0"
    BOUNDS TY_I32, "-2147483648.0", "2147483647.0"
    BOUNDS TY_U8,  "0.0", "255.0"
    BOUNDS TY_U16, "0.0", "65535.0"
    BOUNDS TY_U32, "0.0", "4294967295.0"
    BOUNDS TY_U64, "0.0", "18446744073709549568.0"
    BOUNDS -1,     "-9223372036854775808.0", "9223372036854774784.0"
section .data
align 8
int_bounds:                           ; a whole number, to each integer type
section .text
    BOUNDS TY_I8,  "INT8_MIN", "INT8_MAX"
    BOUNDS TY_I16, "INT16_MIN", "INT16_MAX"
    BOUNDS TY_I32, "INT32_MIN", "INT32_MAX"
    BOUNDS TY_U8,  "0", "UINT8_MAX"
    BOUNDS TY_U16, "0", "UINT16_MAX"
    BOUNDS TY_U32, "0", "UINT32_MAX"
    BOUNDS TY_U64, "0", "UINT64_MAX"
    BOUNDS TY_CHAR, "0", "0x10FFFF"
    BOUNDS -1,     "INT64_MIN", "INT64_MAX"

; find_bounds(rdi = table, esi = kind): rax = the row for that kind (or the last one)
find_bounds:
    mov rax, rdi
.look:
    mov ecx, [rax]
    cmp ecx, -1
    je .done
    cmp ecx, esi
    je .done
    add rax, 24
    jmp .look
.done:
    ret

; static char *conv_x(CExpr *e): a conversion between number types
;   rbx = e, r12 = to, r13 = v, r14d = loc, r15 = CT
conv_x:
    FRAME 8
    mov rbx, rdi
    mov r12, [rbx + CExpr.type]
    mov rdi, [rbx + CExpr.a]
    call ex
    mov r13, rax
    LOCID rbx + CExpr.loc
    mov r14d, eax
    mov rdi, r12
    call ctype
    mov r15, rax
    mov rdi, r12
    call type_is_float
    test al, al
    jnz .plain
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call type_is_float
    test al, al
    jz .from_int
    lea rdi, [f2i_bounds]
    mov esi, [r12 + Type.kind]
    call find_bounds
    push rax
    push rax
    mov rdi, r12
    call type_str
    pop rcx
    pop rcx
    XFMT `((%s)cs_f2i_check(trunc((double)(%s)), %s, %s, \"%s\", %d))`, r15, r13, [rcx + 8], [rcx + 16], rax, r14
    UNFRAME
.from_int:
    mov rdi, rbx
    call chk
    test al, al
    jz .plain
    lea rdi, [int_bounds]
    mov esi, [r12 + Type.kind]
    call find_bounds
    push rax
    push rax
    mov rdi, r12
    call type_str
    pop rcx
    pop rcx
    XFMT `CS_CONV(%s, %s, %s, %s, \"%s\", %d)`, r15, [rcx + 8], [rcx + 16], r13, rax, r14
    UNFRAME
.plain:
    XFMT "((%s)(%s))", r15, r13
    UNFRAME

; static char *strbuild_x(CExpr *e): a text built from pieces ("...{x}...")
;   rbx = e, r12 = b (the buffer's name), r13d = i, r14 = the piece, r15 = fmt / v,
;   [rbp+.s] = SB s, [rbp+.q] = Seq q
strbuild_x:
    FRAME 144
.s      equ -64
.q      equ -128
.v      equ -136
.width  equ -144
.prec   equ -152
.st     equ -160
.hex    equ -168
.x      equ -176
.pre    equ -184          ; the parts worked out first, or 0
    mov rbx, rdi
    SB_ZERO .s
    call tmpn
    mov r12, rax
    LSBPF .s, "({ cs_buf %s; %s.p = NULL; %s.len = %s.cap = 0; ", r12, r12, r12, r12
    ; a part that can leave early: every part is worked out before the buffer is filled
    mov qword [rbp + .pre], 0
    mov rdi, rbx
    call can_leave
    test al, al
    jz .pieces
    movsxd rdi, dword [rbx + CExpr.nargs]
    lea rdi, [rdi * 8 + 8]
    call xalloc
    mov [rbp + .pre], rax
    xor edi, edi
    xor esi, esi
    call push_escope
    xor r13d, r13d
.early:
    cmp r13d, [rbx + CExpr.nargs]
    jge .early_done
    mov rax, [rbx + CExpr.args]
    mov r14, [rax + r13 * 8]
    mov rdi, r14
    call is_lit
    test al, al
    jnz .early_next
    call tmpn
    mov rcx, [rbp + .pre]
    mov [rcx + r13 * 8], rax
    mov r15, rax
    mov rdi, r14
    call ex
    mov [rbp + .x], rax
    mov rdi, [r14 + CExpr.type]
    call ctype
    LSBPF .s, "%s %s = %s; ", rax, r15, [rbp + .x]
    mov rdi, r15
    mov rsi, [r14 + CExpr.type]
    call scope_add
.early_next:
    inc r13d
    jmp .early
.early_done:
    POP_SCOPE
.pieces:
    xor r13d, r13d
.piece:
    cmp r13d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.args]
    mov r14, [rax + r13 * 8]
    xor r15d, r15d                    ; fmt = e->fmts ? e->fmts[i] : NULL
    mov rax, [rbx + CExpr.fmts]
    test rax, rax
    jz .have_fmt
    mov r15, [rax + r13 * 8]
.have_fmt:
    cmp dword [r14 + CExpr.kind], CE_STR
    jne .value
    test r15, r15
    jnz .value
    cmp dword [r14 + CExpr.slen], 0
    je .next
    mov rdi, [r14 + CExpr.sval]
    mov esi, [r14 + CExpr.slen]
    call c_escape
    LSBPF .s, `cs_buf_put(&%s, \"%s\", %d); `, r12, rax, [r14 + CExpr.slen]
    jmp .next
.value:
    ZERO .q, Seq_size
    mov rax, [rbp + .pre]             ; worked out above: borrowed, then released
    test rax, rax
    jz .borrow
    mov rax, [rax + r13 * 8]
    test rax, rax
    jz .borrow
    mov [rbp + .v], rax
    mov rdi, [r14 + CExpr.type]
    call counted
    test al, al
    jz .have_value
    mov rdi, [r14 + CExpr.type]
    mov rsi, [rbp + .v]
    call release_s
    LSBPF .q + Seq.post, "%s ", rax
    jmp .have_value
.borrow:
    mov rdi, r14
    lea rsi, [rbp + .q]
    call borrow1
    mov [rbp + .v], rax
.have_value:
    LSBSTR .q + Seq.pre
    LSBPF .s, "{ %s", rax
    test r15, r15
    jz .show
    ; the format: [width][.prec][x]
    xor eax, eax
.width_digit:
    movzx ecx, byte [r15]
    sub ecx, '0'
    cmp ecx, 9
    ja .width_done
    imul eax, eax, 10
    add eax, ecx
    inc r15
    jmp .width_digit
.width_done:
    mov [rbp + .width], rax
    mov qword [rbp + .prec], -1
    cmp byte [r15], '.'
    jne .prec_done
    inc r15
    xor eax, eax
.prec_digit:
    movzx ecx, byte [r15]
    sub ecx, '0'
    cmp ecx, 9
    ja .prec_set
    imul eax, eax, 10
    add eax, ecx
    inc r15
    jmp .prec_digit
.prec_set:
    mov [rbp + .prec], rax
.prec_done:
    xor eax, eax
    cmp byte [r15], 'x'
    sete al
    mov [rbp + .hex], rax
    call tmpn
    mov [rbp + .st], rax
    LSBPF .s, "int64_t %s = %s.len; ", rax, r12
    cmp byte [rbp + .hex], 0
    je .not_hex
    LSBPF .s, "cs_show_hex(&%s, (uint64_t)%s); ", r12, [rbp + .v]
    jmp .pad
.not_hex:
    cmp dword [rbp + .prec], 0
    jl .not_fixed
    LSBPF .s, "cs_show_fixed(&%s, (double)%s, %d); ", r12, [rbp + .v], [rbp + .prec]
    jmp .pad
.not_fixed:
    HNAME [r14 + CExpr.type], s_show
    LSBPF .s, "%s(&%s, %s, false); ", rax, r12, [rbp + .v]
.pad:
    cmp dword [rbp + .width], 0
    je .post
    mov rdi, [r14 + CExpr.type]
    call type_is_number
    lea rcx, [s_true]
    lea rdx, [s_false]
    test al, al
    cmovnz rcx, rdx
    LSBPF .s, "cs_pad(&%s, %s, %d, %s); ", r12, [rbp + .st], [rbp + .width], rcx
    jmp .post
.show:
    HNAME [r14 + CExpr.type], s_show
    LSBPF .s, "%s(&%s, %s, false); ", rax, r12, [rbp + .v]
.post:
    LSBSTR .q + Seq.post
    LSBPF .s, "%s } ", rax
.next:
    inc r13d
    jmp .piece
.done:
    LSBPF .s, "cs_buf_take(&%s); })", r12
    mov rdi, [rbp + .s + SB.data]
    mov rsi, [rbp + .s + SB.len]
    call xstrndup
    UNFRAME

; static char *block_x(CExpr *e): a block with a value, as a statement expression
;   rbx = e, r12 = the saved o, r13 = r (the result's name, or NULL), [rbp+.sb] = SB sb
block_x:
    FRAME 24
.sb     equ -64
    mov rbx, rdi
    SB_ZERO .sb
    mov r12, [o]
    lea rax, [rbp + .sb]
    mov [o], rax
    xor edi, edi
    xor esi, esi
    call push_escope
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call st_list
    xor r13d, r13d
    mov rdi, [rbx + CExpr.a]
    test rdi, rdi
    jz .released
    mov rax, [rbx + CExpr.type]
    cmp rax, [t_void]
    je .no_value
    call tmpn
    mov r13, rax
    mov rdi, [rbx + CExpr.a]          ; arguments right to left
    call ex
    mov r14, rax
    mov rdi, [rbx + CExpr.type]
    call ctype
    LINE "%s %s = %s;", rax, r13, r14
    jmp .released
.no_value:
    call ex
    LINE "%s;", rax
.released:
    mov edi, 1
    call pop_escope
    mov [o], r12
    LSBSTR .sb
    test r13, r13
    jz .plain
    XFMT "({ %s %s; })", rax, r13
    UNFRAME
.plain:
    XFMT "({ %s })", rax
    UNFRAME

; ======================================================================== ex

; static char *ex(CExpr *e)
;   Evaluating an expression gives an owned value.
;   rbx = e, r12 = t (e->type), r13d = loc, r14 / r15 = scratch,
;   [rbp+.q] = Seq q, [rbp+.c] = char *c[4]
ex:
    FRAME 712
.q      equ -104           ; Seq (64 bytes)
.c      equ -136          ; char *c[4]
.s      equ -160          ; SB
.args   equ -184          ; SB
.tmpv   equ -360          ; CExpr tmpv (176 bytes)
.base   equ -536          ; CExpr base (176 bytes)
.fake   equ -648          ; CVar fake (112 bytes)
.x      equ -656
.y      equ -664
.z      equ -672
.w      equ -680
.v      equ -688
.u      equ -696
.r      equ -704
.i      equ -712
.ops    equ -736          ; CExpr *ops[2] (16 bytes)
.cx     equ -744
.bx     equ -752
    mov rbx, rdi
    mov r12, [rbx + CExpr.type]
    cmp dword [r12 + Type.kind], TY_ERROR
    je .zero
    call is_path
    test al, al
    jz .not_path
    mov rdi, rbx
    call peek
    mov ecx, [rbx + CExpr.kind]
    cmp ecx, CE_STR
    je .done
    cmp ecx, CE_NONE
    je .done
    mov rdi, r12
    mov rsi, rax
    call retain_x
    UNFRAME
.not_path:
    LOCID rbx + CExpr.loc
    mov r13d, eax
    ZERO .q, Seq_size
    ZERO .c, 32
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_SLICE
    ja .zero
    lea rcx, [ex_cases]
    jmp [rcx + rax * 8]
.zero:
    lea rax, [s_zero]
.done:
    UNFRAME

; ways out: wrap(type, &q, rdx = value)
.wrap_t:
    mov rdi, r12
    jmp .wrap_rdi
.wrap_bool:
    mov rdi, [t_bool]
    jmp .wrap_rdi
.wrap_int:
    mov rdi, [t_int]
.wrap_rdi:
    lea rsi, [rbp + .q]
    call wrap
    UNFRAME
; wrap(t, &q, retain_x(t, rax))
.wrap_retained:
    mov rdi, r12
    mov rsi, rax
    call retain_x
    mov rdx, rax
    jmp .wrap_t

; borrow_all({ e->a, e->b }, 2, c, &q)
.borrow_ab:
    sub rsp, 8
    mov rax, [rbx + CExpr.a]
    mov [rbp + .ops], rax
    mov rax, [rbx + CExpr.b]
    mov [rbp + .ops + 8], rax
    lea rdi, [rbp + .ops]
    mov esi, 2
    lea rdx, [rbp + .c]
    lea rcx, [rbp + .q]
    call borrow_all
    add rsp, 8
    ret

; rax = borrow1(e->a, &q)
.borrow_a:
    sub rsp, 8
    mov rdi, [rbx + CExpr.a]
    lea rsi, [rbp + .q]
    call borrow1
    add rsp, 8
    ret

.map_get:
    call .borrow_a
    mov r14, rax                      ; m
    SCOPE_SEQ rbp + .q, 0             ; the map is released if the key leaves early
    mov rdi, [rbx + CExpr.b]
    lea rsi, [rbp + .q]
    call addr_of
    mov r15, rax                      ; k
    POP_SCOPE
    mov rdi, [rbx + CExpr.a]          ; arguments right to left
    mov rdi, [rdi + CExpr.type]
    call map_tds
    mov [rbp + .x], rax
    mov rdi, r12
    call ctype
    XFMT "(*(%s *)cs_map_get(%s, %s, %s, %d))", rax, r14, r15, [rbp + .x], r13
    jmp .wrap_retained

.part:                                ; CE_FIELD, CE_TUPLE_GET, CE_ENUM_GET, CE_INDEX
    ; the base is a temporary: take the part out, then let the rest go
    lea rdi, [rbp + .tmpv]            ; tmpv = *e
    mov rsi, rbx
    mov ecx, CExpr_size / 8
    rep movsq
    ZERO .fake, CVar_size
    call tmpn
    mov r14, rax                      ; b
    cmp dword [rbx + CExpr.kind], CE_INDEX
    jne .part_base
    call .borrow_ab
    mov rdi, rbx
    call chk
    mov r15d, eax
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp rax, [t_string]
    sete byte [rbp + .x]              ; is_str
    cmp dword [rbx + CExpr.index2], 0
    je .idx_start
    test r15b, r15b
    jz .idx_end_plain
    XFMT "cs_idx_end(%s, %s->len, %d)", [rbp + .c + 8], [rbp + .c], r13
    jmp .idx_have
.idx_end_plain:
    XFMT "(%s->len - %s)", [rbp + .c], [rbp + .c + 8]
    jmp .idx_have
.idx_start:
    mov rax, [rbp + .c + 8]
    test r15b, r15b
    jz .idx_have
    lea rcx, [s_false]
    lea rdx, [s_true]
    cmp byte [rbp + .x], 0
    cmovne rcx, rdx
    XFMT "cs_idx(%s, %s->len, %d, %s)", [rbp + .c + 8], [rbp + .c], r13, rcx
.idx_have:
    mov r15, rax                      ; idx
    cmp byte [rbp + .x], 0
    je .idx_list
    XFMT "%s->d[%s]", [rbp + .c], r15
    mov rdx, rax
    jmp .wrap_t
.idx_list:
    mov rdi, r12
    call ctype
    XFMT "((%s *)%s->data)[%s]", rax, [rbp + .c], r15
    jmp .wrap_retained
.part_base:
    mov rdi, [rbx + CExpr.a]          ; arguments right to left
    call ex
    mov r15, rax
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, r14, r15
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call counted
    test al, al
    jz .part_peek
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    mov rsi, r14
    call release_s
    LSBPF .q + Seq.post, "%s ", rax
.part_peek:
    mov [rbp + .fake + CVar.cname], r14
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    mov [rbp + .fake + CVar.type], rax
    ZERO .base, CExpr_size
    mov dword [rbp + .base + CExpr.kind], CE_VAR
    mov [rbp + .base + CExpr.type], rax
    lea rax, [rbp + .fake]
    mov [rbp + .base + CExpr.var], rax
    lea rax, [rbp + .base]
    mov [rbp + .tmpv + CExpr.a], rax
    lea rdi, [rbp + .tmpv]
    call peek
    jmp .wrap_retained

.opt_get:
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call type_opt_is_pointer
    mov r14d, eax
    mov rdi, [rbx + CExpr.a]
    call ex
    test r14b, r14b
    jnz .done
    XFMT "(%s).v", rax
    UNFRAME

.cast:
    mov rdi, [rbx + CExpr.a]          ; arguments right to left
    call ex
    mov r14, rax
    mov rdi, r12
    call ctype
    XFMT "((%s)%s)", rax, r14
    UNFRAME

.unop:
    cmp dword [rbx + CExpr.op], OP_BITNOT
    jne .neg
    mov rdi, [rbx + CExpr.a]
    call ex
    mov r14, rax
    mov rdi, r12
    call ctype
    XFMT "((%s)~(%s))", rax, r14
    UNFRAME
.neg:
    mov rdi, rbx
    call chk
    test al, al
    jz .neg_plain
    mov rdi, r12
    call type_is_int
    test al, al
    jz .neg_plain
    mov rdi, [rbx + CExpr.a]          ; arguments right to left
    call ex
    mov r14, rax
    mov rdi, r12
    call int_min
    mov r15, rax
    mov rdi, r12
    call ctype
    XFMT "CS_NEG(%s, %s, %s, %d)", rax, r15, r14, r13
    UNFRAME
.neg_plain:
    mov rdi, [rbx + CExpr.a]
    call ex
    XFMT "(-(%s))", rax
    UNFRAME

.binop:
    call .borrow_ab
    mov rdi, r12
    call ctype
    mov r14, rax                      ; CT
    mov rdi, r12
    call type_is_float
    test al, al
    jz .bin_int
    mov eax, [rbx + CExpr.op]
    cmp eax, OP_MOD
    jne .bin_float_op
    XFMT "fmod(%s, %s)", [rbp + .c], [rbp + .c + 8]
    jmp .bin_wrap
.bin_float_op:
    lea rcx, [s_div]
    cmp eax, OP_ADD
    lea rdx, [s_add]
    cmove rcx, rdx
    cmp eax, OP_SUB
    lea rdx, [s_sub]
    cmove rcx, rdx
    cmp eax, OP_MUL
    lea rdx, [s_mul]
    cmove rcx, rdx
    XFMT "(%s %s %s)", [rbp + .c], rcx, [rbp + .c + 8]
    jmp .bin_wrap
.bin_int:
    mov rdi, r12
    call type_is_signed
    mov [rbp + .y], rax               ; sg
    mov rdi, rbx
    call chk
    mov [rbp + .z], rax               ; chk(e)
    mov eax, [rbx + CExpr.op]
    cmp eax, OP_ADD
    je .bin_add
    cmp eax, OP_SUB
    je .bin_sub
    cmp eax, OP_MUL
    je .bin_mul
    cmp eax, OP_DIV
    je .bin_div
    cmp eax, OP_MOD
    je .bin_mod
    cmp eax, OP_SHL
    je .bin_shl
    cmp eax, OP_SHR
    je .bin_shr
    cmp eax, OP_BAND
    je .bin_band
    cmp eax, OP_BOR
    je .bin_bor
    XFMT "((%s)(%s ^ %s))", r14, [rbp + .c], [rbp + .c + 8]
    jmp .bin_wrap
.bin_band:
    XFMT "((%s)(%s & %s))", r14, [rbp + .c], [rbp + .c + 8]
    jmp .bin_wrap
.bin_bor:
    XFMT "((%s)(%s | %s))", r14, [rbp + .c], [rbp + .c + 8]
    jmp .bin_wrap
.bin_add:
    lea r15, [s_ADD]
    lea rax, [s_add]
    jmp .bin_arith
.bin_sub:
    lea r15, [s_SUB]
    lea rax, [s_sub]
    jmp .bin_arith
.bin_mul:
    lea r15, [s_MUL]
    lea rax, [s_mul]
.bin_arith:                           ; r15 = nm, rax = op
    mov [rbp + .w], rax
    cmp byte [rbx + CExpr.wrapping], 0
    je .bin_not_wrapping
    mov rdi, r12
    call uint_of
    XFMT "CS_WRAP(%s, %s, %s, %s, %s)", r14, rax, [rbp + .c], [rbp + .w], [rbp + .c + 8]
    jmp .bin_wrap
.bin_not_wrapping:
    cmp byte [rbp + .z], 0
    je .bin_arith_plain
    XFMT "CS_%s(%s, %s, %s, %d)", r15, r14, [rbp + .c], [rbp + .c + 8], r13
    jmp .bin_wrap
.bin_arith_plain:
    XFMT "(%s %s %s)", [rbp + .c], [rbp + .w], [rbp + .c + 8]
    jmp .bin_wrap
.bin_div:
    lea r15, [s_DIV]
    lea rax, [s_div]
    jmp .bin_divmod
.bin_mod:
    lea r15, [s_MOD]
    lea rax, [s_mod]
.bin_divmod:                          ; r15 = nm, rax = op
    cmp byte [rbp + .z], 0
    jne .bin_divmod_checked
    XFMT "((%s)(%s %s %s))", r14, [rbp + .c], rax, [rbp + .c + 8]
    jmp .bin_wrap
.bin_divmod_checked:
    cmp byte [rbp + .y], 0
    je .bin_divmod_unsigned
    mov rdi, r12
    call int_min
    XFMT "CS_%sS(%s, %s, %s, %s, %d)", r15, r14, rax, [rbp + .c], [rbp + .c + 8], r13
    jmp .bin_wrap
.bin_divmod_unsigned:
    XFMT "CS_%sU(%s, %s, %s, %d)", r15, r14, [rbp + .c], [rbp + .c + 8], r13
    jmp .bin_wrap
.bin_shl:
    cmp byte [rbp + .z], 0
    je .bin_shl_plain
    mov rdi, r12                      ; arguments right to left
    call type_bits
    mov [rbp + .w], rax
    mov rdi, r12
    call uint_of
    XFMT "CS_SHL(%s, %s, %d, %s, %s, %d)", r14, rax, [rbp + .w], [rbp + .c], [rbp + .c + 8], r13
    jmp .bin_wrap
.bin_shl_plain:
    mov rdi, r12
    call uint_of
    XFMT "((%s)((%s)%s << %s))", r14, rax, [rbp + .c], [rbp + .c + 8]
    jmp .bin_wrap
.bin_shr:
    cmp byte [rbp + .z], 0
    je .bin_shr_plain
    mov rdi, r12
    call type_bits
    XFMT "CS_SHR(%s, %d, %s, %s, %d)", r14, rax, [rbp + .c], [rbp + .c + 8], r13
    jmp .bin_wrap
.bin_shr_plain:
    XFMT "((%s)(%s >> %s))", r14, [rbp + .c], [rbp + .c + 8]
.bin_wrap:
    mov rdx, rax
    jmp .wrap_t

.cmp:
    call .borrow_ab
    mov r14, [rbx + CExpr.a]
    mov r14, [r14 + CExpr.type]       ; ot
    mov eax, [rbx + CExpr.op]
    lea r15, [s_ge]
    cmp eax, OP_EQ
    lea rcx, [s_eqeq]
    cmove r15, rcx
    cmp eax, OP_NE
    lea rcx, [s_ne]
    cmove r15, rcx
    cmp eax, OP_LT
    lea rcx, [s_lt]
    cmove r15, rcx
    cmp eax, OP_LE
    lea rcx, [s_le]
    cmove r15, rcx
    cmp eax, OP_GT
    lea rcx, [s_gt]
    cmove r15, rcx
    mov rdi, r14
    call is_scalar
    test al, al
    jz .cmp_helper
    XFMT "(%s %s %s)", [rbp + .c], r15, [rbp + .c + 8]
    jmp .cmp_wrap
.cmp_helper:
    cmp dword [rbx + CExpr.op], OP_EQ
    jne .cmp_ne
    HNAME r14, s_eq
    XFMT "%s(%s, %s)", rax, [rbp + .c], [rbp + .c + 8]
    jmp .cmp_wrap
.cmp_ne:
    cmp dword [rbx + CExpr.op], OP_NE
    jne .cmp_order
    HNAME r14, s_eq
    XFMT "(!%s(%s, %s))", rax, [rbp + .c], [rbp + .c + 8]
    jmp .cmp_wrap
.cmp_order:
    HNAME r14, s_cmp
    XFMT "(%s(%s, %s) %s 0)", rax, [rbp + .c], [rbp + .c + 8], r15
.cmp_wrap:
    mov rdx, rax
    jmp .wrap_bool

.and:
    lea r15, [fmt_and]
    jmp .two
.or:
    lea r15, [fmt_or]
.two:                                 ; arguments right to left: b, then a
    mov rdi, [rbx + CExpr.b]
    call ex
    mov r14, rax
    mov rdi, [rbx + CExpr.a]
    call ex
    XFMT r15, rax, r14
    UNFRAME
.not:
    mov rdi, [rbx + CExpr.a]
    call ex
    XFMT "(!%s)", rax
    UNFRAME
.cond:
    mov rdi, [rbx + CExpr.c]          ; arguments right to left
    call ex
    mov r14, rax
    mov rdi, [rbx + CExpr.b]
    call ex
    mov r15, rax
    mov rdi, [rbx + CExpr.a]
    call ex
    XFMT "(%s ? %s : %s)", rax, r15, r14
    UNFRAME

.call:
    mov rdi, rbx
    call call_x
    UNFRAME

.call_iface:
    call tmpn
    mov r14, rax                      ; r
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi]
    call ex
    LSBPF .q + Seq.pre, "cs_iface %s = %s; ", r14, rax
    SB_ZERO .args
    LSBPF .args, "%s.obj", r14
    ; what is already worked out is released if a later argument leaves early (`try`)
    xor edi, edi
    xor esi, esi
    call push_escope
    mov rsi, [rbx + CExpr.args]
    mov rsi, [rsi]
    mov rsi, [rsi + CExpr.type]
    mov rdi, r14
    call scope_add
    mov r15d, 1
.iface_arg:
    cmp r15d, [rbx + CExpr.nargs]
    jge .iface_args_done
    call tmpn
    mov [rbp + .x], rax               ; tn
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    jz .iface_value
    cmp byte [rax + r15], 0
    je .iface_value
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + r15 * 8]
    lea rsi, [rbp + .q]
    call lv
    mov [rbp + .y], rax
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + r15 * 8]
    mov rdi, [rdi + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s *%s = &%s; ", rax, [rbp + .x], [rbp + .y]
    jmp .iface_arg_done
.iface_value:
    mov rdi, [rbx + CExpr.args]       ; arguments right to left
    mov rdi, [rdi + r15 * 8]
    call ex
    mov [rbp + .y], rax
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + r15 * 8]
    mov rdi, [rdi + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, [rbp + .x], [rbp + .y]
    mov rsi, [rbx + CExpr.args]
    mov rsi, [rsi + r15 * 8]
    mov rsi, [rsi + CExpr.type]
    mov rdi, [rbp + .x]
    call scope_add
.iface_arg_done:
    LSBPF .args, ", %s", [rbp + .x]
    inc r15d
    jmp .iface_arg
.iface_args_done:
    xor edi, edi
    call pop_escope
    LSBSTR .args                      ; arguments right to left
    mov [rbp + .y], rax
    lea rsi, [s_void_p]
    INVOKE fnptr_cast, r12, rsi, [rbx + CExpr.args], 1, [rbx + CExpr.nargs], [rbx + CExpr.refs]
    XFMT "(%s%s.tab[%d])(%s)", rax, r14, [rbx + CExpr.index], [rbp + .y]
    mov rdx, rax
    jmp .wrap_t

.call_closure:
    call .borrow_a
    mov r14, rax                      ; f
    mov rdi, [rbx + CExpr.a]
    call is_path
    test al, al
    jz .clo_args
    cmp dword [rbx + CExpr.nargs], 0
    je .clo_args
    ; the function value is read before its arguments are worked out
    call tmpn
    mov r15, rax
    LSBPF .q + Seq.pre, "cs_closure *%s = %s; ", r15, r14
    mov r14, r15
.clo_args:
    SB_ZERO .args
    LSBPUTS .args, r14
    SCOPE_SEQ rbp + .q, 0             ; released if an argument leaves early: a function value worked out here
    xor r15d, r15d
.clo_arg:
    cmp r15d, [rbx + CExpr.nargs]
    jge .clo_args_done
    call tmpn
    mov [rbp + .x], rax
    mov rdi, [rbx + CExpr.args]       ; arguments right to left
    mov rdi, [rdi + r15 * 8]
    call ex
    mov [rbp + .y], rax
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + r15 * 8]
    mov rdi, [rdi + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, [rbp + .x], [rbp + .y]
    mov rsi, [rbx + CExpr.args]
    mov rsi, [rsi + r15 * 8]
    mov rsi, [rsi + CExpr.type]
    mov rdi, [rbp + .x]
    call scope_add
    LSBPF .args, ", %s", [rbp + .x]
    inc r15d
    jmp .clo_arg
.clo_args_done:
    xor edi, edi
    call pop_escope
    LSBSTR .args                      ; arguments right to left
    mov [rbp + .y], rax
    lea rsi, [s_cs_closure_p]
    INVOKE fnptr_cast, r12, rsi, [rbx + CExpr.args], 0, [rbx + CExpr.nargs], 0
    XFMT "(%s%s->fn)(%s)", rax, r14, [rbp + .y]
    mov rdx, rax
    jmp .wrap_t

.intr:
    mov rdi, rbx
    call intr_x
    UNFRAME

; ---- making values: the new value is released if a later part stops the program
.list:
    mov r15, [r12 + Type.elem]        ; et
    call tmpn
    mov r14, rax                      ; l
    SB_ZERO .s
    mov rdi, r15
    call td
    LSBPF .s, "({ cs_list *%s = cs_list_new(%s, %d); ", r14, rax, [rbx + CExpr.nargs]
    call .scope_value
    mov qword [rbp + .i], 0
.list_item:
    mov eax, [rbp + .i]
    cmp eax, [rbx + CExpr.nargs]
    jge .made
    mov rdi, [rbx + CExpr.args]       ; arguments right to left
    mov rdi, [rdi + rax * 8]
    call ex
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    mov ecx, [rbp + .i]
    lea edx, [rcx + 1]
    LSBPF .s, "((%s *)%s->data)[%d] = %s; %s->len = %d; ", rax, r14, rcx, [rbp + .x], r14, rdx
    inc qword [rbp + .i]
    jmp .list_item

; .scope_value: push_escope(0, 0); scope_add(r14, t)
.scope_value:
    sub rsp, 8
    xor edi, edi
    xor esi, esi
    call push_escope
    mov rdi, r14
    mov rsi, r12
    call scope_add
    add rsp, 8
    ret

; the end of every value made: pop_escope(false); s += "<name>; })"
.made:
    xor edi, edi
    call pop_escope
    LSBPF .s, "%s; })", r14
    mov rdi, [rbp + .s + SB.data]
    mov rsi, [rbp + .s + SB.len]
    call xstrndup
    UNFRAME

.map:
    call tmpn
    mov r14, rax                      ; m
    SB_ZERO .s
    LSBPF .s, "({ cs_map *%s = cs_map_new(); ", r14
    call .scope_value
    mov qword [rbp + .i], 0
    cmp dword [rbx + CExpr.kind], CE_SET
    jne .map_pair
.set_item:
    mov eax, [rbp + .i]
    cmp eax, [rbx + CExpr.nargs]
    jge .made
    mov rdx, [rbx + CExpr.args]
    mov rdx, [rdx + rax * 8]
    mov rdi, r14
    mov rsi, r12
    xor ecx, ecx
    call map_put_x
    LSBPF .s, "{ %s } ", rax
    inc qword [rbp + .i]
    jmp .set_item
.map_pair:
    mov eax, [rbp + .i]
    inc eax
    cmp eax, [rbx + CExpr.nargs]
    jge .made
    call tmpn
    mov [rbp + .v], rax               ; kt
    call tmpn
    mov [rbp + .u], rax               ; v
    call tmpn
    mov [rbp + .r], rax               ; ex_
    call tmpn
    mov r15, rax                      ; slot
    ; the key, then the value; the key is released if the value leaves early
    mov eax, [rbp + .i]
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + rax * 8]
    call ex
    mov [rbp + .tmpv + 16], rax       ; kx (tmpv's room is free here)
    xor edi, edi
    xor esi, esi
    call push_escope
    mov rdi, [rbp + .v]
    mov rsi, [r12 + Type.elem]
    call scope_add
    mov eax, [rbp + .i]
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + rax * 8 + 8]
    call ex
    mov [rbp + .tmpv], rax            ; vx
    xor edi, edi
    call pop_escope
    ; arguments right to left
    XFMT "(*%s)", r15
    mov rsi, rax
    mov rdi, [r12 + Type.val]
    call release_s
    mov [rbp + .x], rax
    mov rdi, [r12 + Type.elem]
    mov rsi, [rbp + .v]
    call release_s
    mov [rbp + .y], rax
    mov rdi, r12
    call map_tds
    mov [rbp + .z], rax
    mov rdi, [r12 + Type.val]
    call ctype
    mov [rbp + .w], rax
    mov rdi, [r12 + Type.val]
    call ctype
    mov [rbp + .tmpv + 8], rax
    mov rdi, [r12 + Type.elem]
    call ctype
    LSBPF .s, "{ %s %s = %s; %s %s = %s; bool %s; %s *%s = cs_map_put(&%s, &%s, %s, &%s); if (%s) { %s %s } *%s = %s; } ", rax, [rbp + .v], [rbp + .tmpv + 16], [rbp + .tmpv + 8], [rbp + .u], [rbp + .tmpv], [rbp + .r], [rbp + .w], r15, r14, [rbp + .v], [rbp + .z], [rbp + .r], [rbp + .r], [rbp + .y], [rbp + .x], r15, [rbp + .u]
    add qword [rbp + .i], 2
    jmp .map_pair

.tuple:
    call tmpn
    mov r14, rax                      ; r
    SB_ZERO .s
    mov rdi, r12
    call ctype
    LSBPF .s, "({ %s %s = {0}; ", rax, r14
    call .scope_value
    mov qword [rbp + .i], 0
.tuple_item:
    mov eax, [rbp + .i]
    cmp eax, [rbx + CExpr.nargs]
    jge .made
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + rax * 8]
    call ex
    LSBPF .s, "%s.f%d = %s; ", r14, [rbp + .i], rax
    inc qword [rbp + .i]
    jmp .tuple_item

.enum:
    mov rdi, r12
    call type_is_boxed_enum
    test al, al
    jnz .enum_boxed
    XFMT "((int32_t)%d)", [rbx + CExpr.index]
    UNFRAME
.enum_boxed:
    cmp dword [rbx + CExpr.nargs], 0
    jne .enum_alloc
    mov rdi, r12
    call need
    XFMT "(&T%d_c%d)", [r12 + Type.id], [rbx + CExpr.index]
    UNFRAME
.enum_alloc:
    call tmpn
    mov r14, rax                      ; r
    SB_ZERO .s
    mov rdi, r12
    call ctype
    LSBPF .s, "({ %s%s = cs_small_alloc0(sizeof(T%d)); %s->rc = 1; %s->tag = %d; ", rax, r14, [r12 + Type.id], r14, r14, [rbx + CExpr.index]
    call .scope_value
    mov qword [rbp + .i], 0
.enum_item:
    mov eax, [rbp + .i]
    cmp eax, [rbx + CExpr.nargs]
    jge .made
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + rax * 8]
    call ex
    LSBPF .s, "%s->u.c%d.f%d = %s; ", r14, [rbx + CExpr.index], [rbp + .i], rax
    inc qword [rbp + .i]
    jmp .enum_item

.new:
    call tmpn
    mov r14, rax                      ; r
    SB_ZERO .s
    mov rdi, r12
    call ctype
    mov ecx, [r12 + Type.id]
    LSBPF .s, "({ %s%s = cs_small_alloc0(sizeof(T%d)); ((cs_obj *)%s)->rc = 1; ((cs_obj *)%s)->cls = &cls_%d; CS_LEAK_NEW(&cls_%d); ", rax, r14, rcx, r14, r14, rcx, rcx
    call .scope_value
    mov qword [rbp + .i], 0
.new_item:
    mov eax, [rbp + .i]
    cmp eax, [rbx + CExpr.nargs]
    jge .made
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + rax * 8]
    call ex
    LSBPF .s, "%s->f%d = %s; ", r14, [rbp + .i], rax
    inc qword [rbp + .i]
    jmp .new_item

.closure:
    mov r15, [rbx + CExpr.fn]         ; f
    cmp dword [r15 + Func.ncaptures], 0
    jne .closure_alloc
    XFMT "(&clo_%d)", [r15 + Func.id]
    UNFRAME
.closure_alloc:
    call tmpn
    mov r14, rax                      ; r
    SB_ZERO .s
    mov eax, [r15 + Func.id]
    LSBPF .s, "({ struct Clo_%d *%s = cs_small_alloc0(sizeof(struct Clo_%d)); %s->hdr.rc = 1; %s->hdr.fn = (void *)%s; %s->hdr.drop = dropclo_%d; %s->hdr.size = sizeof(struct Clo_%d); ", rax, r14, rax, r14, r14, [r15 + Func.cname], r14, rax, r14, rax
    mov qword [rbp + .i], 0
.capture:
    mov eax, [rbp + .i]
    cmp eax, [r15 + Func.ncaptures]
    jge .captures_done
    mov rcx, [r15 + Func.captures]
    mov rcx, [rcx + rax * 8]
    mov ecx, [rcx + CVar.id]
    mov [rbp + .x], rcx
    mov rdx, [rbx + CExpr.refs]
    test rdx, rdx
    jz .capture_value
    cmp byte [rdx + rax], 0
    je .capture_value
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + rax * 8]
    mov rdi, [rdi + CExpr.var]
    call cv
    LSBPF .s, "%s->c%d = &%s; ", r14, [rbp + .x], rax
    jmp .capture_next
.capture_value:
    mov rdi, [rbx + CExpr.args]
    mov rdi, [rdi + rax * 8]
    call ex
    LSBPF .s, "%s->c%d = %s; ", r14, [rbp + .x], rax
.capture_next:
    inc qword [rbp + .i]
    jmp .capture
.captures_done:
    LSBPF .s, "(cs_closure *)%s; })", r14
    mov rdi, [rbp + .s + SB.data]
    mov rsi, [rbp + .s + SB.len]
    call xstrndup
    UNFRAME

.funcref:
    mov rdi, [rbx + CExpr.fn]
    call need_thunk
    mov rax, [rbx + CExpr.fn]
    XFMT "(&clo_%d)", [rax + Func.id]
    UNFRAME

.conv:
    mov rdi, rbx
    call conv_x
    UNFRAME

.opt_wrap:
    mov rdi, r12
    call type_opt_is_pointer
    test al, al
    jz .opt_wrap_struct
    mov rdi, [rbx + CExpr.a]
    call ex
    UNFRAME
.opt_wrap_struct:
    mov rdi, [rbx + CExpr.a]          ; arguments right to left
    call ex
    mov r14, rax
    mov rdi, r12
    call ctype
    XFMT "((%s){ true, %s })", rax, r14
    UNFRAME

.opt_has:
    call .borrow_a
    mov r14, rax
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call type_opt_is_pointer
    test al, al
    jz .has_struct
    XFMT "(%s != NULL)", r14
    jmp .has_wrap
.has_struct:
    XFMT "%s.has", r14
.has_wrap:
    mov rdx, rax
    jmp .wrap_bool

.enum_tag:
    call .borrow_a
    mov r14, rax
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call type_is_boxed_enum
    test al, al
    jz .tag_plain
    XFMT "((int64_t)%s->tag)", r14
    jmp .tag_wrap
.tag_plain:
    XFMT "((int64_t)%s)", r14
.tag_wrap:
    mov rdx, rax
    jmp .wrap_int

.is:
    call .borrow_a
    mov r14, rax
    mov rdi, [rbx + CExpr.type2]
    call need
    mov rax, [rbx + CExpr.type2]
    XFMT "cs_obj_is((cs_obj *)%s, &cls_%d)", r14, [rax + Type.id]
    mov rdx, rax
    jmp .wrap_bool

.to_iface:
    call tmpn
    mov r14, rax                      ; v
    mov r15, [rbx + CExpr.a]
    mov r15, [r15 + CExpr.type]
    cmp dword [r15 + Type.kind], TY_STRUCT
    jne .to_iface_obj
    mov rdi, r15
    call need
    mov rdi, [rbx + CExpr.a]
    call can_leave
    test al, al
    jnz .to_iface_early
    mov rdi, [rbx + CExpr.a]
    call ex
    mov ecx, [r15 + Type.id]          ; sid
    XFMT "({ struct B%d *%s = cs_small_alloc0(sizeof(struct B%d)); %s->hdr.rc = 1; %s->hdr.cls = &cls_%d; CS_LEAK_NEW(&cls_%d); %s->v = %s; (cs_iface){ (cs_obj *)%s, cs_find_itab(&cls_%d, %d) }; })", rcx, r14, rcx, r14, r14, rcx, rcx, r14, rax, r14, rcx, [r12 + Type.id]
    UNFRAME
.to_iface_early:
    ; it can leave early: worked out before the box exists
    call tmpn
    mov [rbp + .x], rax               ; sv
    mov rdi, [rbx + CExpr.a]
    call ex
    mov [rbp + .y], rax
    mov rdi, r15
    call ctype
    mov ecx, [r15 + Type.id]          ; sid
    XFMT "({ %s %s = %s; struct B%d *%s = cs_small_alloc0(sizeof(struct B%d)); %s->hdr.rc = 1; %s->hdr.cls = &cls_%d; CS_LEAK_NEW(&cls_%d); %s->v = %s; (cs_iface){ (cs_obj *)%s, cs_find_itab(&cls_%d, %d) }; })", rax, [rbp + .x], [rbp + .y], rcx, r14, rcx, r14, r14, rcx, rcx, r14, [rbp + .x], r14, rcx, [r12 + Type.id]
    UNFRAME
.to_iface_obj:
    mov rdi, [rbx + CExpr.a]          ; arguments right to left
    call ex
    mov [rbp + .x], rax
    mov rdi, r15
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; ", rax, r14, [rbp + .x]
    XFMT "((cs_iface){ (cs_obj *)%s, cs_find_itab(((cs_obj *)%s)->cls, %d) })", r14, r14, [r12 + Type.id]
    mov rdx, rax
    jmp .wrap_t

.block:
    mov rdi, rbx
    call block_x
    UNFRAME

.strbuild:
    mov rdi, rbx
    call strbuild_x
    UNFRAME

.range:
    call tmpn
    mov r14, rax                      ; r
    mov rdi, [rbx + CExpr.b]          ; arguments right to left
    call ex
    mov r15, rax
    mov rdi, [rbx + CExpr.a]
    call ex
    XFMT "({ cs_range %s; %s.lo = %s; %s.hi = %s; %s; })", r14, r14, rax, r14, r15, r14
    UNFRAME

.slice:
    call .borrow_a
    mov [rbp + .x], rax               ; b
    call tmpn
    mov r14, rax                      ; base
    call tmpn
    mov r15, rax                      ; lo
    call tmpn
    mov [rbp + .y], rax               ; hi
    SCOPE_SEQ rbp + .q, 0             ; released if a bound leaves early
    ; arguments right to left: the end, the start, the C type
    mov rdi, [rbx + CExpr.c]
    test rdi, rdi
    jz .slice_to_len
    call ex
    jmp .slice_end
.slice_to_len:
    XFMT "%s->len", r14
.slice_end:
    mov [rbp + .z], rax
    lea rax, [s_zero]
    mov rdi, [rbx + CExpr.b]
    test rdi, rdi
    jz .slice_start
    call ex
.slice_start:
    mov [rbp + .w], rax
    POP_SCOPE
    mov rdi, [rbx + CExpr.a]
    mov rdi, [rdi + CExpr.type]
    call ctype
    LSBPF .q + Seq.pre, "%s %s = %s; int64_t %s = %s; int64_t %s = %s; ", rax, r14, [rbp + .x], r15, [rbp + .w], [rbp + .y], [rbp + .z]
    mov rdi, rbx
    call chk
    lea rcx, [s_false]
    lea rdx, [s_true]
    test al, al
    cmovnz rcx, rdx
    mov [rbp + .v], rcx
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp rax, [t_string]
    jne .slice_list
    XFMT "cs_str_slice(%s, %s, %s, %d, %s)", r14, r15, [rbp + .y], r13, [rbp + .v]
    mov rdx, rax
    jmp .wrap_t
.slice_list:
    mov rdi, [r12 + Type.elem]
    call td
    XFMT "cs_list_slice(%s, %s, %s, %s, %d, %s)", r14, r15, [rbp + .y], rax, r13, [rbp + .v]
    mov rdx, rax
    jmp .wrap_t

section .rodata
fmt_and:        db "(%s && %s)", 0
fmt_or:         db "(%s || %s)", 0
s_add:          db "+", 0
s_sub:          db "-", 0
s_mul:          db "*", 0
s_div:          db "/", 0
s_mod:          db "%", 0
s_ADD:          db "ADD", 0
s_SUB:          db "SUB", 0
s_MUL:          db "MUL", 0
s_DIV:          db "DIV", 0
s_MOD:          db "MOD", 0
s_eqeq:         db "==", 0
s_ne:           db "!=", 0
s_lt:           db "<", 0
s_le:           db "<=", 0
s_gt:           db ">", 0
s_ge:           db ">=", 0
align 8
; ex's case for each expression kind (paths never get here)
ex_cases:
    dq ex.zero              ; CE_INT
    dq ex.zero              ; CE_FLOAT
    dq ex.zero              ; CE_BOOL
    dq ex.zero              ; CE_STR
    dq ex.zero              ; CE_NONE
    dq ex.zero              ; CE_VAR
    dq ex.part              ; CE_FIELD
    dq ex.part              ; CE_TUPLE_GET
    dq ex.part              ; CE_INDEX
    dq ex.map_get           ; CE_MAP_GET
    dq ex.opt_get           ; CE_OPT_GET
    dq ex.part              ; CE_ENUM_GET
    dq ex.unop              ; CE_UNOP
    dq ex.binop             ; CE_BINOP
    dq ex.cmp               ; CE_CMP
    dq ex.and               ; CE_AND
    dq ex.or                ; CE_OR
    dq ex.not               ; CE_NOT
    dq ex.cond              ; CE_COND
    dq ex.call              ; CE_CALL
    dq ex.call              ; CE_CALL_VIRT
    dq ex.call_iface        ; CE_CALL_IFACE
    dq ex.call_closure      ; CE_CALL_CLOSURE
    dq ex.intr              ; CE_INTR
    dq ex.list              ; CE_LIST
    dq ex.map               ; CE_MAP
    dq ex.map               ; CE_SET
    dq ex.tuple             ; CE_TUPLE
    dq ex.tuple             ; CE_STRUCT
    dq ex.enum              ; CE_ENUM
    dq ex.new               ; CE_NEW
    dq ex.closure           ; CE_CLOSURE
    dq ex.funcref           ; CE_FUNCREF
    dq ex.conv              ; CE_CONV
    dq ex.opt_wrap          ; CE_OPT_WRAP
    dq ex.opt_has           ; CE_OPT_HAS
    dq ex.enum_tag          ; CE_ENUM_TAG
    dq ex.is                ; CE_IS
    dq ex.cast              ; CE_DOWNCAST
    dq ex.cast              ; CE_UPCAST
    dq ex.to_iface          ; CE_TO_IFACE
    dq ex.block             ; CE_BLOCK
    dq ex.strbuild          ; CE_STRBUILD
    dq ex.range             ; CE_RANGE
    dq ex.slice             ; CE_SLICE
%if ($ - ex_cases) != (CE_SLICE + 1) * 8
    %error "ex_cases does not cover every CEKind"
%endif
section .text

; ======================================================================== statements

; Generators. A generator's variables live in a block of saved state (`g_`), its body
; becomes a function that continues from where the last `yield` left off, and dropping
; an unfinished generator releases whatever was alive at that `yield`.

; static bool in_frame(CVar *v): a generator's variable, kept in its saved state
in_frame:
    mov rax, [fn]
    cmp byte [rax + Func.is_generator], 0
    je .no
    sub rsp, 8
    mov rdi, [rdi + CVar.cname]
    lea rsi, [s_g_arrow]
    mov edx, 4
    call strncmp
    add rsp, 8
    test eax, eax
    sete al
    ret
.no:
    xor eax, eax
    ret

section .rodata
s_g_arrow:      db "g_->", 0
section .text

; static void gen_collect(CStmt **ss, int n, VarVec *out): every variable a generator declares
;   rbx = ss, r12d = n, r13 = out, r14d = i, r15 = s
gen_collect:
    FRAME 8
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    xor r14d, r14d
.stmt:
    cmp r14d, r12d
    jge .done
    mov r15, [rbx + r14 * 8]
    cmp dword [r15 + CStmt.kind], CS_LET
    jne .not_let
    mov rax, [r15 + CStmt.var]
    mov rax, [rax + CVar.type]
    test rax, rax
    jz .not_let
    cmp dword [rax + Type.kind], TY_ERROR
    je .not_let
    cmp rax, [t_void]
    je .not_let
    mov rdi, r13
    mov rsi, [r15 + CStmt.var]
    call vpush8
.not_let:
    cmp dword [r15 + CStmt.kind], CS_EXPR
    jne .nested
    mov rax, [r15 + CStmt.e]
    cmp dword [rax + CExpr.kind], CE_BLOCK
    jne .nested
    cmp qword [rax + CExpr.a], 0
    jne .nested
    mov rdi, [rax + CExpr.stmts]
    mov esi, [rax + CExpr.nstmts]
    mov rdx, r13
    call gen_collect
.nested:
    mov rdi, [r15 + CStmt.body]
    mov esi, [r15 + CStmt.nbody]
    mov rdx, r13
    call gen_collect
    mov rdi, [r15 + CStmt.els]
    mov esi, [r15 + CStmt.nels]
    mov rdx, r13
    call gen_collect
    mov rdi, [r15 + CStmt.step]
    mov esi, [r15 + CStmt.nstep]
    mov rdx, r13
    call gen_collect
    inc r14d
    jmp .stmt
.done:
    UNFRAME

; static void st_list(CStmt **ss, int n)        rbx = ss, r12d = n, r13d = i
st_list:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov rdi, [rbx + r13 * 8]
    call st
    inc r13d
    jmp .loop
.done:
    pop r13
    pop r12
    pop rbx
    ret

; static void st_block(CStmt **ss, int n): the statements in a C block with their own scope
st_block:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
    LINE "{"
    xor edi, edi
    xor esi, esi
    call push_escope
    mov rdi, rbx
    mov esi, r12d
    call st_list
    mov edi, 1
    call pop_escope
    LINE "}"
    add rsp, 8
    pop r12
    pop rbx
    ret

; static CExpr **find_place_read(CExpr **pe, bool *others_have_effects)
;   In `target op= value`: the node that reads the target, and whether anything else in
;   the expression could change what the target lives in.
;   rbx = e, r12 = others, r13 = found, r14d = i, r15 = the child's slot
%if CExpr.b != CExpr.a + 8 || CExpr.c != CExpr.a + 16
    %error "find_place_read expects CExpr.a, .b and .c next to each other"
%endif
find_place_read:
    FRAME 8
    mov rbx, [rdi]
    mov r12, rsi
    xor r13d, r13d
    test rbx, rbx
    jz .done
    cmp byte [rbx + CExpr.place_read], 0
    je .kids
    mov r13, rdi
    jmp .done
.kids:
    xor r14d, r14d
.kid:
    cmp r14d, 3
    jge .args
    lea r15, [rbx + CExpr.a + r14 * 8]   ; &e->a, &e->b, &e->c
    cmp qword [r15], 0
    je .kid_next
    call .look
.kid_next:
    inc r14d
    jmp .kid
.args:
    xor r14d, r14d
.arg:
    cmp r14d, [rbx + CExpr.nargs]
    jge .kind
    mov r15, [rbx + CExpr.args]
    lea r15, [r15 + r14 * 8]
    call .look
    inc r14d
    jmp .arg
.kind:
    mov ecx, [rbx + CExpr.kind]
    cmp ecx, CE_BLOCK
    je .effects
    cmp ecx, CE_CALL
    je .effects
    cmp ecx, CE_CALL_VIRT
    je .effects
    cmp ecx, CE_CALL_CLOSURE
    je .effects
    cmp ecx, CE_CALL_IFACE
    jne .done
.effects:
    mov byte [r12], 1
.done:
    mov rax, r13
    UNFRAME
; .look: f = find_place_read(r15, others); if (f) found = f; else if has_effects(*r15) *others = true
.look:
    sub rsp, 8
    mov rdi, r15
    mov rsi, r12
    call find_place_read
    test rax, rax
    jz .look_effects
    mov r13, rax
    add rsp, 8
    ret
.look_effects:
    mov rdi, [r15]
    call has_effects
    test al, al
    jz .look_done
    mov byte [r12], 1
.look_done:
    add rsp, 8
    ret

; static void st_assign(CStmt *s)
;   rbx = s, r12 = target, r13 = t, r14 / r15 = scratch, [rbp+.q] = Seq q
st_assign:
    FRAME 488
.q      equ -104           ; Seq
.fake   equ -216          ; CVar (112 bytes)
.fakev  equ -392          ; CExpr (176 bytes)
.eff    equ -400          ; bool effects
.rd     equ -408
.saved  equ -416
.slot   equ -424
.l      equ -432
.n      equ -440
.x      equ -448
.y      equ -456
.z      equ -464
.w      equ -472
.v      equ -480
.u      equ -488
.t      equ -496
.p      equ -504
.kx     equ -512
.tds    equ -520
.cvt    equ -528
    mov rbx, rdi
    mov r12, [rbx + CStmt.target]
    mov r13, [r12 + CExpr.type]
    cmp dword [r13 + Type.kind], TY_ERROR
    je .out
    ZERO .q, Seq_size
    cmp byte [rbx + CStmt.compound], 0
    je .not_compound
    cmp dword [r12 + CExpr.kind], CE_VAR
    je .not_compound
    ; find the target once, then read and write through that
    mov qword [rbp + .eff], 0
    lea rdi, [rbx + CStmt.e]
    lea rsi, [rbp + .eff]
    call find_place_read
    test rax, rax
    jz .not_compound
    cmp byte [rbp + .eff], 0
    jne .not_compound
    mov [rbp + .rd], rax
    mov rdi, r12
    lea rsi, [rbp + .q]
    call lv
    mov [rbp + .l], rax
    call tmpn
    mov [rbp + .slot], rax
    ZERO .fake, CVar_size
    XFMT "(*%s)", [rbp + .slot]
    mov [rbp + .fake + CVar.cname], rax
    mov [rbp + .fake + CVar.type], r13
    ZERO .fakev, CExpr_size
    mov dword [rbp + .fakev + CExpr.kind], CE_VAR
    mov [rbp + .fakev + CExpr.type], r13
    lea rax, [rbp + .fake]
    mov [rbp + .fakev + CExpr.var], rax
    mov rax, [r12 + CExpr.loc]
    mov [rbp + .fakev + CExpr.loc], rax
    mov eax, [r12 + CExpr.loc + 8]
    mov [rbp + .fakev + CExpr.loc + 8], eax
    mov rcx, [rbp + .rd]
    mov rax, [rcx]
    mov [rbp + .saved], rax
    lea rax, [rbp + .fakev]
    mov [rcx], rax
    call tmpn
    mov [rbp + .n], rax
    ; arguments right to left
    LSBSTR .q + Seq.post
    mov [rbp + .x], rax
    XFMT "(*%s)", [rbp + .slot]
    mov rdi, r13
    mov rsi, rax
    call release_s
    mov [rbp + .y], rax
    mov rdi, [rbx + CStmt.e]
    call ex
    mov [rbp + .z], rax
    mov rdi, r13
    call ctype
    mov [rbp + .w], rax
    mov rdi, r13
    call ctype
    mov [rbp + .v], rax
    LSBSTR .q + Seq.pre
    LINE "{ %s %s *%s = &%s; %s %s = %s; %s *%s = %s; %s }", rax, [rbp + .v], [rbp + .slot], [rbp + .l], [rbp + .w], [rbp + .n], [rbp + .z], [rbp + .y], [rbp + .slot], [rbp + .n], [rbp + .x]
    mov rcx, [rbp + .rd]
    mov rax, [rbp + .saved]
    mov [rcx], rax
    jmp .out
.not_compound:
    cmp dword [r12 + CExpr.kind], CE_MAP_GET
    jne .not_map
    mov r14, [r12 + CExpr.a]
    mov r14, [r14 + CExpr.type]       ; mt
    call tmpn
    mov [rbp + .v], rax
    mov rdi, [rbx + CStmt.e]          ; arguments right to left
    call ex
    mov [rbp + .x], rax
    mov rdi, r13
    call ctype
    LINE "{ %s %s = %s;", rax, [rbp + .v], [rbp + .x]
    xor edi, edi                      ; the value is released if the place or the key leaves early
    xor esi, esi
    call push_escope
    mov rdi, [rbp + .v]
    mov rsi, r13
    call scope_add
    mov rdi, [r12 + CExpr.a]
    lea rsi, [rbp + .q]
    call lv
    mov [rbp + .l], rax               ; m
    lea rdi, [rbp + .q]
    xor esi, esi
    call scope_add_seq
    LSBSTR .q + Seq.pre
    LINE "%s", rax
    call tmpn
    mov [rbp + .t], rax               ; kt
    call tmpn
    mov [rbp + .u], rax               ; ex_
    call tmpn
    mov [rbp + .slot], rax
    mov rdi, r14                      ; arguments right to left
    call map_tds
    mov [rbp + .x], rax
    mov rdi, [r14 + Type.val]
    call ctype
    mov [rbp + .y], rax
    mov rdi, [r12 + CExpr.b]
    call ex
    mov [rbp + .z], rax
    POP_SCOPE
    mov rdi, [r14 + Type.elem]
    call ctype
    LINE "%s %s = %s; bool %s; %s *%s = cs_map_put(&%s, &%s, %s, &%s);", rax, [rbp + .t], [rbp + .z], [rbp + .u], [rbp + .y], [rbp + .slot], [rbp + .l], [rbp + .t], [rbp + .x], [rbp + .u]
    LSBSTR .q + Seq.post              ; arguments right to left
    mov [rbp + .x], rax
    XFMT "(*%s)", [rbp + .slot]
    mov rsi, rax
    mov rdi, [r14 + Type.val]
    call release_s
    mov [rbp + .y], rax
    mov rdi, [r14 + Type.elem]
    mov rsi, [rbp + .t]
    call release_s
    LINE "if (%s) { %s %s } *%s = %s; %s }", [rbp + .u], rax, [rbp + .y], [rbp + .slot], [rbp + .v], [rbp + .x]
    jmp .out
.not_map:
    mov rdi, [rbx + CStmt.e]
    call ex
    mov r14, rax                      ; val
    cmp dword [r12 + CExpr.kind], CE_VAR
    jne .place
    mov rdi, [r12 + CExpr.var]
    call cv
    mov r15, rax                      ; v
    mov rdi, r13
    call counted
    test al, al
    jnz .var_counted
    LINE "%s = %s;", r15, r14
    jmp .out
.var_counted:
    call tmpn
    mov [rbp + .n], rax
    mov rdi, r13                      ; arguments right to left
    mov rsi, r15
    call release_s
    mov [rbp + .x], rax
    mov rdi, r13
    call ctype
    LINE "{ %s %s = %s; %s %s = %s; }", rax, [rbp + .n], r14, [rbp + .x], r15, [rbp + .n]
    mov rax, [r12 + CExpr.var]
    cmp byte [rax + CVar.unique], 0
    je .out
    cmp dword [r13 + Type.kind], TY_LIST
    jne .out
    mov rdi, [rbx + CStmt.e]
    call uq_is_fresh
    test al, al
    jnz .out
    mov rdi, [r13 + Type.elem]
    call td
    LINE "cs_list_unique(&%s, %s);", r15, rax
    jmp .out
.place:
    call tmpn
    mov [rbp + .n], rax
    mov rdi, r13
    call ctype
    LINE "{ %s %s = %s;", rax, [rbp + .n], r14
    xor edi, edi                      ; the value is released if the place's index leaves early
    xor esi, esi
    call push_escope
    mov rdi, [rbp + .n]
    mov rsi, r13
    call scope_add
    mov rdi, r12
    lea rsi, [rbp + .q]
    call lv
    mov [rbp + .l], rax
    POP_SCOPE
    LSBSTR .q + Seq.pre
    LINE "%s", rax
    LSBSTR .q + Seq.post              ; arguments right to left
    mov [rbp + .x], rax
    mov rdi, r13
    mov rsi, [rbp + .l]
    call release_s
    LINE "%s %s = %s; %s }", rax, [rbp + .l], [rbp + .n], [rbp + .x]
.out:
    UNFRAME

; static bool sig_compatible(Func *a, Func *b): can a call b as a tail call?
sig_compatible:
    xor eax, eax
    mov ecx, [rdi + Func.nparams]
    cmp ecx, [rsi + Func.nparams]
    jne .done
    mov rdx, [rdi + Func.ret]
    cmp rdx, [rsi + Func.ret]
    jne .done
    mov dl, [rdi + Func.is_method]
    cmp dl, [rsi + Func.is_method]
    jne .done
    mov r8, [rdi + Func.params]
    mov r9, [rsi + Func.params]
    xor ecx, ecx
.param:
    cmp ecx, [rdi + Func.nparams]
    jge .yes
    mov rdx, [r8 + rcx * 8]
    mov rdx, [rdx + CVar.type]
    mov r10, [r9 + rcx * 8]
    cmp rdx, [r10 + CVar.type]
    jne .done
    inc ecx
    jmp .param
.yes:
    mov eax, 1
.done:
    ret

; static void st(CStmt *s): one statement, as lines of *o
;   rbx = s, r12 / r13 / r14 / r15 = scratch
st:
    FRAME 72
.args   equ -64           ; SB
.x      equ -72
.y      equ -80
.z      equ -88
.a      equ -96
.off    equ -104
.id     equ -112
    mov rbx, rdi
    mov eax, [rbx + CStmt.kind]
    cmp eax, CS_LOCK
    ja .out
    lea rcx, [st_cases]
    jmp [rcx + rax * 8]
.out:
    UNFRAME

.let:
    mov r12, [rbx + CStmt.var]        ; v
    mov r13, [r12 + CVar.type]        ; t
    test r13, r13
    jz .out
    cmp dword [r13 + Type.kind], TY_ERROR
    je .out
    cmp r13, [t_void]
    je .out
    mov rdi, r12
    call in_frame
    test al, al
    jz .let_local
    ; a generator's variable lives in its saved state, not on the stack
    mov rdi, [rbx + CStmt.e]
    test rdi, rdi
    jz .let_frame_zero
    call ex
    LINE "%s = %s;", [r12 + CVar.cname], rax
    jmp .let_added
.let_frame_zero:
    mov rax, [r12 + CVar.cname]
    LINE "memset(&%s, 0, sizeof %s);", rax, rax
    jmp .let_added
.let_local:
    mov rdi, [rbx + CStmt.e]          ; arguments right to left
    test rdi, rdi
    jz .let_zero
    call ex
    jmp .let_value
.let_zero:
    mov rdi, r13
    call zero
.let_value:
    mov r14, rax
    mov rdi, r13
    call ctype
    LINE "%s %s = %s;", rax, [r12 + CVar.cname], r14
.let_added:
    mov rdi, [r12 + CVar.cname]
    mov rsi, r13
    call scope_add
    cmp byte [r12 + CVar.unique], 0
    je .out
    cmp dword [r13 + Type.kind], TY_LIST
    jne .out
    mov rdi, [rbx + CStmt.e]
    test rdi, rdi
    jz .out
    call uq_is_fresh
    test al, al
    jnz .out
    mov rdi, [r13 + Type.elem]
    call td
    LINE "cs_list_unique(&%s, %s);", [r12 + CVar.cname], rax
    jmp .out

.assign:
    mov rdi, rbx
    call st_assign
    jmp .out

.expr:
    mov r12, [rbx + CStmt.e]
    cmp dword [r12 + CExpr.kind], CE_BLOCK
    jne .expr_value
    cmp qword [r12 + CExpr.a], 0
    jne .expr_value
    mov rdi, [r12 + CExpr.stmts]
    mov esi, [r12 + CExpr.nstmts]
    call st_block
    jmp .out
.expr_value:
    mov rdi, r12
    call ex
    mov r13, rax                      ; c
    mov r14, [r12 + CExpr.type]
    cmp r14, [t_void]
    jne .expr_not_void
    LINE "%s;", r13
    jmp .out
.expr_not_void:
    mov rdi, r14
    call counted
    test al, al
    jnz .expr_counted
    LINE "(void)%s;", r13
    jmp .out
.expr_counted:
    call tmpn
    mov r15, rax                      ; n
    mov rdi, r14                      ; arguments right to left
    mov rsi, r15
    call release_s
    mov [rbp + .x], rax
    mov rdi, r14
    call ctype
    LINE "{ %s %s = %s; %s }", rax, r15, r13, [rbp + .x]
    jmp .out

; .scoped (rdi = statements, esi = count): push_escope(0, 0); st_list; pop_escope(true)
.scoped:
    push r12
    push r13
    sub rsp, 8
    mov r12, rdi
    mov r13d, esi
    xor edi, edi
    xor esi, esi
    call push_escope
    mov rdi, r12
    mov esi, r13d
    call st_list
    mov edi, 1
    call pop_escope
    add rsp, 8
    pop r13
    pop r12
    ret

.if:
    mov rdi, [rbx + CStmt.e]
    call ex
    LINE "if (%s) {", rax
    mov rdi, [rbx + CStmt.body]
    mov esi, [rbx + CStmt.nbody]
    call .scoped
    cmp dword [rbx + CStmt.nels], 0
    je .if_end
    LINE "} else {"
    mov rdi, [rbx + CStmt.els]
    mov esi, [rbx + CStmt.nels]
    call .scoped
.if_end:
    LINE "}"
    jmp .out

.loop:
    inc dword [loop_counter]
    mov r12d, [loop_counter]          ; id
    LINE "for (;;) {"
    mov rdi, [rbx + CStmt.e]
    test rdi, rdi
    jz .loop_body
    call ex
    LINE "if (!%s) break;", rax
.loop_body:
    LINE "{"
    mov edi, 1
    mov esi, r12d
    call push_escope
    mov rdi, [rbx + CStmt.body]
    mov esi, [rbx + CStmt.nbody]
    call st_list
    mov edi, 1
    call pop_escope
    LINE "}"
    LINE "cs_cont_%d: ;", r12
    cmp dword [rbx + CStmt.nstep], 0
    je .loop_end
    mov rdi, [rbx + CStmt.step]
    mov esi, [rbx + CStmt.nstep]
    call st_block
.loop_end:
    LINE "}"
    jmp .out

.break:
    LINE "{"
    call release_to_loop
    LINE "break; }"
    jmp .out

.continue:
    LINE "{"
    call release_to_loop
    LINE "goto cs_cont_%d; }", rax
    jmp .out

.yield:
    ; hand back the value, remember where to continue, and come back in at the label
    inc dword [gen_nyields]
    mov r12d, [gen_nyields]           ; k
    call tmpn
    mov r13, rax                      ; n
    mov rax, [fn]                     ; arguments right to left
    mov rdi, [rax + Func.yield_type]
    call ctype
    mov r14, rax
    mov rdi, [rbx + CStmt.e]
    call ex
    mov r15, rax
    mov rax, [fn]
    mov rdi, [rax + Func.yield_type]
    call ctype
    LINE "{ %s %s = %s; *(%s *)out_ = %s; g_->hdr.state = %d; return true; cs_y%d: ; }", rax, r13, r15, r14, r13, r12, r12
    SBPF gen_drop, "    case %d:", r12
    mov r13, [scope]
.yield_scope:
    test r13, r13
    jz .yield_done
    mov r14d, [r13 + EScope.vars + VEC_LEN]
.yield_var:
    dec r14d
    js .yield_next_scope
    movsxd rdi, r14d
    shl rdi, 4                        ; * EVar_size
    add rdi, [r13 + EScope.vars + VEC_DATA]
    call evar_release
    SBPF gen_drop, " %s", rax
    jmp .yield_var
.yield_next_scope:
    mov r13, [r13 + EScope.parent]
    jmp .yield_scope
.yield_done:
    SBPUTS gen_drop, ` break;\n`
    jmp .out

.return:
    mov r12, [fn]
    cmp byte [r12 + Func.is_generator], 0
    je .return_plain
    LINE "{"
    call release_to_function
    LINE "g_->hdr.state = -1; return false; }"
    jmp .out
.return_plain:
    LINE "{"
    mov rdi, [rbx + CStmt.e]
    test rdi, rdi
    jz .return_nothing
    cmp byte [r12 + Func.is_ctor], 0
    jne .return_effect
    mov rax, [r12 + Func.ret]
    cmp rax, [t_void]
    je .return_effect
    call tmpn
    mov r13, rax                      ; n
    mov rdi, [rbx + CStmt.e]          ; arguments right to left
    call ex
    mov r14, rax
    mov rdi, [r12 + Func.ret]
    call ctype
    LINE "%s %s = %s;", rax, r13, r14
    call release_to_function
    LINE "return %s; }", r13
    jmp .out
.return_effect:
    call ex
    LINE "%s;", rax
.return_nothing:
    call release_to_function
    LINE "return; }"
    jmp .out

.tailcall:
    mov r12, [rbx + CStmt.e]          ; c
    mov r13, [r12 + CExpr.fn]         ; g
    movzx eax, byte [r13 + Func.is_method]
    mov [rbp + .off], rax
    LINE "{"
    movsxd rdi, dword [r12 + CExpr.nargs]
    lea rdi, [rdi * 8 + 8]
    call xalloc
    mov [rbp + .a], rax
    mov r14d, [rbp + .off]            ; i
.tc_arg:
    cmp r14d, [r12 + CExpr.nargs]
    jge .tc_args_done
    mov rax, [r12 + CExpr.refs]
    test rax, rax
    jz .tc_value
    cmp byte [rax + r14], 0
    je .tc_value
    mov rax, [r12 + CExpr.args]
    mov rax, [rax + r14 * 8]
    mov rax, [rax + CExpr.var]
    mov rax, [rax + CVar.cname]
    mov rcx, [rbp + .a]
    mov [rcx + r14 * 8], rax
    jmp .tc_arg_next
.tc_value:
    call tmpn
    mov rcx, [rbp + .a]
    mov [rcx + r14 * 8], rax
    mov r15, rax
    mov rdi, [r12 + CExpr.args]       ; arguments right to left
    mov rdi, [rdi + r14 * 8]
    call ex
    mov [rbp + .x], rax
    mov rdi, [r12 + CExpr.args]
    mov rdi, [rdi + r14 * 8]
    mov rdi, [rdi + CExpr.type]
    call ctype
    LINE "%s %s = %s;", rax, r15, [rbp + .x]
.tc_arg_next:
    inc r14d
    jmp .tc_arg
.tc_args_done:
    cmp r13, [fn]
    jne .tc_other
    call release_locals_only
    mov r14d, [rbp + .off]
.tc_param:
    cmp r14d, [r12 + CExpr.nargs]
    jge .tc_top
    mov rax, [fn]
    mov rax, [rax + Func.params]
    mov ecx, r14d
    sub ecx, [rbp + .off]
    mov r15, [rax + rcx * 8]          ; p = fn->params[i - off]
    cmp byte [r15 + CVar.is_ref], 0
    jne .tc_param_next
    mov rdi, [r15 + CVar.type]
    mov rsi, [r15 + CVar.cname]
    call release_s
    mov rcx, [rbp + .a]
    LINE "%s %s = %s;", rax, [r15 + CVar.cname], [rcx + r14 * 8]
.tc_param_next:
    inc r14d
    jmp .tc_param
.tc_top:
    LINE "goto cs_top; }"
    jmp .out
.tc_other:
    SB_ZERO .args
    cmp byte [rbp + .off], 0
    je .tc_join
    mov rax, [r13 + Func.owner]
    lea r15, [s_v_this]
    cmp dword [rax + Type.kind], TY_STRUCT
    je .tc_recv
    call tmpn
    mov r15, rax                      ; recv
    mov rdi, [r12 + CExpr.args]       ; arguments right to left
    mov rdi, [rdi]
    call ex
    mov [rbp + .x], rax
    mov rdi, [r12 + CExpr.args]
    mov rdi, [rdi]
    mov rdi, [rdi + CExpr.type]
    call ctype
    LINE "%s %s = %s;", rax, r15, [rbp + .x]
.tc_recv:
    LSBPUTS .args, r15
.tc_join:
    mov r14d, [rbp + .off]
.tc_join_arg:
    cmp r14d, [r12 + CExpr.nargs]
    jge .tc_joined
    lea rax, [s_empty]
    lea rcx, [s_comma]
    cmp qword [rbp + .args + SB.len], 0
    cmovne rax, rcx
    mov rcx, [rbp + .a]
    LSBPF .args, "%s%s", rax, [rcx + r14 * 8]
    inc r14d
    jmp .tc_join_arg
.tc_joined:
    call release_to_function
    mov rdi, [fn]
    mov rsi, r13
    call sig_compatible
    lea r15, [s_empty]
    test al, al
    jz .tc_cannot
    cmp dword [r12 + CExpr.kind], CE_CALL_VIRT
    jne .tc_can
    cmp byte [r13 + Func.has_overrides], 0
    jne .tc_cannot
.tc_can:
    lea r15, [s_musttail]
.tc_cannot:
    LSBSTR .args
    LINE "%sreturn %s(%s); }", r15, [r13 + Func.cname], rax
    jmp .out

.block:
    mov rdi, [rbx + CStmt.body]
    mov esi, [rbx + CStmt.nbody]
    call st_block
    jmp .out

.check:
    cmp byte [rbx + CStmt.proved], 0
    je .check_run
    cmp byte [opt_checked], 0
    je .out
.check_run:
    LOCID rbx + CStmt.loc
    mov r12d, eax                     ; loc
    mov rdi, [rbx + CStmt.e]
    call ex
    mov r13, rax                      ; c
    cmp qword [rbx + CStmt.msg], 0
    je .check_plain
    call tmpn
    mov r14, rax                      ; m
    mov rdi, [rbx + CStmt.msg]
    call ex
    LINE `if (__builtin_expect(!%s, 0)) { cs_str *%s = %s; cs_stopf(%d, \"%%.*s\", (int)%s->len, (const char *)%s->d); }`, r13, r14, rax, r12, r14, r14
    jmp .out
.check_plain:
    LINE "if (__builtin_expect(!%s, 0)) cs_stop_check(%d, %d);", r13, r12, [rbx + CStmt.stop]
    jmp .out

.unreachable:
    LOCID rbx + CStmt.loc
    LINE "cs_unreachable(%d);", rax
    jmp .out

.lock:
    call tmpn
    mov r12, rax                      ; m
    mov r13, [rbx + CStmt.var]
    mov r13, [r13 + CVar.type]        ; vt
    LOCID rbx + CStmt.loc             ; arguments right to left
    mov r14d, eax
    mov rdi, [rbx + CStmt.e]
    call ex
    LINE "{ cs_mutex *%s = %s; cs_mutex_lock(%s, %d);", r12, rax, r12, r14
    mov rdi, r13                      ; arguments right to left
    call ctype
    mov r14, rax
    mov rdi, r13
    call ctype
    mov rcx, [rbx + CStmt.var]
    LINE "%s *%s = (%s *)%s->val;", rax, [rcx + CVar.cname], r14, r12
    xor edi, edi
    xor esi, esi
    call push_escope
    XFMT "cs_mutex_unlock(%s); cs_mutex_release(%s);", r12, r12
    mov rdi, rax
    call scope_add_action
    mov rdi, [rbx + CStmt.body]
    mov esi, [rbx + CStmt.nbody]
    call st_list
    mov edi, 1
    call pop_escope
    LINE "}"
    jmp .out

section .rodata
s_v_this:       db "v_this", 0
s_musttail:     db "__attribute__((musttail)) ", 0
align 8
; st's case for each statement kind
st_cases:
    dq st.expr              ; CS_EXPR
    dq st.let               ; CS_LET
    dq st.assign            ; CS_ASSIGN
    dq st.if                ; CS_IF
    dq st.loop              ; CS_LOOP
    dq st.break             ; CS_BREAK
    dq st.continue          ; CS_CONTINUE
    dq st.return            ; CS_RETURN
    dq st.tailcall          ; CS_TAILCALL
    dq st.block             ; CS_BLOCK
    dq st.check             ; CS_CHECK
    dq st.unreachable       ; CS_UNREACHABLE
    dq st.yield             ; CS_YIELD
    dq st.lock              ; CS_LOCK
%if ($ - st_cases) != (CS_LOCK + 1) * 8
    %error "st_cases does not cover every CSKind"
%endif
section .text

; ======================================================================== locals that are never shared

; A local list, map or set that always holds freshly made storage, and is only ever
; looked at in place, cannot be sharing that storage with anything. Changing it then
; needs no "is this shared?" test, which matters in inner loops.

; static bool uq_type(Type *t)
uq_type:
    xor eax, eax
    test rdi, rdi
    jz .done
    mov ecx, [rdi + Type.kind]
    cmp ecx, TY_LIST
    je .yes
    cmp ecx, TY_MAP
    je .yes
    cmp ecx, TY_SET
    jne .done
.yes:
    mov eax, 1
.done:
    ret

; static void uq_disqualify(CVar *v)        rbx = v
uq_disqualify:
    push rbx
    mov rbx, rdi
    test rdi, rdi
    jz .done
    mov rdi, [rbx + CVar.type]
    call uq_type
    test al, al
    jz .done
    lea rdi, [uq_bad]
    mov rsi, rbx
    call vpush8
.done:
    pop rbx
    ret

; static bool uq_fresh(CExpr *e, CVar **dep)
;   Does e always produce storage nothing else holds? *dep receives a variable it depends on.
uq_fresh:
    mov qword [rsi], 0
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_LIST
    je .yes
    cmp eax, CE_MAP
    je .yes
    cmp eax, CE_SET
    je .yes
    cmp eax, CE_SLICE
    je .slice
    cmp eax, CE_INTR
    je .intr
    cmp eax, CE_BLOCK
    je .block
.no:
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret
.slice:
    mov rax, [rdi + CExpr.type]
    cmp dword [rax + Type.kind], TY_LIST
    sete al
    ret
.intr:
    mov eax, [rdi + CExpr.op]
    cmp eax, I_LIST_REPEAT
    je .yes
    cmp eax, I_LIST_CONCAT
    je .yes
    cmp eax, I_STR_BYTES
    je .yes
    jmp .no
.block:
    mov rax, [rdi + CExpr.a]
    test rax, rax
    jz .no
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .no
    mov rdx, [rax + CExpr.var]        ; the variable handed back
    xor ecx, ecx
.stmt:
    cmp ecx, [rdi + CExpr.nstmts]
    jge .no
    mov rax, [rdi + CExpr.stmts]
    mov rax, [rax + rcx * 8]
    cmp dword [rax + CStmt.kind], CS_LET
    jne .next
    cmp [rax + CStmt.var], rdx
    jne .next
    mov [rsi], rdx
    jmp .yes
.next:
    inc ecx
    jmp .stmt

; the intrinsics that only borrow all their operands, and those that borrow the first
%define UQ_BORROW_ALL (BIT(I_LEN) | BIT(I_LIST_POP) | BIT(I_LIST_CLEAR) | BIT(I_LIST_CONCAT) | BIT(I_LIST_REPEAT) | BIT(I_LIST_CONTAINS) | \
    BIT(I_STR_CONCAT) | BIT(I_STR_CONTAINS) | BIT(I_STR_DECODE) | BIT(I_STR_CHARLEN) | BIT(I_STR_FROM_BYTES) | BIT(I_STR_BYTES) | \
    BIT(I_MAP_HAS) | BIT(I_MAP_GETOPT) | BIT(I_MAP_REMOVE) | BIT(I_MAP_CLEAR) | BIT(I_MAP_CAP) | BIT(I_MAP_LIVE) | \
    BIT(I_MAP_KEY_AT) | BIT(I_MAP_VAL_AT) | BIT(I_RANGE_HAS) | BIT(I_PRINT) | BIT(I_WRITE) | BIT(I_LIST_REMOVE_AT))
%define UQ_BORROW_FIRST (BIT(I_LIST_PUSH) | BIT(I_LIST_INSERT) | BIT(I_MAP_SET) | BIT(I_SET_ADD) | BIT(I_LIST_EXTEND) | BIT(I_LIST_UNIQUE))

; static void uq_expr(CExpr *e, bool borrowed)
;   rbx = e, r12d = borrowed, r13d = i, r14d = first index for the default
uq_expr:
    FRAME 8
    mov rbx, rdi
    movzx r12d, sil
    test rdi, rdi
    jz .out
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_INDEX
    je .index
    cmp eax, CE_SLICE
    je .index
    cmp eax, CE_MAP_GET
    je .index
    KIND_IN rax, WRAP_KINDS | BIT(CE_OPT_HAS) | BIT(CE_ENUM_TAG) | BIT(CE_IS)
    jc .look_a
    cmp eax, CE_CMP
    je .cmp
    cmp eax, CE_STRBUILD
    je .all_borrowed
    cmp eax, CE_INTR
    je .intr
    cmp eax, CE_BLOCK
    je .block
    cmp eax, CE_CALL
    je .call
    cmp eax, CE_CALL_VIRT
    je .call
    cmp eax, CE_CALL_IFACE
    je .call
    ; anything else: every part is used up
    mov rdi, [rbx + CExpr.a]
    xor esi, esi
    call uq_expr
    mov rdi, [rbx + CExpr.b]
    xor esi, esi
    call uq_expr
    mov rdi, [rbx + CExpr.c]
    xor esi, esi
    call uq_expr
    xor r13d, r13d
    jmp .args_owned
.var:
    test r12b, r12b
    jnz .out
    mov rdi, [rbx + CExpr.var]
    call uq_disqualify
    jmp .out
.index:
    mov rdi, [rbx + CExpr.a]
    mov esi, 1
    call uq_expr
    xor esi, esi
    cmp dword [rbx + CExpr.kind], CE_MAP_GET
    sete sil
    mov rdi, [rbx + CExpr.b]
    call uq_expr
    mov rdi, [rbx + CExpr.c]
    xor esi, esi
    call uq_expr
    jmp .out
.look_a:
    mov rdi, [rbx + CExpr.a]
    mov esi, 1
    call uq_expr
    jmp .out
.cmp:
    mov rdi, [rbx + CExpr.a]
    mov esi, 1
    call uq_expr
    mov rdi, [rbx + CExpr.b]
    mov esi, 1
    call uq_expr
    jmp .out
.intr:
    mov eax, [rbx + CExpr.op]
    cmp eax, 64
    jae .intr_owned
    mov r11, UQ_BORROW_ALL
    bt r11, rax
    jc .all_borrowed
    mov r11, UQ_BORROW_FIRST
    bt r11, rax
    jnc .intr_owned
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax]
    mov esi, 1
    call uq_expr
    mov r13d, 1
    jmp .args_owned
.intr_owned:
    xor r13d, r13d
    jmp .args_owned
.all_borrowed:
    xor r13d, r13d
.borrowed_arg:
    cmp r13d, [rbx + CExpr.nargs]
    jge .out
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r13 * 8]
    mov esi, 1
    call uq_expr
    inc r13d
    jmp .borrowed_arg
; uq_expr(args[i], false) for i from r13d on
.args_owned:
    cmp r13d, [rbx + CExpr.nargs]
    jge .out
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r13 * 8]
    xor esi, esi
    call uq_expr
    inc r13d
    jmp .args_owned
.block:
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call uq_stmts
    mov rax, [rbx + CExpr.a]
    test rax, rax
    jz .out
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .block_value
    ; handing back a variable the block itself declared is its last use
    mov rdx, [rax + CExpr.var]
    xor ecx, ecx
.block_stmt:
    cmp ecx, [rbx + CExpr.nstmts]
    jge .block_value
    mov rax, [rbx + CExpr.stmts]
    mov rax, [rax + rcx * 8]
    cmp dword [rax + CStmt.kind], CS_LET
    jne .block_next
    cmp [rax + CStmt.var], rdx
    je .out
.block_next:
    inc ecx
    jmp .block_stmt
.block_value:
    mov rdi, [rbx + CExpr.a]
    xor esi, esi
    call uq_expr
    jmp .out
.call:
    xor r13d, r13d
.call_arg:
    cmp r13d, [rbx + CExpr.nargs]
    jge .out
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r13 * 8]
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    jz .call_value
    cmp byte [rax + r13], 0
    je .call_value
    ; passed by ref: it is made private again after the call
    cmp dword [rdi + CExpr.kind], CE_VAR
    je .call_next
    call uq_place
    jmp .call_next
.call_value:
    xor esi, esi
    call uq_expr
.call_next:
    inc r13d
    jmp .call_arg
.out:
    UNFRAME

; static void uq_place(CExpr *p): a place that is written   rbx = p
uq_place:
    push rbx
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_VAR
    je .done
    cmp eax, CE_INDEX
    je .index
    cmp eax, CE_MAP_GET
    je .map_get
    cmp eax, CE_FIELD
    je .part
    cmp eax, CE_TUPLE_GET
    je .part
    cmp eax, CE_OPT_GET
    je .part
    xor esi, esi
    call uq_expr
    jmp .done
.index:
    mov rax, [rbx + CExpr.a]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .map_get
    lea rdi, [uq_written]
    mov rsi, [rax + CExpr.var]
    call vpush8
.map_get:
    mov rdi, [rbx + CExpr.a]
    call uq_place
    mov rdi, [rbx + CExpr.b]
    xor esi, esi
    call uq_expr
    jmp .done
.part:
    mov rdi, [rbx + CExpr.a]
    mov rax, [rdi + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    jne .part_place
    mov esi, 1
    call uq_expr
    jmp .done
.part_place:
    call uq_place
.done:
    pop rbx
    ret

; static void uq_assigned(CVar *v, CExpr *e)        rbx = v, r12 = e
uq_assigned:
    push rbx
    push r12
    sub rsp, 24
    mov rbx, rdi
    mov r12, rsi
    mov rdi, [rbx + CVar.type]
    call uq_type
    test al, al
    jz .done
    cmp byte [rbx + CVar.is_global], 0
    jne .bad
    cmp byte [rbx + CVar.is_param], 0
    je .candidate
    cmp byte [rbx + CVar.is_ref], 0
    jne .candidate
.bad:
    mov rdi, rbx
    call uq_disqualify
    jmp .done
.candidate:
    lea rdi, [uq_cands]
    mov rsi, rbx
    call vpush8
    ; a value that might be shared is made private right after the assignment (see st_assign)
    mov rdi, r12
    mov rsi, rsp                      ; dep
    call uq_fresh
    test al, al
    jz .done
    cmp qword [rsp], 0
    je .done
    lea rdi, [uq_deps]
    mov esi, UqDep_size
    call vslot
    mov [rax + UqDep.outer], rbx
    mov rcx, [rsp]
    mov [rax + UqDep.inner], rcx
.done:
    add rsp, 24
    pop r12
    pop rbx
    ret

; bool uq_is_fresh(CExpr *e): also used by the native code generator
uq_is_fresh:
    sub rsp, 24
    mov rsi, rsp
    call uq_fresh
    add rsp, 24
    ret

; static void uq_stmts(CStmt **ss, int n)        rbx = ss, r12d = n, r13d = i, r14 = s
uq_stmts:
    FRAME 8
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.stmt:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13 * 8]
    mov eax, [r14 + CStmt.kind]
    cmp eax, CS_LET
    je .let
    cmp eax, CS_ASSIGN
    je .assign
    cmp eax, CS_RETURN
    je .return
    mov rdi, [r14 + CStmt.e]
    xor esi, esi
    call uq_expr
    mov rdi, [r14 + CStmt.msg]
    xor esi, esi
    call uq_expr
    jmp .nested
.let:
    mov rdi, [r14 + CStmt.e]
    test rdi, rdi
    jnz .let_value
    mov rdi, [r14 + CStmt.var]
    call uq_disqualify
    jmp .nested
.let_value:
    mov rax, [r14 + CStmt.var]        ; a loop looking at the variable: no lasting share
    cmp byte [rax + CVar.is_snapshot], 0
    je .let_use
    cmp dword [rdi + CExpr.kind], CE_VAR
    je .nested
.let_use:
    xor esi, esi
    call uq_expr
    mov rdi, [r14 + CStmt.var]
    mov rsi, [r14 + CStmt.e]
    call uq_assigned
    jmp .nested
.assign:
    mov rdi, [r14 + CStmt.e]
    xor esi, esi
    call uq_expr
    mov rdi, [r14 + CStmt.target]
    cmp dword [rdi + CExpr.kind], CE_VAR
    jne .assign_place
    mov rdi, [rdi + CExpr.var]
    mov rsi, [r14 + CStmt.e]
    call uq_assigned
    jmp .nested
.assign_place:
    call uq_place
    jmp .nested
.return:
    mov rdi, [r14 + CStmt.e]          ; the variable's last use
    test rdi, rdi
    jz .return_use
    cmp dword [rdi + CExpr.kind], CE_VAR
    je .nested
.return_use:
    xor esi, esi
    call uq_expr
.nested:
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    call uq_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    call uq_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    call uq_stmts
    inc r13d
    jmp .stmt
.done:
    UNFRAME

; void find_unique_locals(Func *f): sets CVar.unique for f's locals (and ref parameters)
;   whose storage is never shared.   rbx = f, r12d = i, r13 = v, r14d = k
find_unique_locals:
    FRAME 8
    mov rbx, rdi
    xor eax, eax
    mov [uq_cands + VEC_LEN], eax
    mov [uq_bad + VEC_LEN], eax
    mov [uq_deps + VEC_LEN], eax
    mov [uq_written + VEC_LEN], eax
    xor r12d, r12d
.param:
    cmp r12d, [rbx + Func.nparams]
    jge .params_done
    mov rax, [rbx + Func.params]
    mov r13, [rax + r12 * 8]
    cmp byte [r13 + CVar.is_ref], 0
    je .param_next
    mov rax, [r13 + CVar.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .param_next
    lea rdi, [uq_cands]
    mov rsi, r13
    call vpush8
.param_next:
    inc r12d
    jmp .param
.params_done:
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    call uq_stmts
    ; only worth keeping private if it is actually written in place
    xor r12d, r12d
.cand:
    cmp r12d, [uq_cands + VEC_LEN]
    jge .cands_done
    mov rax, [uq_cands + VEC_DATA]
    mov r13, [rax + r12 * 8]
    mov byte [r13 + CVar.unique], 0
    mov rax, [r13 + CVar.type]
    cmp dword [rax + Type.kind], TY_LIST
    je .written
    mov byte [r13 + CVar.unique], 1
    jmp .cand_next
.written:
    xor r14d, r14d
.written_look:
    cmp r14d, [uq_written + VEC_LEN]
    jge .cand_next
    mov rax, [uq_written + VEC_DATA]
    cmp [rax + r14 * 8], r13
    jne .written_next
    mov byte [r13 + CVar.unique], 1
.written_next:
    inc r14d
    jmp .written_look
.cand_next:
    inc r12d
    jmp .cand
.cands_done:
    xor r12d, r12d
.bad:
    cmp r12d, [uq_bad + VEC_LEN]
    jge .bad_done
    mov rax, [uq_bad + VEC_DATA]
    mov rax, [rax + r12 * 8]
    mov byte [rax + CVar.unique], 0
    inc r12d
    jmp .bad
.bad_done:
.again:                               ; until nothing changes
    xor r14d, r14d                    ; changed
    xor r12d, r12d
.dep:
    cmp r12d, [uq_deps + VEC_LEN]
    jge .deps_done
    movsxd rax, r12d
    shl rax, 4                        ; * UqDep_size
    add rax, [uq_deps + VEC_DATA]
    mov rcx, [rax + UqDep.outer]
    cmp byte [rcx + CVar.unique], 0
    je .dep_next
    mov rdx, [rax + UqDep.inner]
    cmp byte [rdx + CVar.unique], 0
    jne .dep_next
    mov byte [rcx + CVar.unique], 0
    mov r14d, 1
.dep_next:
    inc r12d
    jmp .dep
.deps_done:
    test r14d, r14d
    jnz .again
    UNFRAME

; ======================================================================== functions

; static char *signature(Func *f): "static R name(params)"
;   rbx = f, r12d = first (no parameter written yet), r13d = i, r14 = the parameter,
;   [rbp+.b] = SB b
signature:
    FRAME 32
.b      equ -64
.x      equ -72
    mov rbx, rdi
    SB_ZERO .b
    mov r12d, 1
    lea rax, [s_void]
    cmp byte [rbx + Func.is_ctor], 0
    jne .have_ret
    mov rdi, [rbx + Func.ret]
    call ctype
.have_ret:
    LSBPF .b, "static %s %s(", rax, [rbx + Func.cname]
    cmp byte [rbx + Func.is_lambda], 0
    je .no_self
    LSBPUTS .b, "cs_closure *self_"
    xor r12d, r12d
.no_self:
    cmp qword [rbx + Func.this_var], 0
    je .no_this
    mov r14, [rbx + Func.owner]       ; ot
    cmp dword [r14 + Type.kind], TY_STRUCT
    jne .this_ctype
    XFMT "T%d *", [r14 + Type.id]
    jmp .this_have
.this_ctype:
    mov rdi, r14
    call ctype
.this_have:
    LSBPF .b, "%s%sv_this", rax, s_empty
    mov rdi, r14
    call ctype
    xor r12d, r12d
.no_this:
    xor r13d, r13d
.param:
    cmp r13d, [rbx + Func.nparams]
    jge .params_done
    mov rax, [rbx + Func.params]
    mov r14, [rax + r13 * 8]
    lea rax, [s_empty]
    lea rcx, [s_star]
    cmp byte [r14 + CVar.is_ref], 0
    cmovne rax, rcx
    mov [rbp + .x], rax
    mov rdi, [r14 + CVar.type]
    call ctype
    lea rcx, [s_empty]
    lea rdx, [s_comma]
    test r12d, r12d
    cmovz rcx, rdx
    LSBPF .b, "%s%s %s%s", rcx, rax, [rbp + .x], [r14 + CVar.cname]
    xor r12d, r12d
    inc r13d
    jmp .param
.params_done:
    mov rax, [rbx + Func.decl]
    test rax, rax
    jz .not_foreign
    cmp dword [rax + FuncDecl.foreign], 0
    je .not_foreign
    lea rcx, [s_empty]
    lea rdx, [s_comma]
    test r12d, r12d
    cmovz rcx, rdx
    LSBPF .b, "%sint loc_", rcx
    xor r12d, r12d
.not_foreign:
    test r12d, r12d
    jz .close
    LSBPUTS .b, "void"
.close:
    LSBPUTS .b, ")"
    mov rdi, [rbp + .b + SB.data]
    mov rsi, [rbp + .b + SB.len]
    call xstrndup
    UNFRAME

; static void emit_generator(Func *f)
;   rbx = f, r12 = sig, r13d = id, r14 / r15 = scratch,
;   [rbp+.body], [rbp+.frame], [rbp+.make], [rbp+.entry] = SBs, [rbp+.locals] = VarVec
emit_generator:
    FRAME 128
.body   equ -64
.frame  equ -88
.make   equ -112
.entry  equ -136
.locals equ -152
.x      equ -160
.y      equ -168
    mov rbx, rdi
    SB_ZERO .body
    SB_ZERO .frame
    SB_ZERO .make
    SB_ZERO .entry
    ZERO .locals, VEC_SIZE
    lea rax, [rbp + .body]
    mov [o], rax
    mov qword [scope], 0
    mov rdi, rbx
    call find_unique_locals
    mov edi, 2
    xor esi, esi
    call push_escope
    mov rdi, rbx
    call signature
    mov r12, rax
    mov r13d, [rbx + Func.id]
    mov dword [gen_nyields], 0
    mov qword [gen_drop + SB.len], 0
    LSBPF .frame, "struct Gen_%d { cs_gen hdr;", r13
    LSBPF .make, `%s {\n    struct Gen_%d *g_ = (struct Gen_%d *)cs_gen_new(sizeof(struct Gen_%d), gen_%d, gendrop_%d);\n`, r12, r13, r13, r13, r13, r13
    LINE "struct Gen_%d *g_ = (struct Gen_%d *)gb_;", r13, r13
    cmp qword [rbx + Func.this_var], 0
    je .no_this
    mov r14, [rbx + Func.owner]       ; ot
    cmp dword [r14 + Type.kind], TY_STRUCT
    jne .this_object
    ; works on its own copy of the struct
    LSBPF .frame, " T%d v_this;", [r14 + Type.id]
    mov rdi, r14
    lea rsi, [s_deref_this]
    call retain_x
    LSBPF .make, `    g_->v_this = %s;\n`, rax
    LINE "T%d *v_this = &g_->v_this; (void)v_this;", [r14 + Type.id]
    jmp .this_added
.this_object:
    mov rdi, r14
    call ctype
    LSBPF .frame, " %s v_this;", rax
    LSBPUTS .make, `    g_->v_this = v_this;\n`
    mov rdi, r14
    call ctype
    LINE "%s v_this = g_->v_this; (void)v_this;", rax
.this_added:
    lea rdi, [s_g_this]
    mov rsi, r14
    call scope_add
.no_this:
    xor r15d, r15d
.param:
    cmp r15d, [rbx + Func.nparams]
    jge .params_done
    mov rax, [rbx + Func.params]
    mov r14, [rax + r15 * 8]
    mov rdi, [r14 + CVar.type]
    call ctype
    LSBPF .frame, " %s l%d;", rax, [r14 + CVar.id]
    LSBPF .make, `    g_->l%d = %s;\n`, [r14 + CVar.id], [r14 + CVar.cname]
    XFMT "g_->l%d", [r14 + CVar.id]
    mov [r14 + CVar.cname], rax
    mov rdi, rax
    mov rsi, [r14 + CVar.type]
    call scope_add
    inc r15d
    jmp .param
.params_done:
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    lea rdx, [rbp + .locals]
    call gen_collect
    xor r15d, r15d
.local:
    cmp r15d, [rbp + .locals + VEC_LEN]
    jge .locals_done
    mov rax, [rbp + .locals + VEC_DATA]
    mov r14, [rax + r15 * 8]
    mov rdi, [r14 + CVar.type]
    call ctype
    LSBPF .frame, " %s l%d;", rax, [r14 + CVar.id]
    XFMT "g_->l%d", [r14 + CVar.id]
    mov [r14 + CVar.cname], rax
    inc r15d
    jmp .local
.locals_done:
    LSBPUTS .frame, ` };\n`
    LSBPUTS .make, `    return &g_->hdr;\n}\n\n`
    ; not started yet: only the arguments are alive
    SBPUTS gen_drop, "    case 0:"
    mov r14, [scope]
    mov r15d, [r14 + EScope.vars + VEC_LEN]
.drop0:
    dec r15d
    js .drop0_done
    movsxd rax, r15d
    shl rax, 4                        ; * EVar_size
    add rax, [r14 + EScope.vars + VEC_DATA]
    mov rdi, [rax + EVar.type]
    mov rsi, [rax + EVar.cname]
    call release_s
    SBPF gen_drop, " %s", rax
    jmp .drop0
.drop0_done:
    SBPUTS gen_drop, ` break;\n`
    lea rax, [rbp + .entry]
    mov [o], rax
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    call st_list
    mov rdi, [scope]
    call release_scope
    LINE "g_->hdr.state = -1; return false;"
    lea rax, [rbp + .body]
    mov [o], rax
    LINE "int st_ = g_->hdr.state; g_->hdr.state = -2;"
    LINE "switch (st_) {"
    LINE "case 0: break;"
    mov r15d, 1
.resume:
    cmp r15d, [gen_nyields]
    jg .resume_done
    LINE "case %d: goto cs_y%d;", r15, r15
    inc r15d
    jmp .resume
.resume_done:
    LINE "default: g_->hdr.state = st_; return false;"
    LINE "}"
    LSBSTR .entry
    LSBPUTS .body, rax
    mov qword [scope], 0
    SBPF s_fprotos, `%s;\nstatic bool gen_%d(cs_gen *gb_, void *out_);\nstatic void gendrop_%d(cs_gen *gb_);\n`, r12, r13, r13
    LSBSTR .frame
    SBPUTS s_statics, rax
    LSBSTR .body
    SBPF s_funcs, `static bool gen_%d(cs_gen *gb_, void *out_) {\n%s}\n\n`, r13, rax
    lea rdi, [gen_drop]
    call sb_str
    SBPF s_funcs, `static void gendrop_%d(cs_gen *gb_) {\n    struct Gen_%d *g_ = (struct Gen_%d *)gb_; (void)g_;\n    switch (g_->hdr.state) {\n%s    default: break;\n    }\n}\n\n`, r13, r13, r13, rax
    LSBSTR .make
    SBPUTS s_funcs, rax
    UNFRAME

section .rodata
s_deref_this:   db "(*v_this)", 0
s_g_this:       db "g_->v_this", 0
section .text

; static void emit_func(Func *f): the function's prototype, body and closure parts
;   rbx = f, r12d = i, r13 = the capture / parameter, [rbp+.body] / [rbp+.st] = SBs
emit_func:
    FRAME 56
.body   equ -64
.st     equ -88
.x      equ -96
    mov rbx, rdi
    mov [fn], rdi
    cmp byte [rbx + Func.is_generator], 0
    je .plain
    call emit_generator
    UNFRAME
.plain:
    SB_ZERO .body
    lea rax, [rbp + .body]
    mov [o], rax
    mov qword [scope], 0
    mov rdi, rbx
    call find_unique_locals
    mov edi, 2
    xor esi, esi
    call push_escope
    cmp byte [rbx + Func.is_lambda], 0
    je .no_env
    xor r12d, r12d
.capture_name:
    cmp r12d, [rbx + Func.ncaptures]
    jge .capture_names_done
    mov rax, [rbx + Func.captures]
    mov r13, [rax + r12 * 8]
    XFMT "env_->c%d", [r13 + CVar.id]
    mov [r13 + CVar.cname], rax
    inc r12d
    jmp .capture_name
.capture_names_done:
    cmp dword [rbx + Func.ncaptures], 0
    je .no_env
    mov eax, [rbx + Func.id]
    LINE "struct Clo_%d *env_ = (struct Clo_%d *)self_;", rax, rax
.no_env:
    cmp qword [rbx + Func.this_var], 0
    je .no_this
    mov rsi, [rbx + Func.owner]
    cmp dword [rsi + Type.kind], TY_CLASS
    jne .no_this
    cmp byte [rbx + Func.is_ctor], 0
    jne .no_this
    lea rdi, [s_v_this]
    call scope_add
.no_this:
    xor r12d, r12d
.param_scope:
    cmp r12d, [rbx + Func.nparams]
    jge .param_scope_done
    mov rax, [rbx + Func.params]
    mov r13, [rax + r12 * 8]
    cmp byte [r13 + CVar.is_ref], 0
    jne .param_scope_next
    mov rdi, [r13 + CVar.cname]
    mov rsi, [r13 + CVar.type]
    call scope_add
.param_scope_next:
    inc r12d
    jmp .param_scope
.param_scope_done:
    xor r12d, r12d
.param_unique:
    cmp r12d, [rbx + Func.nparams]
    jge .param_unique_done
    mov rax, [rbx + Func.params]
    mov r13, [rax + r12 * 8]
    cmp byte [r13 + CVar.is_ref], 0
    je .param_unique_next
    cmp byte [r13 + CVar.unique], 0
    je .param_unique_next
    mov rax, [r13 + CVar.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .param_unique_next
    mov rdi, [rax + Type.elem]
    call td
    LINE "cs_list_unique(%s, %s);", [r13 + CVar.cname], rax
.param_unique_next:
    inc r12d
    jmp .param_unique
.param_unique_done:
    cmp byte [rbx + Func.has_self_tail], 0
    je .no_top
    LINE "cs_top: ;"
.no_top:
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    call st_list
    cmp byte [rbx + Func.is_ctor], 0
    jne .release
    mov rax, [rbx + Func.ret]
    cmp rax, [t_void]
    je .release
    LINE "cs_unreachable(-1);"
    jmp .ended
.release:
    mov rdi, [scope]
    call release_scope
.ended:
    mov qword [scope], 0
    mov rdi, rbx
    call signature
    SBPF s_fprotos, `%s;\n`, rax
    LSBSTR .body                      ; arguments right to left
    mov [rbp + .x], rax
    mov rdi, rbx
    call signature
    SBPF s_funcs, `%s {\n%s}\n\n`, rax, [rbp + .x]
    cmp byte [rbx + Func.is_lambda], 0
    je .out
    cmp dword [rbx + Func.ncaptures], 0
    jne .closure_struct
    SBPF s_statics, `static cs_closure clo_%d = { -1, (void *)%s, NULL, 0 };\n`, [rbx + Func.id], [rbx + Func.cname]
    jmp .out
.closure_struct:
    SB_ZERO .st
    LSBPF .st, "struct Clo_%d { cs_closure hdr;", [rbx + Func.id]
    xor r12d, r12d
.field:
    cmp r12d, [rbx + Func.ncaptures]
    jge .fields_done
    mov rax, [rbx + Func.captures]
    mov r13, [rax + r12 * 8]
    lea rax, [s_empty]
    lea rcx, [s_star]
    cmp byte [r13 + CVar.is_ref], 0
    cmovne rax, rcx
    mov [rbp + .x], rax
    mov rdi, [r13 + CVar.type]
    call ctype
    LSBPF .st, " %s %sc%d;", rax, [rbp + .x], [r13 + CVar.id]
    inc r12d
    jmp .field
.fields_done:
    mov eax, [rbx + Func.id]
    LSBPF .st, ` };\nstatic void dropclo_%d(cs_closure *c_) { struct Clo_%d *c = (struct Clo_%d *)c_; (void)c;`, rax, rax, rax
    xor r12d, r12d
.drop:
    cmp r12d, [rbx + Func.ncaptures]
    jge .drops_done
    mov rax, [rbx + Func.captures]
    mov r13, [rax + r12 * 8]
    cmp byte [r13 + CVar.is_ref], 0
    jne .drop_next
    XFMT "c->c%d", [r13 + CVar.id]
    mov rsi, rax
    mov rdi, [r13 + CVar.type]
    call release_s
    LSBPF .st, " %s", rax
.drop_next:
    inc r12d
    jmp .drop
.drops_done:
    LSBPUTS .st, ` }\n`
    LSBSTR .st
    SBPUTS s_statics, rax
.out:
    UNFRAME

; ======================================================================== the whole program

; char *emit_c_program(void): the C file for the checked program
;   rbx = loop index / item, r12 = the main function / import, r13 / r14 = scratch,
;   [rbp+.mainb], [rbp+.globals], [rbp+.out], [rbp+.cpp], [rbp+.w] = SBs
emit_c_program:
    FRAME 152
.mainb   equ -64
.globals equ -88
.out     equ -112
.cpp     equ -136
.w       equ -160
.arg     equ -168
.fin     equ -176
.k       equ -184
.x       equ -192
    SB_ZERO .mainb
    SB_ZERO .globals
    SB_ZERO .out
    SB_ZERO .cpp
    SB_ZERO .w
    xor ebx, ebx
.func:
    cmp ebx, [all_funcs + VEC_LEN]
    jge .funcs_done
    mov rax, [all_funcs + VEC_DATA]
    mov rdi, [rax + rbx * 8]
    cmp dword [rdi + Func.state], 2
    jne .func_next
    call emit_func
.func_next:
    inc ebx
    jmp .func
.funcs_done:
    mov rdi, [init_func]
    call emit_func

    ; main
    LSBPUTS .mainb, `int main(int argc, char **argv) {\n    cs_rt_init(argc, argv);\n    cs_locp = cs_locs_data;\n`
    cmp byte [program_uses_python], 0
    je .no_py_start
    LSBPUTS .mainb, `    cs_py_start();\n`
.no_py_start:
    LSBPUTS .mainb, `    cs_init_globals();\n`
    mov r12, [main_func]
    test r12, r12
    jz .main_done
    lea rax, [s_empty]
    cmp dword [r12 + Func.nparams], 0
    je .have_arg
    mov rdi, [t_string]
    call td
    XFMT "cs_args(%s)", rax
.have_arg:
    mov [rbp + .arg], rax
    lea rax, [s_empty]
    cmp byte [program_uses_python], 0
    je .have_fin
    lea rax, [s_py_finish]
.have_fin:
    cmp byte [opt_leak_check], 0
    je .fin_done
    XFMT `    cs_release_globals();\n    cs_leak_report(cs_leak_tab, (int)(sizeof cs_leak_tab / sizeof cs_leak_tab[0]) - 1);\n%s`, rax
.fin_done:
    mov [rbp + .fin], rax
    mov rax, [r12 + Func.ret]
    cmp rax, [t_void]
    jne .main_int
    LSBPF .mainb, `    %s(%s);\n    fflush(stdout);\n%s    return 0;\n`, [r12 + Func.cname], [rbp + .arg], [rbp + .fin]
    jmp .main_done
.main_int:
    LSBPF .mainb, `    int64_t r = %s(%s);\n    fflush(stdout);\n%s    return (int)r;\n`, [r12 + Func.cname], [rbp + .arg], [rbp + .fin]
.main_done:
    LSBPUTS .mainb, `}\n`

    xor ebx, ebx
.global:
    cmp ebx, [all_globals + VEC_LEN]
    jge .globals_done
    mov rax, [all_globals + VEC_DATA]
    mov r12, [rax + rbx * 8]
    mov rdi, [r12 + CVar.type]
    cmp dword [rdi + Type.kind], TY_ERROR
    je .global_next
    call ctype
    LSBPF .globals, `static %s %s;\n`, rax, [r12 + CVar.cname]
.global_next:
    inc ebx
    jmp .global
.globals_done:

    ; helper functions for every type that came up; generating them can bring in more types
    xor ebx, ebx
.helper:
    cmp ebx, [needed + VEC_LEN]
    jge .helpers_done
    mov rax, [needed + VEC_DATA]
    mov rdi, [rax + rbx * 8]
    call gen_helpers
    inc ebx
    jmp .helper
.helpers_done:

    LSBPUTS .out, `// Generated by the CSafe compiler. Do not edit.\n`
    cmp byte [program_uses_threads], 0
    je .no_threads
    LSBPUTS .out, `#define CS_PARALLEL 1\n`
.no_threads:
    cmp byte [program_uses_python], 0
    je .no_python
    LSBPUTS .out, `#define CS_PYTHON 1\n`
.no_python:
    cmp byte [program_uses_weak], 0
    je .no_weak
    LSBPUTS .out, `#define CS_WEAK 1\n`
.no_weak:
    cmp byte [opt_leak_check], 0
    je .no_leak
    LSBPUTS .out, `#define CS_LEAK_CHECK 1\n`
.no_leak:
    cmp dword [foreign_imports + VEC_LEN], 0
    je .no_foreign
    LSBPUTS .out, `#define CS_FOREIGN 1\n`
.no_foreign:
    LSBPUTS .out, `#include \"csafe_rt.h\"\n`
    xor ebx, ebx
.import:
    cmp ebx, [foreign_imports + VEC_LEN]
    jge .imports_done
    mov rax, [foreign_imports + VEC_DATA]
    mov r12, [rax + rbx * 8]
    cmp dword [r12 + ImportDecl.foreign], FOREIGN_PYTHON
    je .import_next
    mov qword [rbp + .k], 0
.header:
    mov eax, [rbp + .k]
    cmp eax, [r12 + ImportDecl.nheaders]
    jge .import_next
    mov rcx, [r12 + ImportDecl.headers]
    mov rcx, [rcx + rax * 8]          ; h
    cmp byte [rcx], '<'
    jne .header_quoted
    XFMT `#include %s\n`, rcx
    jmp .header_have
.header_quoted:
    XFMT `#include \"%s\"\n`, rcx
.header_have:
    lea rdi, [rbp + .out]
    lea rcx, [rbp + .cpp]
    cmp dword [r12 + ImportDecl.foreign], FOREIGN_C
    cmovne rdi, rcx
    mov rsi, rax
    call sb_puts
    inc qword [rbp + .k]
    jmp .header
.import_next:
    inc ebx
    jmp .import
.imports_done:
    LSBPUTS .out, `\n`
    cmp qword [s_cpp + SB.len], 0
    je .no_cpp
    LSBPUTS .w, `// Generated by the CSafe compiler: the way into the C++ code this program imports. Do not edit.\n#include <cstdint>\n#include <cstdlib>\n#include <cstring>\n#include <exception>\n#include <string>\n#include <vector>\n`
    LSBSTR .cpp
    LSBPUTS .w, rax
    LSBPUTS .w, `extern \"C\" void cs_foreign_fail(const char *what, int loc);\n#define CSW_TRY try {\n#define CSW_CATCH } catch (const std::exception &e_) { cs_foreign_fail(e_.what(), loc_); } catch (...) { cs_foreign_fail(\"an exception that is not a std::exception\", loc_); }\n`
    lea rdi, [s_cpp]
    call sb_str
    LSBPUTS .w, rax
    LSBSTR .w
    mov [foreign_cpp_source], rax
.no_cpp:
%macro OUT_SB 1
    lea rdi, [%1]
    call sb_str
    LSBPUTS .out, rax
%endmacro
    OUT_SB s_fwd
    OUT_SB s_defs
    LSBPUTS .out, `\n`
    OUT_SB s_lits
    OUT_SB s_protos
    OUT_SB s_fprotos
    OUT_SB rbp + .globals
    OUT_SB s_statics
    LSBPUTS .out, `\n`
    OUT_SB s_helpers
    LSBPUTS .out, `\n`
    OUT_SB s_funcs
    cmp byte [opt_leak_check], 0
    je .no_leak_end
    ; at the end of the program: let go of the globals, then say what is still alive
    LSBPUTS .out, `static void cs_release_globals(void) {\n`
    mov ebx, [all_globals + VEC_LEN]
.release_global:
    dec ebx
    js .released_globals
    mov rax, [all_globals + VEC_DATA]
    mov r12, [rax + rbx * 8]
    mov rdi, [r12 + CVar.type]
    cmp dword [rdi + Type.kind], TY_ERROR
    je .release_global
    call counted
    test al, al
    jz .release_global
    mov rdi, [r12 + CVar.type]
    mov rsi, [r12 + CVar.cname]
    call release_s
    LSBPF .out, `    %s\n`, rax
    jmp .release_global
.released_globals:
    lea rdi, [s_leaks]
    call sb_str
    LSBPF .out, `}\nstatic const cs_leak_ent cs_leak_tab[] = {\n%s    { NULL, NULL }\n};\n\n`, rax
.no_leak_end:
    LSBPUTS .out, `static const cs_loc cs_locs_data[] = {\n`
    xor ebx, ebx
.loc:
    cmp ebx, [locs + VEC_LEN]
    jge .locs_done
    imul r12, rbx, Loc_size
    add r12, [locs + VEC_DATA]
    mov edi, [r12 + Loc.file]         ; arguments right to left
    call src_path
    mov rdi, rax
    call strlen
    mov [rbp + .x], rax
    mov edi, [r12 + Loc.file]
    call src_path
    mov rdi, rax
    mov esi, [rbp + .x]
    call c_escape
    LSBPF .out, `    { \"%s\", %d, %d },\n`, rax, [r12 + Loc.line], [r12 + Loc.col]
    inc ebx
    jmp .loc
.locs_done:
    LSBPUTS .out, `    { \"\", 0, 0 }\n};\n\n`
    LSBSTR .mainb
    LSBPUTS .out, rax
    LSBSTR .out
    UNFRAME

section .rodata
s_py_finish:    db "    cs_py_finish();", 10, 0
section .text

section .note.GNU-stack noalloc noexec nowrite progbits
