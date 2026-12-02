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

%ifdef DEV
%include "dev_globals.inc"
%endif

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

; struct Seq { SB pre, post; }: statements to run before and after a value
%define Seq.pre     0
%define Seq.post    SB_size
%define Seq_size    (2 * SB_size)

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

; static bool managed(Type *t), here named counted (the native generator has a managed): holds counted storage (an error type never does)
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
