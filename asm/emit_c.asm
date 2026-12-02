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
