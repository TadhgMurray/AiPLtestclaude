; types.asm: type construction (replaces src/types.c; declarations in src/core.h).
; Every distinct type exists exactly once, so types are compared by address.
;
; Local convention: intern_type takes its eight arguments in registers,
;     edi = kind, rsi = elem, rdx = val, rcx = args, r8d = nargs, r9 = ret,
;     r10 = decl, r11 = name
; (the C version passes the last two on the stack).

%include "layouts.inc"
%include "macros.inc"

default rel
bits 64

extern xalloc, xgrow, xfmt, xstrndup, sb_putc, sb_puts
extern type_info, type_is_boxed_enum
extern memcpy
extern t_py

global t_error, t_void, t_bool, t_int, t_float, t_char, t_string, t_byte, t_none
global t_empty_list, t_empty_braces, t_range, t_i8, t_i16, t_i32, t_u16, t_u32, t_u64, t_f32
global all_types
global types_init, type_list, type_set, type_map, type_opt, type_stream, type_weak
global type_foreign, type_mutex, type_atomic, type_tuple, type_func, type_nominal, type_param
global type_is_int, type_is_float, type_is_number, type_is_signed, type_bits
global type_str, type_has_param, type_subst, type_is_managed

; VEC(T) { T *data; int len; int cap; }, as the C macro lays it out.
%define Vec_data    0
%define Vec_len     8
%define Vec_cap     12

%define TBUCKETS    4096

section .rodata
str_q:          db "?", 0
str_void:       db "void", 0
str_bool:       db "bool", 0
str_int:        db "int", 0
str_i8:         db "i8", 0
str_i16:        db "i16", 0
str_i32:        db "i32", 0
str_byte:       db "byte", 0
str_u16:        db "u16", 0
str_u32:        db "u32", 0
str_u64:        db "u64", 0
str_float:      db "float", 0
str_f32:        db "f32", 0
str_char:       db "char", 0
str_string:     db "string", 0
str_none:       db "none", 0
str_empty_list: db "[]", 0
str_empty_br:   db "{}", 0
str_range:      db "range", 0
str_py:         db "Py", 0
fmt_list:       db "%s[]", 0
fmt_list_fn:    db "(%s)[]", 0
fmt_opt:        db "%s?", 0
fmt_opt_fn:     db "(%s)?", 0
fmt_set:        db "set<%s>", 0
fmt_map:        db "map<%s, %s>", 0
fmt_stream:     db "stream<%s>", 0
fmt_mutex:      db "Mutex<%s>", 0
fmt_atomic:     db "Atomic<%s>", 0
fmt_weak:       db "weak %s?", 0
str_comma:      db ", ", 0
str_arrow:      db " => ", 0

section .bss
align 8
t_error:        resq 1
t_void:         resq 1
t_bool:         resq 1
t_int:          resq 1
t_float:        resq 1
t_char:         resq 1
t_string:       resq 1
t_byte:         resq 1
t_none:         resq 1
t_empty_list:   resq 1
t_empty_braces: resq 1
t_range:        resq 1
t_i8:           resq 1
t_i16:          resq 1
t_i32:          resq 1
t_u16:          resq 1
t_u32:          resq 1
t_u64:          resq 1
t_f32:          resq 1
all_types:      resq 2              ; TypeVec: data, len, cap
buckets:        resq TBUCKETS       ; heads of the intern chains

section .text

; ---------------------------------------------------------------------------
; static Type *mk(TyKind k)           edi = k
;   A fresh zeroed type with the next id, appended to all_types (capacity 8, then
;   doubling, grown with xgrow).   rbx = the new type, r12d = k
; ---------------------------------------------------------------------------
mk:
    push rbx
    push r12
    push r13
    mov r12d, edi
    mov edi, Type_size
    call xalloc
    mov rbx, rax
    mov [rbx+Type.kind], r12d
    mov eax, [all_types+Vec_len]
    mov [rbx+Type.id], eax            ; t->id = all_types.len
    cmp eax, [all_types+Vec_cap]
    jne .room
    mov r13d, [all_types+Vec_cap]     ; ncap = cap ? cap * 2 : 8
    add r13d, r13d
    jne .grow
    mov r13d, 8
.grow:
    mov rdi, [all_types+Vec_data]
    mov esi, [all_types+Vec_cap]
    shl rsi, 3                        ; sizeof(Type *) * cap
    mov edx, r13d
    shl rdx, 3                        ; sizeof(Type *) * ncap
    call xgrow
    mov [all_types+Vec_data], rax
    mov [all_types+Vec_cap], r13d
.room:
    movsxd rax, dword [all_types+Vec_len]
    mov rdx, [all_types+Vec_data]
    mov [rdx+rax*8], rbx
    inc dword [all_types+Vec_len]
    mov rax, rbx
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static Type *intern_type(kind, elem, val, args, nargs, ret, decl, name)
;   Looks for an existing type with exactly these parts in the chain picked by a hash
;   of them; makes (and chains) a new one when there is none.
;   The arguments are saved in the frame:
;     [rsp+0] kind  [rsp+8] elem  [rsp+16] val  [rsp+24] args  [rsp+32] nargs
;     [rsp+40] ret  [rsp+48] decl  [rsp+56] name  [rsp+64] address of the chain head
;   rbx = the chain head's address / the new type
; ---------------------------------------------------------------------------
IT_KIND  equ 0
IT_ELEM  equ 8
IT_VAL   equ 16
IT_ARGS  equ 24
IT_NARGS equ 32
IT_RET   equ 40
IT_DECL  equ 48
IT_NAME  equ 56
IT_HEAD  equ 64

intern_type:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    sub rsp, 80
    mov [rsp+IT_KIND], rdi
    mov [rsp+IT_ELEM], rsi
    mov [rsp+IT_VAL], rdx
    mov [rsp+IT_ARGS], rcx
    mov [rsp+IT_NARGS], r8
    mov [rsp+IT_RET], r9
    mov [rsp+IT_DECL], r10
    mov [rsp+IT_NAME], r11
    ; h = kind * 31 + elem * 17 + val * 13 + ret * 7 + decl * 5 + name * 3
    mov eax, edi
    imul rax, rax, 31
    imul rsi, rsi, 17
    add rax, rsi
    imul rdx, rdx, 13
    add rax, rdx
    imul r9, r9, 7
    add rax, r9
    imul r10, r10, 5
    add rax, r10
    imul r11, r11, 3
    add rax, r11
    xor edx, edx                      ; for each arg: h = h * 1000003 + arg
.hash_args:
    cmp edx, r8d
    jge .hashed
    imul rax, rax, 1000003
    add rax, [rcx+rdx*8]
    inc edx
    jmp .hash_args
.hashed:
    shr rax, 4
    and eax, TBUCKETS - 1
    lea rdx, [buckets]
    lea rbx, [rdx+rax*8]
    mov [rsp+IT_HEAD], rbx
    mov rdi, [rbx]                    ; t = *b
.search:
    test rdi, rdi
    je .create
    mov eax, [rsp+IT_KIND]
    cmp [rdi+Type.kind], eax
    jne .next
    mov rax, [rsp+IT_ELEM]
    cmp [rdi+Type.elem], rax
    jne .next
    mov rax, [rsp+IT_VAL]
    cmp [rdi+Type.val], rax
    jne .next
    mov rax, [rsp+IT_RET]
    cmp [rdi+Type.ret], rax
    jne .next
    mov rax, [rsp+IT_DECL]
    cmp [rdi+Type.decl], rax
    jne .next
    mov rax, [rsp+IT_NAME]
    cmp [rdi+Type.name], rax
    jne .next
    mov eax, [rsp+IT_NARGS]
    cmp [rdi+Type.nargs], eax
    jne .next
    mov rsi, [rdi+Type.args]          ; the argument lists must agree too
    mov rdx, [rsp+IT_ARGS]
    xor ecx, ecx
.same_args:
    cmp ecx, eax
    jge .found
    mov r8, [rdx+rcx*8]
    cmp [rsi+rcx*8], r8
    jne .next
    inc ecx
    jmp .same_args
.next:
    mov rdi, [rdi+Type.next]
    jmp .search
.found:
    mov rax, rdi
    jmp .out
.create:
    mov edi, [rsp+IT_KIND]
    call mk
    mov rbx, rax
    mov rax, [rsp+IT_ELEM]
    mov [rbx+Type.elem], rax
    mov rax, [rsp+IT_VAL]
    mov [rbx+Type.val], rax
    mov rax, [rsp+IT_RET]
    mov [rbx+Type.ret], rax
    mov rax, [rsp+IT_DECL]
    mov [rbx+Type.decl], rax
    mov rax, [rsp+IT_NAME]
    mov [rbx+Type.name], rax
    mov eax, [rsp+IT_NARGS]
    mov [rbx+Type.nargs], eax
    test eax, eax
    je .no_args
    movsxd rdi, eax                   ; t->args = copy of the argument array
    shl rdi, 3
    call xalloc
    mov [rbx+Type.args], rax
    mov rdi, rax
    mov rsi, [rsp+IT_ARGS]
    movsxd rdx, dword [rsp+IT_NARGS]
    shl rdx, 3
    ccall memcpy
.no_args:
    mov rcx, [rsp+IT_HEAD]            ; push on the chain
    mov rax, [rcx]
    mov [rbx+Type.next], rax
    mov [rcx], rbx
    mov rax, rbx
.out:
    add rsp, 80
    pop r12
    pop rbx
    pop rbp
    ret

; intern_elem: intern_type with only a kind (edi) and an element type (rsi)
intern_elem:
    xor edx, edx
    xor ecx, ecx
    xor r8d, r8d
    xor r9d, r9d
    xor r10d, r10d
    xor r11d, r11d
    jmp intern_type

; ---------------------------------------------------------------------------
; void types_init(void)               makes the basic types, in a fixed order (the ids)
; ---------------------------------------------------------------------------
%macro MAKE 2                         ; MAKE kind, variable
    mov edi, %1
    call mk
    mov [%2], rax
%endmacro

types_init:
    sub rsp, 8
    MAKE TY_ERROR, t_error
    MAKE TY_VOID, t_void
    MAKE TY_BOOL, t_bool
    MAKE TY_INT, t_int
    MAKE TY_I8, t_i8
    MAKE TY_I16, t_i16
    MAKE TY_I32, t_i32
    MAKE TY_U8, t_byte
    MAKE TY_U16, t_u16
    MAKE TY_U32, t_u32
    MAKE TY_U64, t_u64
    MAKE TY_FLOAT, t_float
    MAKE TY_F32, t_f32
    MAKE TY_CHAR, t_char
    MAKE TY_STRING, t_string
    MAKE TY_NONE, t_none
    MAKE TY_EMPTY_LIST, t_empty_list
    MAKE TY_EMPTY_BRACES, t_empty_braces
    MAKE TY_RANGE, t_range
    MAKE TY_PY, t_py
    add rsp, 8
    ret

; ---------------------------------------------------------------------------
; Type constructors: each one interns a type from its parts.
; ---------------------------------------------------------------------------

; Type *type_list(Type *elem)         rdi = elem
type_list:
    mov rsi, rdi
    mov edi, TY_LIST
    jmp intern_elem

; Type *type_set(Type *elem)
type_set:
    mov rsi, rdi
    mov edi, TY_SET
    jmp intern_elem

; Type *type_map(Type *key, Type *val)   rdi = key, rsi = val
type_map:
    mov rdx, rsi
    mov rsi, rdi
    mov edi, TY_MAP
    xor ecx, ecx
    xor r8d, r8d
    xor r9d, r9d
    xor r10d, r10d
    xor r11d, r11d
    jmp intern_type

; Type *type_opt(Type *elem)          an optional of the error type is the error type
type_opt:
    cmp dword [rdi+Type.kind], TY_ERROR
    jne .make
    mov rax, rdi
    ret
.make:
    mov rsi, rdi
    mov edi, TY_OPT
    jmp intern_elem

; Type *type_stream(Type *elem)
type_stream:
    mov rsi, rdi
    mov edi, TY_STREAM
    jmp intern_elem

; Type *type_weak(Type *cls)
type_weak:
    mov rsi, rdi
    mov edi, TY_WEAK
    jmp intern_elem

; Type *type_mutex(Type *elem)
type_mutex:
    mov rsi, rdi
    mov edi, TY_MUTEX
    jmp intern_elem

; Type *type_atomic(Type *elem)
type_atomic:
    mov rsi, rdi
    mov edi, TY_ATOMIC
    jmp intern_elem

; Type *type_foreign(TypeDecl *d)     rdi = d
type_foreign:
    mov r10, rdi
    mov edi, TY_FOREIGN
    xor esi, esi
    xor edx, edx
    xor ecx, ecx
    xor r8d, r8d
    xor r9d, r9d
    xor r11d, r11d
    jmp intern_type

; Type *type_tuple(Type **parts, int n)   rdi = parts, esi = n
type_tuple:
    mov rcx, rdi
    mov r8d, esi
    mov edi, TY_TUPLE
    xor esi, esi
    xor edx, edx
    xor r9d, r9d
    xor r10d, r10d
    xor r11d, r11d
    jmp intern_type

; Type *type_func(Type **params, int n, Type *ret)   rdi = params, esi = n, rdx = ret
type_func:
    mov rcx, rdi
    mov r8d, esi
    mov r9, rdx
    mov edi, TY_FUNC
    xor esi, esi
    xor edx, edx
    xor r10d, r10d
    xor r11d, r11d
    jmp intern_type

; Type *type_nominal(TypeDecl *decl, Type **args, int n)   rdi = decl, rsi = args, edx = n
;   the kind of type follows the kind of declaration: struct, class, enum, else interface
type_nominal:
    mov r10, rdi
    mov rcx, rsi
    mov r8d, edx
    mov edi, TY_STRUCT
    mov eax, [r10+TypeDecl.kind]
    cmp eax, D_STRUCT
    je .kind
    mov edi, TY_CLASS
    cmp eax, D_CLASS
    je .kind
    mov edi, TY_ENUM
    cmp eax, D_ENUM
    je .kind
    mov edi, TY_INTERFACE
.kind:
    xor esi, esi
    xor edx, edx
    xor r9d, r9d
    xor r11d, r11d
    jmp intern_type

; Type *type_param(const char *name, void *owner, int index)   rdi = name, rsi = owner
;   the index is not part of the type
type_param:
    mov r11, rdi
    mov r10, rsi
    mov edi, TY_PARAM
    xor esi, esi
    xor edx, edx
    xor ecx, ecx
    xor r8d, r8d
    xor r9d, r9d
    jmp intern_type

; ---------------------------------------------------------------------------
; Classification
; ---------------------------------------------------------------------------

; bool type_is_int(Type *t)           any whole-number type: TY_INT .. TY_U64
type_is_int:
    mov eax, [rdi+Type.kind]
    sub eax, TY_INT
    cmp eax, TY_U64 - TY_INT
    setbe al
    movzx eax, al
    ret

; bool type_is_float(Type *t)         float or f32
type_is_float:
    mov ecx, [rdi+Type.kind]
    xor eax, eax
    cmp ecx, TY_FLOAT
    sete al
    cmp ecx, TY_F32
    sete dl
    or al, dl
    ret

; bool type_is_number(Type *t)        whole or decimal
type_is_number:
    mov ecx, [rdi+Type.kind]
    lea eax, [rcx-TY_INT]
    cmp eax, TY_U64 - TY_INT
    setbe al
    cmp ecx, TY_FLOAT
    sete dl
    or al, dl
    cmp ecx, TY_F32
    sete dl
    or al, dl
    movzx eax, al
    ret

; bool type_is_signed(Type *t)        int, i8, i16, i32
type_is_signed:
    mov ecx, [rdi+Type.kind]
    xor eax, eax
    cmp ecx, TY_INT
    je .yes
    cmp ecx, TY_I8
    je .yes
    cmp ecx, TY_I16
    je .yes
    cmp ecx, TY_I32
    jne .no
.yes:
    mov eax, 1
.no:
    ret

; int type_bits(Type *t)              width in bits: 8, 16, 32, else 64
type_bits:
    mov ecx, [rdi+Type.kind]
    mov eax, 8
    cmp ecx, TY_I8
    je .out
    cmp ecx, TY_U8
    je .out
    mov eax, 16
    cmp ecx, TY_I16
    je .out
    cmp ecx, TY_U16
    je .out
    mov eax, 32
    cmp ecx, TY_I32
    je .out
    cmp ecx, TY_U32
    je .out
    cmp ecx, TY_F32
    je .out
    cmp ecx, TY_CHAR
    je .out
    mov eax, 64
.out:
    ret

; ---------------------------------------------------------------------------
; const char *type_str(Type *t)       rdi = t; the display form, cached in t->text
;   rbx = t, r12 = the text being made, r13 = scratch / loop index
; ---------------------------------------------------------------------------
TS_SB equ -72                         ; SB b = {0}   (24 bytes: data, len, cap)

; SIMPLE kind, string: types whose text is fixed
%macro SIMPLE 2
    cmp eax, %1
    jne %%next
    lea r12, [%2]
    jmp .done
%%next:
%endmacro

type_str:
    test rdi, rdi
    jne .have
    lea rax, [str_q]
    ret
.have:
    mov rax, [rdi+Type.text]
    test rax, rax
    je .make
    ret
.make:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 48
    mov rbx, rdi
    lea r12, [str_q]
    mov eax, [rbx+Type.kind]
    SIMPLE TY_ERROR, str_q
    SIMPLE TY_VOID, str_void
    SIMPLE TY_BOOL, str_bool
    SIMPLE TY_INT, str_int
    SIMPLE TY_I8, str_i8
    SIMPLE TY_I16, str_i16
    SIMPLE TY_I32, str_i32
    SIMPLE TY_U8, str_byte
    SIMPLE TY_U16, str_u16
    SIMPLE TY_U32, str_u32
    SIMPLE TY_U64, str_u64
    SIMPLE TY_FLOAT, str_float
    SIMPLE TY_F32, str_f32
    SIMPLE TY_CHAR, str_char
    SIMPLE TY_STRING, str_string
    SIMPLE TY_NONE, str_none
    SIMPLE TY_EMPTY_LIST, str_empty_list
    SIMPLE TY_EMPTY_BRACES, str_empty_br
    SIMPLE TY_RANGE, str_range
    SIMPLE TY_PY, str_py
    cmp eax, TY_LIST                  ; elem[]  or  (elem)[]  for a function element
    jne .not_list
    lea r12, [fmt_list]
    mov rdi, [rbx+Type.elem]
    cmp dword [rdi+Type.kind], TY_FUNC
    jne .elem_fmt
    lea r12, [fmt_list_fn]
    jmp .elem_fmt
.not_list:
    cmp eax, TY_SET
    jne .not_set
    lea r12, [fmt_set]
    jmp .elem_fmt
.not_set:
    cmp eax, TY_MAP
    jne .not_map
    mov rdi, [rbx+Type.elem]
    call type_str
    mov r13, rax
    mov rdi, [rbx+Type.val]
    call type_str
    mov rdx, rax
    mov rsi, r13
    lea rdi, [fmt_map]
    xor eax, eax
    call xfmt
    mov r12, rax
    jmp .done
.not_map:
    cmp eax, TY_OPT                   ; elem?  or  (elem)?  for a function element
    jne .not_opt
    lea r12, [fmt_opt]
    mov rdi, [rbx+Type.elem]
    cmp dword [rdi+Type.kind], TY_FUNC
    jne .elem_fmt
    lea r12, [fmt_opt_fn]
    jmp .elem_fmt
.not_opt:
    cmp eax, TY_STREAM
    jne .not_stream
    lea r12, [fmt_stream]
    jmp .elem_fmt
.not_stream:
    cmp eax, TY_MUTEX
    jne .not_mutex
    lea r12, [fmt_mutex]
    jmp .elem_fmt
.not_mutex:
    cmp eax, TY_ATOMIC
    jne .not_atomic
    lea r12, [fmt_atomic]
    jmp .elem_fmt
.not_atomic:
    cmp eax, TY_WEAK
    jne .not_weak
    lea r12, [fmt_weak]
    jmp .elem_fmt
.not_weak:
    cmp eax, TY_TUPLE
    jne .not_tuple
    mov qword [rbp+TS_SB], 0          ; SB b = {0}
    mov qword [rbp+TS_SB+8], 0
    mov qword [rbp+TS_SB+16], 0
    lea rdi, [rbp+TS_SB]
    mov esi, '('
    call sb_putc
    call .parts                       ; the parts, separated by ", "
    lea rdi, [rbp+TS_SB]
    mov esi, ')'
    call sb_putc
    jmp .from_sb
.not_tuple:
    cmp eax, TY_FUNC
    jne .not_func
    mov qword [rbp+TS_SB], 0
    mov qword [rbp+TS_SB+8], 0
    mov qword [rbp+TS_SB+16], 0
    cmp dword [rbx+Type.nargs], 1     ; a lone parameter that is no tuple or function is written bare
    jne .func_parens
    mov rax, [rbx+Type.args]
    mov rdi, [rax]
    cmp dword [rdi+Type.kind], TY_TUPLE
    je .func_parens
    cmp dword [rdi+Type.kind], TY_FUNC
    je .func_parens
    call type_str
    lea rdi, [rbp+TS_SB]
    mov rsi, rax
    call sb_puts
    jmp .func_ret
.func_parens:
    lea rdi, [rbp+TS_SB]
    mov esi, '('
    call sb_putc
    call .parts
    lea rdi, [rbp+TS_SB]
    mov esi, ')'
    call sb_putc
.func_ret:
    lea rdi, [rbp+TS_SB]
    lea rsi, [str_arrow]
    call sb_puts
    mov rdi, [rbx+Type.ret]
    call type_str
    lea rdi, [rbp+TS_SB]
    mov rsi, rax
    call sb_puts
    jmp .from_sb
.not_func:
    cmp eax, TY_STRUCT
    je .nominal
    cmp eax, TY_CLASS
    je .nominal
    cmp eax, TY_ENUM
    je .nominal
    cmp eax, TY_INTERFACE
    jne .not_nominal
.nominal:
    mov rax, [rbx+Type.decl]
    mov r12, [rax+TypeDecl.name]
    cmp dword [rbx+Type.nargs], 0     ; no arguments: just the declaration's name
    je .done
    mov qword [rbp+TS_SB], 0          ; Name<arg, ...>
    mov qword [rbp+TS_SB+8], 0
    mov qword [rbp+TS_SB+16], 0
    lea rdi, [rbp+TS_SB]
    mov rsi, r12
    call sb_puts
    lea rdi, [rbp+TS_SB]
    mov esi, '<'
    call sb_putc
    call .parts
    lea rdi, [rbp+TS_SB]
    mov esi, '>'
    call sb_putc
    jmp .from_sb
.not_nominal:
    cmp eax, TY_PARAM
    jne .not_param
    mov r12, [rbx+Type.name]
    jmp .done
.not_param:
    cmp eax, TY_FOREIGN
    jne .done                         ; any other kind: "?"
    mov rax, [rbx+Type.decl]
    mov r12, [rax+TypeDecl.name]
    jmp .done

.elem_fmt:                            ; s = xfmt(r12, type_str(elem))
    mov rdi, [rbx+Type.elem]
    call type_str
    mov rsi, rax
    mov rdi, r12
    xor eax, eax
    call xfmt
    mov r12, rax
    jmp .done

.from_sb:                             ; s = xstrndup(b.data, b.len)
    mov rdi, [rbp+TS_SB]
    mov rsi, [rbp+TS_SB+8]
    call xstrndup
    mov r12, rax
.done:
    mov [rbx+Type.text], r12
    mov rax, r12
    add rsp, 48
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; for (i = 0; i < t->nargs; i++) { if (i) sb_puts(&b, ", "); sb_puts(&b, type_str(t->args[i])); }
; (a local subroutine of type_str: called with the frame of type_str, so it needs the
; stack aligned like the caller's calls: one more return address makes up for that.)
.parts:
    sub rsp, 8
    xor r13d, r13d
.parts_loop:
    cmp r13d, [rbx+Type.nargs]
    jge .parts_done
    test r13d, r13d
    je .first
    lea rdi, [rbp+TS_SB]
    lea rsi, [str_comma]
    call sb_puts
.first:
    mov rax, [rbx+Type.args]
    mov rdi, [rax+r13*8]
    call type_str
    lea rdi, [rbp+TS_SB]
    mov rsi, rax
    call sb_puts
    inc r13d
    jmp .parts_loop
.parts_done:
    add rsp, 8
    ret

; ---------------------------------------------------------------------------
; bool type_has_param(Type *t)        does a type parameter occur anywhere inside t?
;   rbx = t, r12d = index into args
; ---------------------------------------------------------------------------
type_has_param:
    test rdi, rdi
    jne .have
    xor eax, eax
    ret
.have:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov eax, 1
    cmp dword [rbx+Type.kind], TY_PARAM
    je .out
    mov rdi, [rbx+Type.elem]
    test rdi, rdi
    je .no_elem
    call type_has_param
    test al, al
    jne .yes
.no_elem:
    mov rdi, [rbx+Type.val]
    test rdi, rdi
    je .no_val
    call type_has_param
    test al, al
    jne .yes
.no_val:
    mov rdi, [rbx+Type.ret]
    test rdi, rdi
    je .no_ret
    call type_has_param
    test al, al
    jne .yes
.no_ret:
    xor r12d, r12d
.args:
    cmp r12d, [rbx+Type.nargs]
    jge .no
    mov rax, [rbx+Type.args]
    mov rdi, [rax+r12*8]
    call type_has_param
    test al, al
    jne .yes
    inc r12d
    jmp .args
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    movzx eax, al
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Type *type_subst(Type *t, Type **from, Type **to, int n)
;   rdi = t, rsi = from, rdx = to, ecx = n. Replaces the parameter from[i] by to[i]
;   (when that is not NULL) everywhere in t, re-interning the types around it.
;   rbx = t, r12 = from, r13 = to, r14d = n, r15d = na / loop index;
;   Type *args[64] is in the frame.
; ---------------------------------------------------------------------------
SS_ARGS equ -552

type_subst:
    test rdi, rdi
    je .ret_t
    test ecx, ecx
    jne .go
.ret_t:
    mov rax, rdi
    ret
.go:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 520
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    cmp dword [rbx+Type.kind], TY_PARAM
    jne .composite
    xor ecx, ecx                      ; a parameter: look it up
.find:
    cmp ecx, r14d
    jge .same
    cmp [r12+rcx*8], rbx
    je .hit
    inc ecx
    jmp .find
.hit:
    mov rax, [r13+rcx*8]              ; to[i] ? to[i] : t
    test rax, rax
    jne .out
.same:
    mov rax, rbx
    jmp .out
.composite:
    mov rdi, rbx
    call type_has_param
    test al, al
    jne .subst
    mov rax, rbx
    jmp .out
.subst:
    mov r15d, [rbx+Type.nargs]        ; na = min(nargs, 64)
    cmp r15d, 64
    jle .na_ok
    mov r15d, 64
.na_ok:
    xor ecx, ecx
.sub_args:
    cmp ecx, r15d
    jge .dispatch
    mov [rbp+SS_ARGS-8], rcx          ; (the index survives the recursive call here)
    mov rax, [rbx+Type.args]
    mov rdi, [rax+rcx*8]
    mov rsi, r12
    mov rdx, r13
    mov ecx, r14d
    call type_subst
    mov rcx, [rbp+SS_ARGS-8]
    mov [rbp+SS_ARGS+rcx*8], rax
    inc ecx
    jmp .sub_args
.dispatch:
    mov eax, [rbx+Type.kind]
    cmp eax, TY_LIST
    je .one_elem
    cmp eax, TY_SET
    je .one_elem
    cmp eax, TY_OPT
    je .one_elem
    cmp eax, TY_STREAM
    je .one_elem
    cmp eax, TY_MUTEX
    je .one_elem
    cmp eax, TY_WEAK
    je .one_elem
    cmp eax, TY_ATOMIC
    je .one_elem
    cmp eax, TY_MAP
    je .map
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_FUNC
    je .func
    cmp eax, TY_STRUCT
    je .nominal
    cmp eax, TY_CLASS
    je .nominal
    cmp eax, TY_ENUM
    je .nominal
    cmp eax, TY_INTERFACE
    je .nominal
    mov rax, rbx                      ; any other kind has nothing to substitute
    jmp .out
.one_elem:
    mov rdi, [rbx+Type.elem]
    mov rsi, r12
    mov rdx, r13
    mov ecx, r14d
    call type_subst
    mov rdi, rax
    mov eax, [rbx+Type.kind]
    cmp eax, TY_LIST
    je .mk_list
    cmp eax, TY_SET
    je .mk_set
    cmp eax, TY_OPT
    je .mk_opt
    cmp eax, TY_STREAM
    je .mk_stream
    cmp eax, TY_MUTEX
    je .mk_mutex
    cmp eax, TY_WEAK
    je .mk_weak
    call type_atomic
    jmp .out
.mk_list:
    call type_list
    jmp .out
.mk_set:
    call type_set
    jmp .out
.mk_opt:
    call type_opt
    jmp .out
.mk_stream:
    call type_stream
    jmp .out
.mk_mutex:
    call type_mutex
    jmp .out
.mk_weak:
    call type_weak
    jmp .out
.map:
    mov rdi, [rbx+Type.elem]
    mov rsi, r12
    mov rdx, r13
    mov ecx, r14d
    call type_subst
    mov [rbp+SS_ARGS-8], rax          ; the key, while the value is worked out
    mov rdi, [rbx+Type.val]
    mov rsi, r12
    mov rdx, r13
    mov ecx, r14d
    call type_subst
    mov rsi, rax
    mov rdi, [rbp+SS_ARGS-8]
    call type_map
    jmp .out
.tuple:
    lea rdi, [rbp+SS_ARGS]
    mov esi, r15d
    call type_tuple
    jmp .out
.func:
    mov rdi, [rbx+Type.ret]
    mov rsi, r12
    mov rdx, r13
    mov ecx, r14d
    call type_subst
    mov rdx, rax
    lea rdi, [rbp+SS_ARGS]
    mov esi, r15d
    call type_func
    jmp .out
.nominal:
    mov rdi, [rbx+Type.decl]
    lea rsi, [rbp+SS_ARGS]
    mov edx, r15d
    call type_nominal
.out:
    add rsp, 520
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; ---------------------------------------------------------------------------
; bool type_is_managed(Type *t)       does a value of t hold counted storage?
;   Cached in t->managed (0 unknown, 1 no, 2 yes). A struct is marked "no" while its
;   fields are examined, which guards against a struct that contains itself.
;   rbx = t, r12d = m, r13 = the TypeInfo, r14d = loop index
; ---------------------------------------------------------------------------
type_is_managed:
    mov eax, [rdi+Type.managed]
    test eax, eax
    je .compute
    cmp eax, 2
    sete al
    movzx eax, al
    ret
.compute:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    xor r12d, r12d
    mov eax, [rbx+Type.kind]
    cmp eax, TY_STRING
    je .yes
    cmp eax, TY_LIST
    je .yes
    cmp eax, TY_MAP
    je .yes
    cmp eax, TY_SET
    je .yes
    cmp eax, TY_FUNC
    je .yes
    cmp eax, TY_STREAM
    je .yes
    cmp eax, TY_MUTEX
    je .yes
    cmp eax, TY_ATOMIC
    je .yes
    cmp eax, TY_CLASS
    je .yes
    cmp eax, TY_INTERFACE
    je .yes
    cmp eax, TY_PY
    je .yes
    cmp eax, TY_WEAK
    je .yes
    cmp eax, TY_FOREIGN               ; a C++ object is held through a counted handle
    jne .not_foreign
    mov rax, [rbx+Type.decl]
    cmp dword [rax+TypeDecl.foreign], FOREIGN_CPP
    sete r12b
    jmp .store
.not_foreign:
    cmp eax, TY_ENUM
    jne .not_enum
    mov rdi, rbx
    call type_is_boxed_enum
    movzx r12d, al
    jmp .store
.not_enum:
    cmp eax, TY_OPT
    jne .not_opt
    mov rdi, [rbx+Type.elem]
    call type_is_managed
    movzx r12d, al
    jmp .store
.not_opt:
    cmp eax, TY_TUPLE
    jne .not_tuple
    xor r14d, r14d                    ; every part is examined, even after a hit
.parts:
    cmp r14d, [rbx+Type.nargs]
    jge .store
    mov rax, [rbx+Type.args]
    mov rdi, [rax+r14*8]
    call type_is_managed
    test al, al
    je .parts_next
    mov r12d, 1
.parts_next:
    inc r14d
    jmp .parts
.not_tuple:
    cmp eax, TY_STRUCT
    jne .store
    mov rdi, rbx
    call type_info
    mov r13, rax
    mov dword [rbx+Type.managed], 1
    xor r14d, r14d
.fields:
    cmp r14d, [r13+TypeInfo.nfields]
    jge .store
    movsxd rax, r14d
    imul rax, rax, Field_size
    add rax, [r13+TypeInfo.fields]
    mov rdi, [rax+Field.type]
    call type_is_managed
    test al, al
    je .fields_next
    mov r12d, 1
.fields_next:
    inc r14d
    jmp .fields
.yes:
    mov r12d, 1
.store:
    mov eax, 1
    mov ecx, 2
    test r12d, r12d
    cmovne eax, ecx
    mov [rbx+Type.managed], eax
    mov eax, r12d
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

section .note.GNU-stack noexec
