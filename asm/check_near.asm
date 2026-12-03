; check_near.asm: names to offer when one is not found (replaces src/check_near.c;
; declarations in src/check.h). A search starts with near_start(name) and ends with
; near_help() (util.asm); the functions here offer it the names that the missing one
; could have been.
;
; Conventions of this file:
;   - System V calling convention between all functions.
;   - VEC(T) is { T *data; int len; int cap; }: data at +0, len at +8, cap at +12.
;   - The tables of names are arrays of pointers in .data that end with a null pointer;
;     their texts are in .rodata.

%include "layouts.inc"
%include "macros.inc"

default rel
bits 64

extern near_try, near_word, near_help, type_info, prelude
extern strcmp, strncmp, strlen

global near_syms, near_cases, near_members, near_builtin_methods, near_locals, member_help

%define KNOWN_ROWS  6                 ; kinds of value in near_known
%define KNOWN_ROW   64                ; bytes in a row: 8 pointers

section .rodata

str_print:       db "print", 0
str_write:       db "write", 0
str_len:         db "len", 0
str_abs:         db "abs", 0
str_parse_int:   db "parse_int", 0
str_parse_float: db "parse_float", 0
str_read_line:   db "read_line", 0

str_int:         db "int", 0
str_float:       db "float", 0
str_bool:        db "bool", 0
str_string:      db "string", 0
str_char:        db "char", 0
str_byte:        db "byte", 0
str_void:        db "void", 0
str_map:         db "map", 0
str_set:         db "set", 0
str_stream:      db "stream", 0
str_i8:          db "i8", 0
str_i16:         db "i16", 0
str_i32:         db "i32", 0
str_i64:         db "i64", 0
str_u8:          db "u8", 0
str_u16:         db "u16", 0
str_u32:         db "u32", 0
str_u64:         db "u64", 0
str_f32:         db "f32", 0
str_f64:         db "f64", 0

str_list:        db "list", 0
str_Atomic:      db "Atomic", 0
str_push:        db "push", 0
str_pop:         db "pop", 0
str_insert:      db "insert", 0
str_remove_at:   db "remove_at", 0
str_clear:       db "clear", 0
str_contains:    db "contains", 0
str_get:         db "get", 0
str_remove:      db "remove", 0
str_add:         db "add", 0
str_next:        db "next", 0

str_none:        db "none", 0
str_true:        db "true", 0
str_false:       db "false", 0
str_this:        db "this", 0

str_length:      db "length", 0
str_size:        db "size", 0
str_count:       db "count", 0

str_empty:       db 0
help_len:        db 10, "help: the number of elements is `len(...)`, as in `len(xs)`", 0
help_case:       db 10, "help: what a case carries is taken out with `case`, as in `case (shape) { | Circle(r) => ... }`", 0

section .data

; static const char *const funcs[]: the built-in functions
near_funcs:
    dq str_print, str_write, str_len, str_abs, str_parse_int, str_parse_float, str_read_line, 0

; static const char *const types[]: the built-in types
near_types:
    dq str_int, str_float, str_bool, str_string, str_char, str_byte, str_void, str_map, str_set, str_stream
    dq str_i8, str_i16, str_i32, str_i64, str_u8, str_u16, str_u32, str_u64, str_f32, str_f64, 0

; static const char *const known[][8]: a kind of value, then the methods the compiler
; knows itself, then null pointers up to 8
near_known:
    dq str_list, str_push, str_pop, str_insert, str_remove_at, str_clear, str_contains, 0
    dq str_string, str_contains, 0, 0, 0, 0, 0, 0
    dq str_map, str_get, str_remove, str_clear, str_contains, 0, 0, 0
    dq str_set, str_add, str_remove, str_clear, str_contains, 0, 0, 0
    dq str_stream, str_next, 0, 0, 0, 0, 0, 0
    dq str_Atomic, str_get, str_add, str_set, 0, 0, 0, 0

section .text

; void near_syms(Module *m, int kinds, bool own)     rdi = m, esi = kinds, dl = own
;   Every name visible in module m of the kinds wanted (bit 0 functions, bit 1 types,
;   bit 2 globals, bit 3 modules), and the built-in ones. With own, only what the
;   module offers to the files that import it.
;   rbx = m, r12d = kinds, r13d = own, r14 = s (Sym *) or place in a table of names,
;   r15d = symbols left in the scope
%define NS_pass  -48                  ; int pass: 0 the module, 1 the prelude
near_syms:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 24
    mov rbx, rdi
    mov r12d, esi
    movzx r13d, dl
    mov dword [rbp+NS_pass], 0
.pass:
    mov rax, rbx                      ; mm = pass == 0 ? m : prelude
    cmp dword [rbp+NS_pass], 0
    je .have_module
    mov rax, [prelude]
.have_module:
    test rax, rax
    je .next_pass
    cmp dword [rbp+NS_pass], 1        ; the prelude: not with own, not for the prelude itself
    jne .scan
    test r13d, r13d
    jne .next_pass
    cmp rbx, [prelude]
    je .next_pass
.scan:
    mov rax, [rax+Module.scope]       ; sc = mm->scope
    mov r14, [rax+ModScope.syms]
    mov r15d, [rax+ModScope.syms+8]
.sym:
    test r15d, r15d
    jle .next_pass
    mov ecx, [r14+Sym.kind]           ; (kinds >> s->kind) & 1
    mov eax, r12d
    sar eax, cl
    test al, 1
    je .sym_step
    test r13d, r13d                   ; own or the prelude: only what is public and its own
    jne .public
    cmp dword [rbp+NS_pass], 1
    jne .offer
.public:
    cmp byte [r14+Sym.is_private], 0
    jne .sym_step
    cmp byte [r14+Sym.imported], 0
    jne .sym_step
.offer:
    mov rdi, [r14+Sym.name]
    call near_try
.sym_step:
    add r14, Sym_size
    dec r15d
    jmp .sym
.next_pass:
    mov eax, [rbp+NS_pass]
    inc eax
    mov [rbp+NS_pass], eax
    cmp eax, 2
    jl .pass
    test r13d, r13d
    jne .out
    test r12d, 1                      ; the built-in functions
    je .types
    lea r14, [near_funcs]
.func:
    mov rdi, [r14]
    test rdi, rdi
    je .types
    call near_try
    add r14, 8
    jmp .func
.types:
    test r12d, 2                      ; the built-in types
    je .out
    lea r14, [near_types]
.type:
    mov rdi, [r14]
    test rdi, rdi
    je .out
    call near_try
    add r14, 8
    jmp .type
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; void near_cases(Module *m)                         rdi = m
;   The cases of every enum visible in module m.
;   rbx = m, r12d = pass (0 the module, 1 the prelude), r13 = s (Sym *),
;   r14d = symbols left in the scope, r15 = place in s->type->cases
%define NC_left  -48                  ; int: cases left in the enum
near_cases:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 24
    mov rbx, rdi
    xor r12d, r12d
.pass:
    mov rax, rbx                      ; mm = pass == 0 ? m : prelude
    test r12d, r12d
    je .have_module
    mov rax, [prelude]
.have_module:
    test rax, rax
    je .next_pass
    cmp r12d, 1
    jne .scan
    cmp rbx, [prelude]
    je .next_pass
.scan:
    mov rax, [rax+Module.scope]       ; sc = mm->scope
    mov r13, [rax+ModScope.syms]
    mov r14d, [rax+ModScope.syms+8]
.sym:
    test r14d, r14d
    jle .next_pass
    cmp dword [r13+Sym.kind], SYM_TYPE
    jne .sym_step
    mov rax, [r13+Sym.type]
    cmp dword [rax+TypeDecl.kind], D_ENUM
    jne .sym_step
    cmp r12d, 1                       ; of the prelude only the public ones
    jne .cases
    cmp byte [r13+Sym.is_private], 0
    jne .sym_step
.cases:
    mov r15, [rax+TypeDecl.cases]
    mov eax, [rax+TypeDecl.ncases]
    mov [rbp+NC_left], eax
.case:
    cmp dword [rbp+NC_left], 0
    jle .sym_step
    mov rdi, [r15+CaseDecl.name]
    call near_try
    add r15, CaseDecl_size
    dec dword [rbp+NC_left]
    jmp .case
.sym_step:
    add r13, Sym_size
    dec r14d
    jmp .sym
.next_pass:
    inc r12d
    cmp r12d, 2
    jl .pass
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; void near_members(Type *t, int what)               rdi = t, esi = what
;   The fields (what & 1) and methods (what & 2) of a struct, class or interface.
;   rbx = ti = type_info(t), r12d = what, r13 = place in the fields or methods,
;   r14d = how many are left
near_members:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov r12d, esi
    mov eax, [rdi+Type.kind]
    cmp eax, TY_STRUCT
    je .nominal
    cmp eax, TY_CLASS
    je .nominal
    cmp eax, TY_INTERFACE
    jne .out
.nominal:
    call type_info                    ; rdi = t still
    mov rbx, rax
    test r12d, 1
    je .methods
    mov r13, [rbx+TypeInfo.fields]
    mov r14d, [rbx+TypeInfo.nfields]
.field:
    test r14d, r14d
    jle .methods
    mov rdi, [r13+Field.name]
    call near_try
    add r13, Field_size
    dec r14d
    jmp .field
.methods:
    test r12d, 2
    je .out
    mov r13, [rbx+TypeInfo.methods]
    mov r14d, [rbx+TypeInfo.nmethods]
.method:
    test r14d, r14d
    jle .out
    mov rdi, [r13+Method.name]
    call near_try
    add r13, Method_size
    dec r14d
    jmp .method
.out:
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; void near_builtin_methods(const char *kind)        rdi = kind
;   The methods of a built-in kind of value ("list", "string", "map", "set", ...): the
;   ones the compiler knows itself (near_known), and the prelude's functions named
;   `kind_...`.
;   rbx = kind, r12 = row of near_known, then n = strlen(kind), r13 = place in the row,
;   then s (Sym *), r14d = rows left, then symbols left, r15 = s->name
near_builtin_methods:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    lea r12, [near_known]
    mov r14d, KNOWN_ROWS
.row:
    mov rdi, [r12]                    ; strcmp(known[r][0], kind) == 0
    mov rsi, rbx
    ccall strcmp
    test eax, eax
    jne .row_step
    lea r13, [r12+8]
.known:
    mov rdi, [r13]
    test rdi, rdi
    je .row_step
    call near_try
    add r13, 8
    jmp .known
.row_step:
    add r12, KNOWN_ROW
    dec r14d
    jne .row
    cmp qword [prelude], 0
    je .out
    mov rdi, rbx                      ; n = strlen(kind)
    ccall strlen
    mov r12, rax
    mov rax, [prelude]                ; sc = prelude->scope
    mov rax, [rax+Module.scope]
    mov r13, [rax+ModScope.syms]
    mov r14d, [rax+ModScope.syms+8]
.sym:
    test r14d, r14d
    jle .out
    cmp dword [r13+Sym.kind], SYM_FUNC
    jne .sym_step
    cmp byte [r13+Sym.is_private], 0
    jne .sym_step
    mov r15, [r13+Sym.name]
    mov rdi, r15                      ; strncmp(s->name, kind, n) == 0
    mov rsi, rbx
    mov rdx, r12
    ccall strncmp
    test eax, eax
    jne .sym_step
    cmp byte [r15+r12], '_'           ; s->name[n] == '_'
    jne .sym_step
    lea rdi, [r15+r12+1]
    call near_try
.sym_step:
    add r13, Sym_size
    dec r14d
    jmp .sym
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; void near_locals(FnCtx *ctx)                       rdi = ctx
;   Every variable visible here, the fields and methods of the type being written, and
;   the values that are reserved words: what a name in an expression could have been.
;   rbx = c (FnCtx *), r12 = s (Scope *), r13d = i, r14d = in_type
near_locals:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    xor r14d, r14d
.ctx:
    test rbx, rbx
    je .words
    mov r12, [rbx+FnCtx.scope]
.scope:
    test r12, r12
    je .scopes_done
    xor r13d, r13d
.var:
    cmp r13d, [r12+Scope.vars+8]
    jge .scope_step
    mov rax, [r12+Scope.vars]         ; s->vars.data[i]->name
    mov rax, [rax+r13*8]
    mov rdi, [rax+CVar.name]
    call near_try
    inc r13d
    jmp .var
.scope_step:
    mov r12, [r12+Scope.parent]
    jmp .scope
.scopes_done:
    mov rdi, [rbx+FnCtx.this_type]
    test rdi, rdi
    je .ctx_step
    mov esi, 3
    call near_members
    mov r14d, 1
.ctx_step:
    mov rbx, [rbx+FnCtx.outer]
    jmp .ctx
.words:
    lea rdi, [str_none]
    call near_word
    lea rdi, [str_true]
    call near_word
    lea rdi, [str_false]
    call near_word
    test r14d, r14d
    je .out
    lea rdi, [str_this]
    call near_word
.out:
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; const char *member_help(Type *t, const char *name)         rdi = t, rsi = name
;   The extra line for a field or method that does not exist: `len(...)` when the name
;   is another language's word for the length of a list, string, map or set, and
;   otherwise the closest of the names offered since near_start. Ends the search.
;   rbx = t, r12 = name, r13 = near = near_help()
member_help:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    call near_help
    mov r13, rax
    mov eax, [rbx+Type.kind]
    cmp eax, TY_LIST
    je .counted
    cmp eax, TY_EMPTY_LIST
    je .counted
    cmp eax, TY_STRING
    je .counted
    cmp eax, TY_MAP
    je .counted
    cmp eax, TY_SET
    jne .not_len
.counted:
    mov rdi, r12
    lea rsi, [str_length]
    ccall strcmp
    test eax, eax
    je .len
    mov rdi, r12
    lea rsi, [str_size]
    ccall strcmp
    test eax, eax
    je .len
    mov rdi, r12
    lea rsi, [str_count]
    ccall strcmp
    test eax, eax
    je .len
    mov rdi, r12
    lea rsi, [str_len]
    ccall strcmp
    test eax, eax
    jne .not_len
.len:
    lea rax, [help_len]
    jmp .out
.not_len:
    mov rax, r13
    cmp dword [rbx+Type.kind], TY_ENUM
    jne .out
    lea rax, [help_case]
.out:
    pop r13
    pop r12
    pop rbx
    ret

section .note.GNU-stack noexec
