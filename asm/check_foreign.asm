; check_foreign.asm: foreign code (replaces src/check_foreign.c; declarations in
; src/check.h): C and C++ imports become ordinary types and functions of the importing
; module, each foreign function gets a small wrapper whose body is the call itself, and
; the helpers for values that live in Python.
;
; Notation: "rbx = m" in a comment means that register holds that C variable. Every
; function with a frame uses the layout described in check_decl_macros.inc (FRAME).
; Local helpers (the ones that are `static` in the C file, and vec_slot / declare_with)
; are not global.

%include "layouts.inc"
%include "macros.inc"
%include "check_decl_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xfmt, intern, sb_putc, sb_puts, sb_str, error_at
extern type_is_number, type_str, type_opt, type_list, type_map, tok_name
extern t_error, t_void, t_bool, t_int, t_char, t_string
extern ce_new, ce_intr, check_expr, coerce, lookup_local, mod_lookup, emit, cs_expr
extern strlen, strcmp, strtol

global program_uses_python, program_uses_weak, opt_leak_check, t_py
global foreign_imports, foreign_cpp_source
global register_foreign, check_foreign_signature, py_convertible, py_from, py_coerce
global py_attr, py_call, py_binary, py_assign, py_starts_in

; FnCtx (check.h) is not in layouts.inc: it holds VEC members. Its first fields:
%define FnCtx_outer     0           ; struct FnCtx *outer
%define FnCtx_fn        8           ; Func *fn
%define FnCtx_mod       16          ; Module *mod

section .rodata
str_py:             db "Py", 0
str_py_import:      db "__py_import", 0
str_foreign:        db "__foreign", 0
str_self:           db "self_", 0
str_key_fmt:        db "%s.%s", 0
str_only_cpp:       db "only a C++ import can declare methods", 0
str_lang_c:         db "C", 0
str_lang_cpp:       db "C++", 0
str_ref_word:       db "`ref` ", 0
str_empty:          db 0
str_bad_param:      db "a %s%s parameter cannot be handed to %s", 10, "note: numbers, `bool`, `string`, lists of numbers and the import's own types can", 0
str_bad_ret:        db "a foreign function cannot give back a `%s` from %s", 10, "note: numbers, `bool`, `string` and the import's own types can", 0
str_dollar_digit:   db "in the foreign expression, `$` must be followed by a parameter's number", 0
str_dollar_range:   db "the foreign expression uses `$%d`, but the parameters are numbered %d to %d", 0
str_py_arg:         db "a `%s` cannot be handed to Python", 10, "note: numbers, `bool`, text, lists, maps, tuples and `none` can", 0
str_py_ref:         db "`ref` cannot be used when calling Python", 0
str_py_between:     db "`%s` cannot be used between a `%s` and a `%s`", 0
str_py_binop:       db "`%s` cannot be used on Python values", 10, "help: convert them first, as in `int(x)`", 0
str_py_full:        db "write this out in full for a Python value: `x[k] = x[k] + ...`", 0
str_py_into:        db "cannot assign into this", 0

section .data
; The operators that work on Python values: token, operator, 1 if it is a comparison.
py_ops:
    dd T_PLUS, OP_ADD, 0
    dd T_MINUS, OP_SUB, 0
    dd T_STAR, OP_MUL, 0
    dd T_SLASH, OP_DIV, 0
    dd T_PERCENT, OP_MOD, 0
    dd T_EQ, OP_EQ, 1
    dd T_NE, OP_NE, 1
    dd T_LT, OP_LT, 1
    dd T_LE, OP_LE, 1
    dd T_GT, OP_GT, 1
    dd T_GE, OP_GE, 1
    dd -1, -1, 0                      ; end of the table

section .bss
align 8
t_py:               resq 1
foreign_imports:    resq 2              ; ImportList: data, len, cap
foreign_cpp_source: resq 1
program_uses_python: resb 1
program_uses_weak:  resb 1
opt_leak_check:     resb 1

section .text

; ---------------------------------------------------------------------------
; static void *vec_slot(void *vec, size_t esize)
;   rdi = a VEC {data, len, cap}, rsi = size of one element.
;   Makes room for one more element the way vec_push does (capacity 8, then doubling,
;   grown with xgrow), counts it, and returns the address of the new slot.
;   rbx = vec, r12 = esize, r13d = the new capacity
; ---------------------------------------------------------------------------
vec_slot:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx+Vec_len]
    cmp eax, [rbx+Vec_cap]
    jne .room
    mov r13d, [rbx+Vec_cap]           ; ncap = cap ? cap * 2 : 8
    add r13d, r13d
    jne .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx+Vec_data]
    movsxd rsi, dword [rbx+Vec_cap]
    imul rsi, r12                     ; the old size in bytes
    movsxd rdx, r13d
    imul rdx, r12                     ; the new size in bytes
    call xgrow
    mov [rbx+Vec_data], rax
    mov [rbx+Vec_cap], r13d
.room:
    movsxd rax, dword [rbx+Vec_len]
    imul rax, r12
    add rax, [rbx+Vec_data]
    inc dword [rbx+Vec_len]
    pop r13
    pop r12
    pop rbx
    ret

; static void vec_push8(void *vec, void *x)    rdi = a VEC of 8-byte elements, rsi = x
vec_push8:
    push rbx
    push r12
    sub rsp, 8
    mov r12, rsi
    mov esi, 8
    call vec_slot
    mov [rax], r12
    add rsp, 8
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static Expr *mk_e(EKind k, Loc loc)      edi = k, rsi:edx = loc
;   A fresh zeroed expression of that kind at that place.
; ---------------------------------------------------------------------------
mk_e:
    push rbx
    push r12
    push r13
    mov ebx, edi
    mov r12, rsi
    mov r13d, edx
    mov edi, Expr_size
    call xalloc
    mov [rax+Expr.kind], ebx
    mov [rax+Expr.loc], r12
    mov [rax+Expr.loc+8], r13d
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static Stmt *mk_s(SKind k, Loc loc)      edi = k, rsi:edx = loc
; ---------------------------------------------------------------------------
mk_s:
    push rbx
    push r12
    push r13
    mov ebx, edi
    mov r12, rsi
    mov r13d, edx
    mov edi, Stmt_size
    call xalloc
    mov [rax+Stmt.kind], ebx
    mov [rax+Stmt.loc], r12
    mov [rax+Stmt.loc+8], r13d
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static Expr *call_named(const char *fn, Loc loc, int n)
;   rdi = fn, rsi:edx = loc, ecx = n.
;   A call expression `fn(...)` with room for n arguments (and their `ref` flags).
;   rbx = fn, r12:r13d = loc, r14d = n, r15 = the call
; ---------------------------------------------------------------------------
call_named:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov r14d, ecx
    mov edi, E_CALL
    mov rsi, r12
    mov edx, r13d
    call mk_e
    mov r15, rax
    mov edi, E_IDENT
    mov rsi, r12
    mov edx, r13d
    call mk_e
    mov [r15+Expr.a], rax
    mov rdi, rbx
    call intern
    mov rcx, [r15+Expr.a]
    mov [rcx+Expr.name], rax
    mov [r15+Expr.nitems], r14d
    movsxd rdi, r14d
    lea rdi, [rdi*8+8]                ; sizeof(Expr *) * (n + 1)
    call xalloc
    mov [r15+Expr.items], rax
    movsxd rdi, r14d
    inc rdi                           ; sizeof(bool) * (n + 1)
    call xalloc
    mov [r15+Expr.refs], rax
    mov rax, r15
    UNFRAME

; ---------------------------------------------------------------------------
; static void declare_with(void (*declare)(Module *, Sym, Loc), Module *m, const Sym *s, Loc loc)
;   rdi = declare, rsi = m, rdx = s, rcx:r8d = loc.
;   Calls the callback register_foreign was given. By the C convention a Sym (56 bytes)
;   is passed by value on the stack, so it is copied there first.
; ---------------------------------------------------------------------------
declare_with:
    push rbp
    mov rbp, rsp
    push rbx
    sub rsp, 72                       ; the copy of the Sym, at [rsp], 16-aligned
    mov rbx, rdi
    mov r10, rsi
    mov r9d, r8d
    mov rax, rcx
    mov rsi, rdx
    mov rdi, rsp
    mov ecx, Sym_size / 8
    rep movsq
    mov rdi, r10
    mov rsi, rax
    mov edx, r9d
    call rbx
    add rsp, 72
    pop rbx
    pop rbp
    ret

; ---------------------------------------------------------------------------
; void register_foreign(Module *m, void (*declare)(Module *, Sym, Loc))
;   rdi = m, rsi = declare.
;   Called while a module's names are being collected. For each foreign import: a Python
;   import becomes a fixed private global of type Py holding the module; a C or C++
;   import gives its types as declarations (D_FOREIGN) and its functions as wrappers whose
;   body is `return __foreign(p1, ..., pn);` (a method gets its object as a first
;   parameter `self_`). Each is declared in the scope through `declare`. The wrapper
;   functions are appended to the module's functions, the Python globals put in front of
;   its globals.
;   rbx = m, r12 = declare, r13d = i, r14 = im, r15d = k
;   locals: funcs and globals (VECs), path (SB), sym (a Sym being built), t1 (the
;   global / type / function being made), key, c (the call), np (new parameters)
; ---------------------------------------------------------------------------
rf_funcs    equ -64                   ; VEC(FuncDecl *)
rf_globs    equ -80                   ; VEC(GlobalDecl *)
rf_path     equ -104                  ; SB path
rf_sym      equ -160                  ; Sym (56 bytes: -160 .. -105)
rf_t1       equ -168
rf_key      equ -176
rf_c        equ -184
rf_np       equ -192

register_foreign:
    FRAME 160
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rbp+rf_funcs], rax           ; VEC(FuncDecl *) funcs = {0}
    mov [rbp+rf_funcs+8], rax
    mov [rbp+rf_globs], rax           ; VEC(GlobalDecl *) globals = {0}
    mov [rbp+rf_globs+8], rax
    xor r13d, r13d
.imports:
    cmp r13d, [rbx+Module.nimports]
    jge .merge
    movsxd rax, r13d
    imul rax, rax, ImportDecl_size
    add rax, [rbx+Module.imports]
    mov r14, rax                      ; im
    inc r13d                          ; (the loop counter moves on here: every `continue` is a jump to .imports)
    cmp dword [r14+ImportDecl.foreign], 0
    je .imports
    lea rdi, [foreign_imports]
    mov rsi, r14
    call vec_push8
    cmp dword [r14+ImportDecl.foreign], FOREIGN_PYTHON
    jne .types

    ; `import python numpy as np;` is a fixed global `np` holding the module
    mov byte [program_uses_python], 1
    mov edi, GlobalDecl_size
    call xalloc
    mov [rbp+rf_t1], rax              ; g
    mov rcx, [r14+ImportDecl.alias]
    mov [rax+GlobalDecl.name], rcx
    mov rcx, [r14+ImportDecl.loc]
    mov [rax+GlobalDecl.loc], rcx
    mov ecx, [r14+ImportDecl.loc+8]
    mov [rax+GlobalDecl.loc+8], ecx
    mov byte [rax+GlobalDecl.is_fixed], 1
    mov byte [rax+GlobalDecl.is_private], 1
    mov [rax+GlobalDecl.module], rbx
    mov edi, TypeExpr_size            ; g->type = the type expression `Py`
    call xalloc
    mov [rbp+rf_np], rax              ; te
    mov dword [rax+TypeExpr.kind], TE_NAME
    mov rcx, [r14+ImportDecl.loc]
    mov [rax+TypeExpr.loc], rcx
    mov ecx, [r14+ImportDecl.loc+8]
    mov [rax+TypeExpr.loc+8], ecx
    lea rdi, [str_py]
    call intern
    mov rcx, [rbp+rf_np]
    mov [rcx+TypeExpr.name], rax
    mov rax, [rbp+rf_t1]
    mov [rax+GlobalDecl.type], rcx
    xor eax, eax                      ; SB path = {0}
    mov [rbp+rf_path], rax
    mov [rbp+rf_path+8], rax
    mov [rbp+rf_path+16], rax
    xor r15d, r15d
.path_loop:                           ; path = the import's path joined with '.'
    cmp r15d, [r14+ImportDecl.npath]
    jge .path_done
    test r15d, r15d
    je .path_first
    lea rdi, [rbp+rf_path]
    mov esi, '.'
    call sb_putc
.path_first:
    mov rax, [r14+ImportDecl.path]
    mov rsi, [rax+r15*8]
    lea rdi, [rbp+rf_path]
    call sb_puts
    inc r15d
    jmp .path_loop
.path_done:
    lea rdi, [str_py_import]          ; c = __py_import("<path>")
    mov rsi, [r14+ImportDecl.loc]
    mov edx, [r14+ImportDecl.loc+8]
    mov ecx, 1
    call call_named
    mov [rbp+rf_c], rax
    mov edi, E_STR
    mov rsi, [r14+ImportDecl.loc]
    mov edx, [r14+ImportDecl.loc+8]
    call mk_e
    mov [rbp+rf_key], rax             ; s
    mov dword [rax+Expr.nparts], 1
    mov edi, StrPart_size
    call xalloc
    mov rcx, [rbp+rf_key]
    mov [rcx+Expr.parts], rax
    mov [rbp+rf_np], rax
    lea rdi, [rbp+rf_path]
    call sb_str
    mov rdi, rax
    call intern
    mov rcx, [rbp+rf_np]
    mov [rcx+StrPart.text], rax
    mov eax, [rbp+rf_path+SB.len]
    mov [rcx+StrPart.len], eax
    mov rax, [rbp+rf_c]
    mov rax, [rax+Expr.items]
    mov rcx, [rbp+rf_key]
    mov [rax], rcx                    ; c->items[0] = s
    mov rax, [rbp+rf_t1]
    mov rcx, [rbp+rf_c]
    mov [rax+GlobalDecl.init], rcx    ; g->init = c
    lea rdi, [rbp+rf_globs]
    mov rsi, rax
    call vec_push8
    jmp .imports

.types:                               ; the C or C++ import's own types
    xor r15d, r15d
.type_loop:
    cmp r15d, [r14+ImportDecl.nftypes]
    jge .funcs
    movsxd rax, r15d
    imul rax, rax, ForeignType_size
    add rax, [r14+ImportDecl.ftypes]
    mov [rbp+rf_key], rax             ; ft
    mov edi, TypeDecl_size
    call xalloc
    mov [rbp+rf_t1], rax              ; d
    mov rcx, [rbp+rf_key]
    mov dword [rax+TypeDecl.kind], D_FOREIGN
    mov rdx, [rcx+ForeignType.name]
    mov [rax+TypeDecl.name], rdx
    mov rdx, [rcx+ForeignType.loc]
    mov [rax+TypeDecl.loc], rdx
    mov edx, [rcx+ForeignType.loc+8]
    mov [rax+TypeDecl.loc+8], edx
    mov [rax+TypeDecl.module], rbx
    mov edx, [r14+ImportDecl.foreign]
    mov [rax+TypeDecl.foreign], edx
    mov rdx, [rcx+ForeignType.raw]
    mov [rax+TypeDecl.foreign_raw], rdx
    mov [rax+TypeDecl.import], r14
    mov [rcx+ForeignType.type], rax   ; ft->type = d
    CLEAR_SYM rbp+rf_sym              ; Sym s = { d->name, SYM_TYPE, NULL, d, NULL, m, false, false }
    mov rax, [rbp+rf_t1]
    mov rdx, [rax+TypeDecl.name]
    mov [rbp+rf_sym+Sym.name], rdx
    mov dword [rbp+rf_sym+Sym.kind], SYM_TYPE
    mov [rbp+rf_sym+Sym.type], rax
    mov [rbp+rf_sym+Sym.module], rbx
    mov rdi, r12                      ; declare(m, s, d->loc)
    mov rsi, rbx
    lea rdx, [rbp+rf_sym]
    mov rcx, [rax+TypeDecl.loc]
    mov r8d, [rax+TypeDecl.loc+8]
    call declare_with
    inc r15d
    jmp .type_loop

.funcs:                               ; the import's functions, each with a wrapper body
    xor r15d, r15d
.func_loop:
    cmp r15d, [r14+ImportDecl.nffuncs]
    jge .imports
    mov rax, [r14+ImportDecl.ffuncs]
    mov rax, [rax+r15*8]              ; f
    inc r15d
    mov [rbp+rf_t1], rax
    mov [rax+FuncDecl.import], r14
    mov [rax+FuncDecl.module], rbx
    mov rcx, [rax+FuncDecl.name]
    mov [rbp+rf_key], rcx             ; key = f->name
    cmp qword [rax+FuncDecl.recv_type], 0
    je .wrapper
    cmp dword [r14+ImportDecl.foreign], FOREIGN_CPP
    je .method
    LOADLOC rax, FuncDecl.loc
    ERRFMT str_only_cpp
    jmp .func_loop
.method:                              ; the object the method is called on is the wrapper's first parameter
    movsxd rdi, dword [rax+FuncDecl.nparams]
    inc rdi
    imul rdi, rdi, Param_size
    call xalloc
    mov [rbp+rf_np], rax
    mov rcx, [rbp+rf_t1]
    lea rdi, [rax+Param_size]         ; memcpy(np + 1, f->params, sizeof(Param) * nparams)
    mov rsi, [rcx+FuncDecl.params]
    movsxd rcx, dword [rcx+FuncDecl.nparams]
    imul rcx, rcx, Param_size
    rep movsb
    lea rdi, [str_self]
    call intern                       ; np[0].name = intern("self_")
    mov rcx, [rbp+rf_np]
    mov [rcx+Param.name], rax
    mov rdx, [rbp+rf_t1]
    mov rax, [rdx+FuncDecl.loc]
    mov [rcx+Param.loc], rax
    mov eax, [rdx+FuncDecl.loc+8]
    mov [rcx+Param.loc+8], eax
    mov edi, TypeExpr_size            ; np[0].type = the type expression naming the receiver type
    call xalloc
    mov rdx, [rbp+rf_t1]
    mov dword [rax+TypeExpr.kind], TE_NAME
    mov rcx, [rdx+FuncDecl.loc]
    mov [rax+TypeExpr.loc], rcx
    mov ecx, [rdx+FuncDecl.loc+8]
    mov [rax+TypeExpr.loc+8], ecx
    mov rcx, [rdx+FuncDecl.recv_type]
    mov [rax+TypeExpr.name], rcx
    mov rcx, [rbp+rf_np]
    mov [rcx+Param.type], rax
    mov [rdx+FuncDecl.params], rcx    ; f->params = np
    inc dword [rdx+FuncDecl.nparams]
    lea rdi, [str_key_fmt]            ; key = intern(xfmt("%s.%s", f->recv_type, f->name))
    mov rsi, [rdx+FuncDecl.recv_type]
    mov rdx, [rdx+FuncDecl.name]
    xor eax, eax
    call xfmt
    mov rdi, rax
    call intern
    mov [rbp+rf_key], rax
.wrapper:                             ; body: return __foreign(p1, ..., pn);
    mov rax, [rbp+rf_t1]
    lea rdi, [str_foreign]
    mov rsi, [rax+FuncDecl.loc]
    mov edx, [rax+FuncDecl.loc+8]
    mov ecx, [rax+FuncDecl.nparams]
    call call_named
    mov [rbp+rf_c], rax
    mov qword [rbp+rf_np], 0          ; q
.arg_loop:
    mov rax, [rbp+rf_t1]
    mov rcx, [rbp+rf_np]
    cmp ecx, [rax+FuncDecl.nparams]
    jge .args_done
    mov edi, E_IDENT
    mov rsi, [rax+FuncDecl.loc]
    mov edx, [rax+FuncDecl.loc+8]
    call mk_e
    mov rcx, [rbp+rf_c]
    mov rcx, [rcx+Expr.items]
    mov rdx, [rbp+rf_np]
    mov [rcx+rdx*8], rax              ; c->items[q] = an identifier ...
    mov rcx, [rbp+rf_t1]
    mov rcx, [rcx+FuncDecl.params]
    imul rdx, rdx, Param_size
    mov rcx, [rcx+rdx+Param.name]
    mov [rax+Expr.name], rcx          ; ... naming the q-th parameter
    inc qword [rbp+rf_np]
    jmp .arg_loop
.args_done:
    mov rax, [rbp+rf_t1]
    mov rcx, [rax+FuncDecl.ret]       ; is_void = f->ret->kind == TE_NAME && f->ret->tok == K_VOID
    mov edi, S_RETURN
    cmp dword [rcx+TypeExpr.kind], TE_NAME
    jne .make_stmt
    cmp dword [rcx+TypeExpr.tok], K_VOID
    jne .make_stmt
    mov edi, S_EXPR
.make_stmt:
    mov rsi, [rax+FuncDecl.loc]
    mov edx, [rax+FuncDecl.loc+8]
    call mk_s
    mov rcx, [rbp+rf_c]
    mov [rax+Stmt.expr], rcx          ; st->expr = c
    mov [rbp+rf_np], rax              ; st
    mov rax, [rbp+rf_t1]
    mov edi, S_BLOCK
    mov rsi, [rax+FuncDecl.loc]
    mov edx, [rax+FuncDecl.loc+8]
    call mk_s
    mov [rbp+rf_c], rax               ; b
    mov dword [rax+Stmt.nstmts], 1
    mov edi, 8
    call xalloc
    mov rcx, [rbp+rf_np]
    mov [rax], rcx                    ; b->stmts[0] = st
    mov rdx, [rbp+rf_c]
    mov [rdx+Stmt.stmts], rax
    mov rax, [rbp+rf_t1]
    mov rcx, [rax+FuncDecl.loc]
    mov [rdx+Stmt.end_loc], rcx       ; b->end_loc = f->loc
    mov ecx, [rax+FuncDecl.loc+8]
    mov [rdx+Stmt.end_loc+8], ecx
    mov [rax+FuncDecl.body], rdx      ; f->body = b
    mov byte [rax+FuncDecl.is_sig], 0
    mov rcx, [rax+FuncDecl.loc]
    mov [rax+FuncDecl.end_loc], rcx   ; f->end_loc = f->loc
    mov ecx, [rax+FuncDecl.loc+8]
    mov [rax+FuncDecl.end_loc+8], ecx
    CLEAR_SYM rbp+rf_sym              ; Sym s = { key, SYM_FUNC, f, NULL, NULL, m, false, false }
    mov rax, [rbp+rf_key]
    mov [rbp+rf_sym+Sym.name], rax
    mov dword [rbp+rf_sym+Sym.kind], SYM_FUNC
    mov rax, [rbp+rf_t1]
    mov [rbp+rf_sym+Sym.func], rax
    mov [rbp+rf_sym+Sym.module], rbx
    mov rdi, r12                      ; declare(m, s, f->loc)
    mov rsi, rbx
    lea rdx, [rbp+rf_sym]
    mov rcx, [rax+FuncDecl.loc]
    mov r8d, [rax+FuncDecl.loc+8]
    call declare_with
    lea rdi, [rbp+rf_funcs]
    mov rsi, [rbp+rf_t1]
    call vec_push8
    jmp .func_loop

.merge:
    cmp dword [rbp+rf_funcs+Vec_len], 0
    je .globals
    mov eax, [rbx+Module.nfuncs]      ; m->funcs = the old functions, then the wrappers
    add eax, [rbp+rf_funcs+Vec_len]
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov rdx, rax
    mov rdi, rax
    mov rsi, [rbx+Module.funcs]
    movsxd rcx, dword [rbx+Module.nfuncs]
    shl rcx, 3
    rep movsb
    mov rsi, [rbp+rf_funcs]
    movsxd rcx, dword [rbp+rf_funcs+Vec_len]
    shl rcx, 3
    rep movsb
    mov [rbx+Module.funcs], rdx
    mov eax, [rbp+rf_funcs+Vec_len]
    add [rbx+Module.nfuncs], eax
.globals:
    cmp dword [rbp+rf_globs+Vec_len], 0
    je .out
    mov eax, [rbx+Module.nglobals]    ; m->globals = the Python globals, then the old ones
    add eax, [rbp+rf_globs+Vec_len]
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov rdx, rax
    mov rdi, rax
    mov rsi, [rbp+rf_globs]
    movsxd rcx, dword [rbp+rf_globs+Vec_len]
    shl rcx, 3
    rep movsb
    mov rsi, [rbx+Module.globals]
    movsxd rcx, dword [rbx+Module.nglobals]
    shl rcx, 3
    rep movsb
    mov [rbx+Module.globals], rdx
    mov eax, [rbp+rf_globs+Vec_len]
    add [rbx+Module.nglobals], eax
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; static bool is_c_scalar(Type *t)     rdi = t; a number, bool or char
; ---------------------------------------------------------------------------
is_c_scalar:
    push rbx
    mov rbx, rdi
    call type_is_number
    test al, al
    jne .yes
    cmp rbx, [t_bool]
    je .yes
    cmp rbx, [t_char]
    sete al
    pop rbx
    ret
.yes:
    mov eax, 1
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static bool crossable(Type *t, int lang, bool is_ref, bool is_ret)
;   rdi = t, esi = lang, edx = is_ref, ecx = is_ret.
;   Can a value of this type cross the boundary to C (or C++)?
;   rbx = t, r12d = lang, r13b = is_ref, r14b = is_ret
; ---------------------------------------------------------------------------
crossable:
    FRAME 0
    mov rbx, rdi
    mov r12d, esi
    mov r13d, edx
    mov r14d, ecx
    call is_c_scalar                  ; rdi = t
    test al, al
    je .not_scalar
    test r14b, r14b                   ; !is_ret || !is_ref
    je .yes
    test r13b, r13b
    sete al
    jmp .out
.not_scalar:
    mov eax, [rbx+Type.kind]
    cmp eax, TY_FOREIGN
    jne .not_foreign
    mov rax, [rbx+Type.decl]
    cmp [rax+TypeDecl.foreign], r12d
    sete al
    jmp .out
.not_foreign:
    cmp eax, TY_LIST
    jne .not_list
    mov rdi, [rbx+Type.elem]
    call type_is_number
    test al, al
    je .not_list
    cmp r12d, FOREIGN_CPP             ; C++ takes number lists (not by ref); C only takes them in, not back
    jne .list_c
    test r13b, r13b
    sete al
    jmp .out
.list_c:
    test r14b, r14b
    sete al
    jmp .out
.not_list:
    test r13b, r13b
    jne .no
    cmp rbx, [t_string]
    je .yes
    cmp r12d, FOREIGN_C
    jne .no
    cmp dword [rbx+Type.kind], TY_OPT
    jne .no
    mov rax, [rbx+Type.elem]
    cmp rax, [t_string]
    je .yes
    cmp dword [rax+Type.kind], TY_FOREIGN
    je .yes
.no:
    xor eax, eax
    jmp .out
.yes:
    mov eax, 1
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; void check_foreign_signature(Func *f)       rdi = f
;   Complains about parameters or a result that cannot cross to C or C++, and about a
;   `$n` in the foreign expression that does not name a parameter.
;   rbx = f, r12 = its declaration, r13 = the language name, r14d = i, r15 = p / c
;   locals: first, last, n
; ---------------------------------------------------------------------------
cs_first    equ -48
cs_last     equ -56
cs_n        equ -64

check_foreign_signature:
    FRAME 24
    mov rbx, rdi
    mov r12, [rbx+Func.decl]
    lea r13, [str_lang_cpp]
    cmp dword [r12+FuncDecl.foreign], FOREIGN_C
    jne .have_lang
    lea r13, [str_lang_c]
.have_lang:
    xor r14d, r14d
.params:
    cmp r14d, [rbx+Func.nparams]
    jge .result
    mov rax, [rbx+Func.params]
    mov r15, [rax+r14*8]              ; p
    mov rdi, [r15+CVar.type]
    cmp dword [rdi+Type.kind], TY_ERROR
    je .next_param
    mov esi, [r12+FuncDecl.foreign]
    movzx edx, byte [r15+CVar.is_ref]
    xor ecx, ecx
    call crossable
    test al, al
    jne .next_param
    mov rdi, [r15+CVar.type]
    call type_str
    mov rcx, rax                      ; error_at(p->loc, fmt, "`ref` " or "", type_str(p->type), lang)
    lea rdx, [str_empty]
    lea rax, [str_ref_word]
    cmp byte [r15+CVar.is_ref], 0
    cmovne rdx, rax
    mov r9, r13
    mov r8, rcx
    mov rcx, rdx
    LOADLOC r15, CVar.loc
    lea rdx, [str_bad_param]
    xor eax, eax
    call error_at
.next_param:
    inc r14d
    jmp .params
.result:
    mov rax, [rbx+Func.ret]
    cmp rax, [t_void]
    je .template
    cmp dword [rax+Type.kind], TY_ERROR
    je .template
    mov rdi, rax
    mov esi, [r12+FuncDecl.foreign]
    xor edx, edx
    mov ecx, 1
    call crossable
    test al, al
    jne .template
    mov rdi, [rbx+Func.ret]
    call type_str
    mov rcx, rax
    mov r8, r13
    LOADLOC r12, FuncDecl.loc
    lea rdx, [str_bad_ret]
    xor eax, eax
    call error_at
.template:
    cmp qword [r12+FuncDecl.tmpl], 0
    je .out
    xor eax, eax                      ; first = recv_type ? 0 : 1; last = recv_type ? nparams - 1 : nparams
    cmp qword [r12+FuncDecl.recv_type], 0
    jne .have_first
    mov eax, 1
.have_first:
    mov [rbp+cs_first], rax
    mov eax, [rbx+Func.nparams]
    cmp qword [r12+FuncDecl.recv_type], 0
    je .have_last
    dec eax
.have_last:
    movsxd rax, eax
    mov [rbp+cs_last], rax
    mov r15, [r12+FuncDecl.tmpl]      ; c
.scan:
    movzx eax, byte [r15]
    test al, al
    je .out
    cmp al, '$'
    jne .scan_next
    movsx eax, byte [r15+1]           ; a `$` must be followed by a digit
    cmp eax, '0'
    jl .no_digit
    cmp eax, '9'
    jle .digit
.no_digit:
    LOADLOC r12, FuncDecl.loc
    ERRFMT str_dollar_digit
    jmp .out
.digit:
    lea rdi, [r15+1]
    xor esi, esi
    mov edx, 10
    ccall strtol
    mov [rbp+cs_n], rax
    cmp eax, [rbp+cs_first]
    jl .range
    cmp eax, [rbp+cs_last]
    jle .scan_next
.range:
    LOADLOC r12, FuncDecl.loc
    lea rdx, [str_dollar_range]
    mov ecx, [rbp+cs_n]
    mov r8d, [rbp+cs_first]
    mov r9d, [rbp+cs_last]
    xor eax, eax
    call error_at
    jmp .out
.scan_next:
    inc r15
    jmp .scan
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; Python values
; ---------------------------------------------------------------------------

; ---------------------------------------------------------------------------
; bool py_convertible(Type *t)         rdi = t
;   Can values of this type be copied to Python and back (tested on the way back)?
;   Py, bool, string, char, numbers, and lists, optionals, maps and tuples of those.
;   rbx = t, r12d = i
; ---------------------------------------------------------------------------
py_convertible:
    FRAME 0
    mov rbx, rdi
    mov eax, [rbx+Type.kind]
    cmp eax, TY_PY
    je .yes
    cmp eax, TY_BOOL
    je .yes
    cmp eax, TY_STRING
    je .yes
    cmp eax, TY_CHAR
    je .yes
    cmp eax, TY_LIST
    je .elem
    cmp eax, TY_OPT
    je .elem
    cmp eax, TY_MAP
    je .map
    cmp eax, TY_TUPLE
    je .tuple
    mov rdi, rbx
    call type_is_number
    jmp .out
.elem:
    mov rdi, [rbx+Type.elem]
    call py_convertible
    jmp .out
.map:
    mov rdi, [rbx+Type.elem]
    call py_convertible
    test al, al
    je .no
    mov rdi, [rbx+Type.val]
    call py_convertible
    jmp .out
.tuple:
    xor r12d, r12d
.tuple_loop:
    cmp r12d, [rbx+Type.nargs]
    jge .yes
    mov rax, [rbx+Type.args]
    mov rdi, [rax+r12*8]
    call py_convertible
    test al, al
    je .no
    inc r12d
    jmp .tuple_loop
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; CExpr *py_from(FnCtx *ctx, CExpr *e, Loc loc)      rdi = ctx, rsi = e, rdx:ecx = loc
;   A Python copy of a CSafe value; NULL if its type cannot cross. A Python value (or
;   an error) is returned as it is. `none`, `[]` and `{}` get a default type first.
;   rbx = ctx, r12 = e, r13:r14d = loc
; ---------------------------------------------------------------------------
py_from:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov rax, [r12+CExpr.type]
    mov ecx, [rax+Type.kind]
    cmp ecx, TY_PY
    je .return_e
    cmp ecx, TY_ERROR
    je .return_e
    cmp ecx, TY_NONE
    je .none
    cmp ecx, TY_EMPTY_LIST
    je .empty_list
    cmp ecx, TY_EMPTY_BRACES
    je .empty_braces
    jmp .check
.none:                                ; none: an int?
    mov rdi, [t_int]
    call type_opt
    jmp .coerce
.empty_list:                          ; []: an int[]
    mov rdi, [t_int]
    call type_list
    jmp .coerce
.empty_braces:                        ; {}: a map<int, int>
    mov rdi, [t_int]
    mov rsi, [t_int]
    call type_map
.coerce:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, rax
    mov rcx, r13
    mov r8d, r14d
    xor r9d, r9d
    call coerce
    mov r12, rax
.check:
    mov rax, [r12+CExpr.type]
    mov rdi, rax
    call py_convertible
    test al, al
    je .null
    mov edi, I_PY_FROM
    mov rsi, [t_py]
    mov rdx, r13
    mov ecx, r14d
    mov r8d, 1
    mov r9, r12
    xor eax, eax
    call ce_intr
    jmp .out
.null:
    xor eax, eax
    jmp .out
.return_e:
    mov rax, r12
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; CExpr *py_coerce(FnCtx *ctx, CExpr *e, Type *to)    rdi = ctx, rsi = e, rdx = to
;   To Python: a copy of the value. From Python to a convertible type: a tested
;   conversion. Anything else: NULL.   rbx = ctx, r12 = e, r13 = to
; ---------------------------------------------------------------------------
py_coerce:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp dword [r13+Type.kind], TY_PY
    jne .from_py
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r12+CExpr.loc]
    mov ecx, [r12+CExpr.loc+8]
    call py_from
    jmp .out
.from_py:
    mov rax, [r12+CExpr.type]
    cmp dword [rax+Type.kind], TY_PY
    jne .null
    mov rdi, r13
    call py_convertible
    test al, al
    je .null
    mov edi, I_PY_TO
    mov rsi, r13
    mov rdx, [r12+CExpr.loc]
    mov ecx, [r12+CExpr.loc+8]
    mov r8d, 1
    mov r9, r12
    xor eax, eax
    call ce_intr
    jmp .out
.null:
    xor eax, eax
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; static CExpr *py_arg(FnCtx *ctx, Expr *a)       rdi = ctx, rsi = a
;   An argument of a Python call: checked, then copied to Python. What cannot be copied
;   is an error, and the checked value is returned as it is.
;   rbx = ctx, r12 = a, r13 = the checked value
; ---------------------------------------------------------------------------
py_arg:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    mov rsi, r12
    xor edx, edx
    call check_expr
    mov r13, rax
    mov rax, [r13+CExpr.type]
    cmp dword [rax+Type.kind], TY_ERROR
    je .return_v
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [r12+Expr.loc]
    mov ecx, [r12+Expr.loc+8]
    call py_from
    test rax, rax
    jne .out
    mov rdi, [r13+CExpr.type]
    call type_str
    mov rcx, rax
    LOADLOC r12, Expr.loc
    lea rdx, [str_py_arg]
    xor eax, eax
    call error_at
.return_v:
    mov rax, r13
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; CExpr *py_attr(CExpr *base, const char *name, Loc loc)    rdi = base, rsi = name, rdx:ecx = loc
;   `base.name` on a Python value.   rbx = name, r12 = the new expression
; ---------------------------------------------------------------------------
py_attr:
    push rbx
    push r12
    push r13
    mov rbx, rsi
    mov r9, rdi                       ; ce_intr(I_PY_GETATTR, t_py, loc, 1, base)
    mov edi, I_PY_GETATTR
    mov rsi, [t_py]
    mov r8d, 1
    xor eax, eax
    call ce_intr
    mov r12, rax
    mov [r12+CExpr.sval], rbx
    mov rdi, rbx
    ccall strlen
    mov [r12+CExpr.slen], eax
    mov rax, r12
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; CExpr *py_call(FnCtx *ctx, CExpr *callee, Expr *call)    rdi = ctx, rsi = callee, rdx = call
;   A call of a Python value: every argument is copied to Python. The call is an error
;   when an argument is `ref` or cannot be copied.
;   rbx = ctx, r12 = call, r13 = the new expression c, r14b = bad, r15d = i
; ---------------------------------------------------------------------------
py_call:
    FRAME 0
    mov rbx, rdi
    mov r12, rdx
    mov r13, rsi                      ; (callee, until it is stored)
    mov edi, CE_INTR
    mov rsi, [t_py]
    mov rdx, [r12+Expr.loc]
    mov ecx, [r12+Expr.loc+8]
    call ce_new
    xchg r13, rax                     ; r13 = c, rax = callee
    mov dword [r13+CExpr.op], I_PY_CALL
    mov ecx, [r12+Expr.nitems]
    inc ecx
    mov [r13+CExpr.nargs], ecx
    movsxd rdi, ecx
    lea rdi, [rdi*8+8]                ; sizeof(CExpr *) * (nargs + 1)
    mov r15, rax
    call xalloc
    mov [r13+CExpr.args], rax
    mov [rax], r15                    ; c->args[0] = callee
    xor r14d, r14d                    ; bad = false
    xor r15d, r15d
.loop:
    cmp r15d, [r12+Expr.nitems]
    jge .done
    mov rax, [r12+Expr.refs]
    test rax, rax
    je .no_ref
    cmp byte [rax+r15], 0
    je .no_ref
    mov rax, [r12+Expr.items]
    mov rax, [rax+r15*8]
    LOADLOC rax, Expr.loc
    ERRFMT str_py_ref
    mov r14d, 1
.no_ref:
    mov rax, [r12+Expr.items]
    mov rsi, [rax+r15*8]
    mov rdi, rbx
    call py_arg
    mov rcx, [r13+CExpr.args]
    mov [rcx+r15*8+8], rax            ; c->args[i + 1]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_PY
    je .next
    mov r14d, 1
.next:
    inc r15d
    jmp .loop
.done:
    test r14b, r14b
    je .out
    mov rax, [t_error]
    mov [r13+CExpr.type], rax
.out:
    mov rax, r13
    UNFRAME

; ---------------------------------------------------------------------------
; CExpr *py_binary(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc)
;   rdi = ctx, esi = tok, rdx = l, rcx = r, r8:r9d = loc.
;   An arithmetic operator or comparison with Python values: both sides are copied to
;   Python. Other operators, or sides that cannot be copied, are errors.
;   rbx = ctx, r12d = tok, r13 = l, r14 = r, r15 = a;  locals: b, loc (2), op, cmp
; ---------------------------------------------------------------------------
pb_b        equ -48
pb_loc      equ -56                   ; loc: file, line
pb_col      equ -64                   ; loc: column
pb_op       equ -72
pb_cmp      equ -80

py_binary:
    FRAME 48
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov r14, rcx
    mov [rbp+pb_loc], r8
    mov [rbp+pb_col], r9
    mov rdi, rbx
    mov rsi, r13
    mov rdx, r8
    mov ecx, r9d
    call py_from
    mov r15, rax                      ; a
    mov rdi, rbx
    mov rsi, r14
    mov rdx, [rbp+pb_loc]
    mov ecx, [rbp+pb_col]
    call py_from
    mov [rbp+pb_b], rax
    test r15, r15
    je .between
    test rax, rax
    jne .have_both
.between:                             ; `%s` cannot be used between a `%s` and a `%s`
    mov edi, r12d
    call tok_name
    mov r12, rax
    mov rax, [r13+CExpr.type]
    mov rdi, rax
    call type_str
    mov r13, rax
    mov rax, [r14+CExpr.type]
    mov rdi, rax
    call type_str
    mov r9, rax
    mov rdi, [rbp+pb_loc]
    mov esi, [rbp+pb_col]
    lea rdx, [str_py_between]
    mov rcx, r12
    mov r8, r13
    xor eax, eax
    call error_at
    jmp .error_expr
.have_both:
    lea rax, [py_ops]
.find_op:                             ; which operator is it?
    mov ecx, [rax]
    cmp ecx, -1
    je .bad_op
    cmp ecx, r12d
    je .op_found
    add rax, 12
    jmp .find_op
.op_found:
    mov ecx, [rax+4]
    mov [rbp+pb_op], rcx
    mov ecx, [rax+8]
    mov [rbp+pb_cmp], rcx
    mov edi, I_PY_BINOP               ; ce_intr(cmp ? I_PY_CMP : I_PY_BINOP, cmp ? t_bool : t_py, loc, 2, a, b)
    mov rsi, [t_py]
    cmp qword [rbp+pb_cmp], 0
    je .make
    mov edi, I_PY_CMP
    mov rsi, [t_bool]
.make:
    mov rdx, [rbp+pb_loc]
    mov ecx, [rbp+pb_col]
    mov r8d, 2
    mov r9, r15
    sub rsp, 8                        ; the 6th and last argument b goes on the stack (16-aligned)
    push qword [rbp+pb_b]
    xor eax, eax
    call ce_intr
    add rsp, 16
    mov rcx, [rbp+pb_op]
    mov [rax+CExpr.ival], rcx
    jmp .out
.bad_op:
    mov edi, r12d
    call tok_name
    mov rcx, rax
    mov rdi, [rbp+pb_loc]
    mov esi, [rbp+pb_col]
    lea rdx, [str_py_binop]
    xor eax, eax
    call error_at
.error_expr:                          ; an expression of the error type
    mov edi, CE_INT
    mov rsi, [t_error]
    mov rdx, [rbp+pb_loc]
    mov ecx, [rbp+pb_col]
    call ce_new
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; bool py_starts_in(FnCtx *ctx, Expr *e)       rdi = ctx, rsi = e
;   Does this expression start from a Python value? Then all of it is one: `np.linalg`,
;   `a[0].shape`, `f(x).y`. A local variable of type Py does, and so does a global
;   declared with the type `Py`.   rbx = ctx, r12 = e
; ---------------------------------------------------------------------------
py_starts_in:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
.walk:
    mov eax, [r12+Expr.kind]
    cmp eax, E_FIELD
    je .inner
    cmp eax, E_INDEX
    je .inner
    cmp eax, E_CALL
    je .inner
    cmp eax, E_IDENT
    jne .no
    mov rdi, rbx
    mov rsi, [r12+Expr.name]
    xor edx, edx
    call lookup_local
    test rax, rax
    je .not_local
    mov rax, [rax+CVar.type]          ; v->type && v->type->kind == TY_PY
    test rax, rax
    je .no
    cmp dword [rax+Type.kind], TY_PY
    sete al
    jmp .out
.not_local:
    mov rdi, [rbx+FnCtx_mod]
    mov rsi, [r12+Expr.name]
    call mod_lookup
    test rax, rax
    je .no
    cmp dword [rax+Sym.kind], SYM_GLOBAL
    jne .no
    mov rax, [rax+Sym.global]
    mov rax, [rax+CVar.gdecl]
    test rax, rax
    je .no
    mov rax, [rax+GlobalDecl.type]
    test rax, rax
    je .no
    cmp dword [rax+TypeExpr.kind], TE_NAME
    jne .no
    mov rdi, [rax+TypeExpr.name]
    test rdi, rdi
    je .no
    lea rsi, [str_py]
    ccall strcmp
    test eax, eax
    sete al
    jmp .out
.inner:
    mov r12, [r12+Expr.a]
    jmp .walk
.no:
    xor eax, eax
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; bool py_assign(FnCtx *ctx, Stmt *s)          rdi = ctx, rsi = s
;   `x[k] = v` and `x.name = v` where x is a Python value. Returns false if the target is
;   not one (nothing is done then), true once it has been dealt with (an error, or the
;   assignment emitted).   rbx = ctx, r12 = s, r13 = the target t, r14 = base, r15 = v
;   locals: k
; ---------------------------------------------------------------------------
pa_k        equ -48

py_assign:
    FRAME 8
    mov rbx, rdi
    mov r12, rsi
    cmp dword [r12+Stmt.ntargets], 1
    jne .false
    cmp dword [r12+Stmt.kind], S_ASSIGN
    jne .false
    mov rax, [r12+Stmt.targets]
    mov r13, [rax]                    ; t
    mov eax, [r13+Expr.kind]
    cmp eax, E_INDEX
    je .target_ok
    cmp eax, E_FIELD
    jne .false
    cmp dword [r13+Expr.op], 0
    jne .false
.target_ok:
    mov rdi, rbx
    mov rsi, [r13+Expr.a]
    call py_starts_in
    test al, al
    je .false
    cmp dword [r12+Stmt.op], T_ASSIGN
    je .plain
    LOADLOC r12, Stmt.loc
    ERRFMT str_py_full
    jmp .true
.plain:
    mov rdi, rbx
    mov rsi, [r13+Expr.a]
    xor edx, edx
    call check_expr
    mov r14, rax                      ; base
    mov rax, [r14+CExpr.type]
    mov eax, [rax+Type.kind]
    cmp eax, TY_PY
    je .base_ok
    cmp eax, TY_ERROR
    je .true
    LOADLOC r12, Stmt.loc
    ERRFMT str_py_into
    jmp .true
.base_ok:
    mov rax, [r12+Stmt.values]
    mov rsi, [rax]
    mov rdi, rbx
    call py_arg
    mov r15, rax                      ; v
    mov rax, [r15+CExpr.type]
    cmp dword [rax+Type.kind], TY_PY
    jne .true
    cmp dword [r13+Expr.kind], E_INDEX
    jne .setattr
    mov rdi, rbx
    mov rsi, [r13+Expr.b]
    call py_arg
    mov [rbp+pa_k], rax               ; k
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_PY
    jne .true
    mov edi, I_PY_SETITEM             ; ce_intr(I_PY_SETITEM, t_void, loc, 3, base, k, v)
    mov rsi, [t_void]
    mov rdx, [r12+Stmt.loc]
    mov ecx, [r12+Stmt.loc+8]
    mov r8d, 3
    mov r9, r14
    push r15                          ; the two last arguments, pushed in reverse order
    push qword [rbp+pa_k]
    xor eax, eax
    call ce_intr
    add rsp, 16
    jmp .emit
.setattr:
    mov edi, I_PY_SETATTR             ; ce_intr(I_PY_SETATTR, t_void, loc, 2, base, v)
    mov rsi, [t_void]
    mov rdx, [r12+Stmt.loc]
    mov ecx, [r12+Stmt.loc+8]
    mov r8d, 2
    mov r9, r14
    sub rsp, 8
    push r15
    xor eax, eax
    call ce_intr
    add rsp, 16
    mov r14, rax
    mov rcx, [r13+Expr.name]
    mov [r14+CExpr.sval], rcx
    mov rdi, rcx
    ccall strlen
    mov [r14+CExpr.slen], eax
    mov rax, r14
.emit:
    mov rdi, rax
    call cs_expr
    mov rdi, rbx
    mov rsi, rax
    call emit
.true:
    mov eax, 1
    jmp .out
.false:
    xor eax, eax
.out:
    UNFRAME

section .note.GNU-stack noexec
