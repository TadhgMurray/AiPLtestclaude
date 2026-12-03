; check_decl.asm: the checker's first part (replaces src/check_decl.c; declarations in
; src/check.h and src/core.h): loading modules and building their name scopes, resolving
; type expressions, the members of declared types, instantiating functions, and the
; driver `check_program`.
;
; Notation: "rbx = m" in a comment means that register holds that C variable. Every
; function with a frame uses the layout described in check_decl_macros.inc (FRAME).
; Local helpers (the ones that are `static` in the C file, and vec_slot / vec_push8)
; are not global.

%include "layouts.inc"
%include "macros.inc"
%include "check_decl_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xstrndup, xfmt, intern, sb_putc, sb_puts, sb_str
extern src_add, read_file, error_at, note_at, fatal, error_count
extern near_start, near_try, near_word, near_help
extern near_syms, near_cases
extern parse_file, tok_name
extern types_init, type_list, type_set, type_map, type_opt, type_stream, type_weak
extern type_foreign, type_mutex, type_atomic, type_tuple, type_func, type_nominal, type_param
extern type_is_number, type_str, type_has_param
extern t_error, t_void, t_bool, t_int, t_float, t_char, t_string, t_byte, t_i8, t_i16, t_i32
extern t_u16, t_u32, t_u64, t_f32, t_py
extern register_foreign, check_func, check_global_inits, check_parallel_regions
extern program_uses_threads, program_uses_python, program_uses_weak
extern stat, strrchr, strcmp, strlen, exit

global modules, all_funcs, all_globals, main_func, init_func, lib_dir, prelude
global next_id, mod_lookup, mod_lookup_own, resolve_type, type_tbinds, func_tbinds
global func_instance, method_instance, new_lambda_func, ensure_checked
global find_method, find_field, prelude_func, find_case, nominal_template, func_template
global type_is_ordered, type_is_hashable, type_implements, check_constraint
global type_info, type_is_boxed_enum, type_opt_is_pointer, class_is_subclass, check_program

%ifdef SCRATCH
; Development only: expose everything, so that a C file holding the functions not yet
; written here can be linked against this one.
global worklist, init_order, id_counter
global file_exists, load_module, declare_sym, build_scope, resolve_imports
global make_param, fill_signature, same_targs, new_func_obj
global resolve_fields, check_method_names, sig_matches, check_value_cycle, check_iface_conformance
%endif

; Enumerations of the checker's own that check.h defines (SymKind) are in layouts.inc.
%define S_IFMT      0170000o
%define S_IFREG     0100000o
%define STAT_SIZE   144
%define STAT_MODE   24

section .rodata
str_cannot_read:    db "cannot read `%s`", 0
str_two_modules:    db "two different files are both the module `%s`: %s and %s", 0
str_dir_rel:        db "%s/%s", 0
str_csafe_ext:      db ".csafe", 0
str_dot:            db ".", 0
str_no_module:      db "cannot find the module `%s` (looked for %s and in the standard library)", 0
str_already:        db "`%s` is already declared in this file", 10
                    db "help: there is no overloading: every function, type and global needs its own name", 0
str_first_here:     db "`%s` is first declared here", 0
str_global_name:    db "g_%s_%s", 0
str_nothing_named:  db "the module `%s` has nothing named `%s`%s", 0
str_private_to:     db "`%s` is private to the module `%s`", 0

section .data
section .bss
align 8
modules:        resq 2              ; ModuleList: data, len, cap
all_funcs:      resq 2              ; FuncVec
all_globals:    resq 2              ; VarVec
main_func:      resq 1
init_func:      resq 1
lib_dir:        resq 1
prelude:        resq 1
worklist:       resq 2              ; VEC(Func *): functions whose bodies are still to be checked
init_order:     resq 2              ; VEC(Module *): modules in the order they finished loading
id_counter:     resd 1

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
; int next_id(void)                   the next number of the program-wide counter
; ---------------------------------------------------------------------------
next_id:
    mov eax, [id_counter]
    inc eax
    mov [id_counter], eax
    ret

; ---------------------------------------------------------------------------
; modules
; ---------------------------------------------------------------------------

; static bool file_exists(const char *p)      rdi = p; a regular file?
file_exists:
    sub rsp, STAT_SIZE + 8            ; struct stat, and the alignment
    mov rsi, rsp
    ccall stat
    test eax, eax
    jne .no
    mov eax, [rsp+STAT_MODE]
    and eax, S_IFMT
    cmp eax, S_IFREG
    sete al
    jmp .out
.no:
    xor eax, eax
.out:
    add rsp, STAT_SIZE + 8
    ret

; ---------------------------------------------------------------------------
; static Module *load_module(const char *path, const char *name, bool is_lib)
;   rdi = path, rsi = name, edx = is_lib.
;   Gives the module for that file: the one already loaded, or the file read, parsed and
;   registered, after which the modules it imports are loaded the same way.
;   rbx = path (interned), r12 = name, r13d = is_lib, r14 = m, r15 = loop index
;   locals: dir, im (the import being resolved), c1 (candidate next to the file), c2
;   (candidate in the library), last (name of the module), k (index in the path),
;   rel (SB: the path as a/b/c.csafe)
; ---------------------------------------------------------------------------
lm_dir      equ -48
lm_im       equ -56
lm_c1       equ -64
lm_c2       equ -72
lm_last     equ -80
lm_k        equ -88
lm_rel      equ -112                  ; SB rel: data, len, cap

load_module:
    FRAME 72
    mov r12, rsi
    mov r13d, edx
    call intern                       ; path = intern(path)
    mov rbx, rax
    xor r15d, r15d
.find:                                ; a module with this path is already there: that's it
    cmp r15d, [modules+ModuleList.len]
    jge .parse
    mov rax, [modules+ModuleList.data]
    mov rax, [rax+r15*8]
    cmp [rax+Module.path], rbx
    je .out
    inc r15d
    jmp .find
.parse:
    mov rdi, rbx
    call read_file
    test rax, rax
    jne .read_ok
    lea rdi, [str_cannot_read]
    mov rsi, rbx
    xor eax, eax
    call fatal
.read_ok:
    mov rdi, rbx
    mov rsi, rax
    call src_add                      ; file = src_add(path, text)
    mov edi, eax
    mov rsi, r12
    mov edx, r13d
    call parse_file
    mov r14, rax                      ; m
    xor r15d, r15d
.dup:                                 ; another file that is the module of the same name?
    cmp r15d, [modules+ModuleList.len]
    jge .register
    mov rax, [modules+ModuleList.data]
    mov rdx, [rax+r15*8]
    mov rcx, [r14+Module.name]
    cmp [rdx+Module.name], rcx
    jne .dup_next
    lea rdi, [str_two_modules]
    mov rsi, rcx
    mov rdx, [rdx+Module.path]
    mov rcx, rbx
    xor eax, eax
    call fatal
.dup_next:
    inc r15d
    jmp .dup
.register:
    lea rdi, [modules]
    mov rsi, r14
    call vec_push8
    mov rdi, rbx                      ; dir = the part of path before the last '/', or "."
    mov esi, '/'
    ccall strrchr
    test rax, rax
    je .no_slash
    mov rsi, rax
    sub rsi, rbx
    mov rdi, rbx
    call xstrndup
    jmp .have_dir
.no_slash:
    lea rdi, [str_dot]
    mov esi, 1
    call xstrndup
.have_dir:
    mov [rbp+lm_dir], rax
    xor r15d, r15d
.imports:
    cmp r15d, [r14+Module.nimports]
    jge .imports_done
    movsxd rax, r15d                  ; im = &m->imports[i]
    imul rax, rax, ImportDecl_size
    add rax, [r14+Module.imports]
    mov [rbp+lm_im], rax
    cmp dword [rax+ImportDecl.foreign], 0
    jne .next_import                  ; foreign imports name no module
    mov qword [rbp+lm_rel], 0         ; SB rel = {0}
    mov qword [rbp+lm_rel+8], 0
    mov qword [rbp+lm_rel+16], 0
    mov qword [rbp+lm_k], 0
.path_loop:                           ; rel = path[0] '/' path[1] ... 
    mov rax, [rbp+lm_im]
    mov rcx, [rbp+lm_k]
    cmp ecx, [rax+ImportDecl.npath]
    jge .path_done
    test rcx, rcx
    je .no_sep
    lea rdi, [rbp+lm_rel]
    mov esi, '/'
    call sb_putc
    mov rax, [rbp+lm_im]
    mov rcx, [rbp+lm_k]
.no_sep:
    mov rdx, [rax+ImportDecl.path]
    mov rsi, [rdx+rcx*8]
    lea rdi, [rbp+lm_rel]
    call sb_puts
    inc qword [rbp+lm_k]
    jmp .path_loop
.path_done:
    lea rdi, [rbp+lm_rel]
    lea rsi, [str_csafe_ext]
    call sb_puts
    lea rdi, [rbp+lm_rel]
    call sb_str
    lea rdi, [str_dir_rel]            ; c1 = "dir/rel"
    mov rsi, [rbp+lm_dir]
    mov rdx, rax
    xor eax, eax
    call xfmt
    mov [rbp+lm_c1], rax
    lea rdi, [rbp+lm_rel]
    call sb_str
    lea rdi, [str_dir_rel]            ; c2 = "lib_dir/rel"
    mov rsi, [lib_dir]
    mov rdx, rax
    xor eax, eax
    call xfmt
    mov [rbp+lm_c2], rax
    mov rax, [rbp+lm_im]              ; last = im->path[im->npath - 1]
    mov rdx, [rax+ImportDecl.path]
    mov ecx, [rax+ImportDecl.npath]
    mov rax, [rdx+rcx*8-8]
    mov [rbp+lm_last], rax
    test r13d, r13d                   ; a library file only looks in the library
    jne .try_lib
    mov rdi, [rbp+lm_c1]
    call file_exists
    test al, al
    je .try_lib
    mov rdi, [rbp+lm_c1]
    mov rsi, [rbp+lm_last]
    xor edx, edx
    call load_module
    jmp .set_target
.try_lib:
    mov rdi, [rbp+lm_c2]
    call file_exists
    test al, al
    je .missing
    mov rdi, [rbp+lm_c2]
    mov rsi, [rbp+lm_last]
    mov edx, 1
    call load_module
.set_target:
    mov rcx, [rbp+lm_im]
    mov [rcx+ImportDecl.target], rax
.next_import:
    inc r15d
    jmp .imports
.missing:
    mov rax, [rbp+lm_im]
    LOADLOC rax, ImportDecl.loc
    lea rdx, [str_no_module]
    mov rcx, [rbp+lm_last]
    mov r8, [rbp+lm_c1]
    xor eax, eax
    call error_at
    mov edi, 1
    ccall exit
.imports_done:
    lea rdi, [init_order]
    mov rsi, r14
    call vec_push8
    mov rax, r14
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; static Loc sym_loc(Sym *s)      rdi = s
;   Where a name of a module was declared: the place of its function, type or global,
;   or { 0, 0, 0 }. The Loc is returned the way C returns it: file and line in rax,
;   the column in edx.
; ---------------------------------------------------------------------------
sym_loc:
    mov eax, [rdi+Sym.kind]
    cmp eax, SYM_FUNC
    jne .not_func
    mov rcx, [rdi+Sym.func]
    test rcx, rcx
    je .not_func
    mov rax, [rcx+FuncDecl.loc]
    mov edx, [rcx+FuncDecl.loc+8]
    ret
.not_func:
    cmp eax, SYM_TYPE
    jne .not_type
    mov rcx, [rdi+Sym.type]
    test rcx, rcx
    je .not_type
    mov rax, [rcx+TypeDecl.loc]
    mov edx, [rcx+TypeDecl.loc+8]
    ret
.not_type:
    cmp eax, SYM_GLOBAL
    jne .nowhere
    mov rcx, [rdi+Sym.global]
    test rcx, rcx
    je .nowhere
    mov rax, [rcx+CVar.loc]
    mov edx, [rcx+CVar.loc+8]
    ret
.nowhere:
    xor eax, eax
    xor edx, edx
    ret

; ---------------------------------------------------------------------------
; static void declare_sym(Module *m, Sym s, Loc loc)
;   The callback handed to register_foreign. By the C convention a Sym (56 bytes) is
;   passed by copying it onto the stack: it is at [rsp+8] on entry. rdi = m, rsi:rdx = loc.
;   declare_sym_p does the work with the Sym given by address.
; ---------------------------------------------------------------------------
declare_sym:
    lea rcx, [rsp+8]
    jmp declare_sym_p

; ---------------------------------------------------------------------------
; static void declare_sym_p(Module *m, Loc loc, const Sym *s)
;   rdi = m, rsi:edx = loc, rcx = s.
;   Adds s to the module's scope; a second declaration of a name is an error, and then
;   s is not added.   rbx = m's scope, r12 = s, r13:r14d = loc, r15d = index
; ---------------------------------------------------------------------------
declare_sym_p:
    FRAME 0
    mov rbx, [rdi+Module.scope]
    mov r12, rcx
    mov r13, rsi
    mov r14d, edx
    xor r15d, r15d
.loop:
    cmp r15d, [rbx+ModScope_syms+Vec_len]
    jge .add
    movsxd rax, r15d
    imul rax, rax, Sym_size
    add rax, [rbx+ModScope_syms+Vec_data]
    mov rcx, [r12+Sym.name]
    cmp [rax+Sym.name], rcx
    jne .next
    mov r15, rax                      ; the earlier symbol (the index is not needed any more)
    mov rdi, r13
    mov esi, r14d
    lea rdx, [str_already]
    xor eax, eax
    call error_at                     ; rcx still holds s.name
    mov rdi, r15
    call sym_loc
    mov rdi, rax
    mov esi, edx
    lea rdx, [str_first_here]
    mov rcx, [r12+Sym.name]
    xor eax, eax
    call note_at
    jmp .out
.next:
    inc r15d
    jmp .loop
.add:
    lea rdi, [rbx+ModScope_syms]
    mov esi, Sym_size
    call vec_slot
    mov rdi, rax                      ; copy *s into the new slot
    mov rsi, r12
    mov ecx, Sym_size / 8
    rep movsq
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; static void build_scope(Module *m)      rdi = m
;   Makes the module's scope: the foreign declarations first (register_foreign calls
;   declare_sym for each), then its types, functions and global variables (each global
;   gets its CVar here, with the next id).
;   rbx = m, r12d = i, r13 = the declaration, r14 = the CVar
;   locals: sym (a Sym being built), own (m->nfuncs before the foreign functions were
;   added), all (m->nfuncs after)
; ---------------------------------------------------------------------------
bs_sym      equ -96
bs_own      equ -104
bs_all      equ -112

build_scope:
    FRAME 72
    mov rbx, rdi
    mov edi, ModScope_size
    call xalloc
    mov [rbx+Module.scope], rax
    mov eax, [rbx+Module.nfuncs]
    mov [rbp+bs_own], eax
    mov rdi, rbx
    lea rsi, [declare_sym]
    call register_foreign
    mov eax, [rbx+Module.nfuncs]
    mov [rbp+bs_all], eax
    mov eax, [rbp+bs_own]             ; the foreign ones are declared already, under their own names
    mov [rbx+Module.nfuncs], eax
    xor r12d, r12d
.types:
    cmp r12d, [rbx+Module.ntypes]
    jge .funcs
    mov rax, [rbx+Module.types]
    mov r13, [rax+r12*8]              ; d
    CLEAR_SYM rbp+bs_sym
    mov rax, [r13+TypeDecl.name]
    mov [rbp+bs_sym+Sym.name], rax
    mov dword [rbp+bs_sym+Sym.kind], SYM_TYPE
    mov [rbp+bs_sym+Sym.type], r13
    mov [rbp+bs_sym+Sym.module], rbx
    mov al, [r13+TypeDecl.is_private]
    mov [rbp+bs_sym+Sym.is_private], al
    mov rdi, rbx
    mov rsi, [r13+TypeDecl.loc]
    mov edx, [r13+TypeDecl.loc+8]
    lea rcx, [rbp+bs_sym]
    call declare_sym_p
    inc r12d
    jmp .types
.funcs:
    xor r12d, r12d
.funcs_loop:
    cmp r12d, [rbx+Module.nfuncs]
    jge .globals
    mov rax, [rbx+Module.funcs]
    mov r13, [rax+r12*8]              ; f
    CLEAR_SYM rbp+bs_sym
    mov rax, [r13+FuncDecl.name]
    mov [rbp+bs_sym+Sym.name], rax
    mov dword [rbp+bs_sym+Sym.kind], SYM_FUNC
    mov [rbp+bs_sym+Sym.func], r13
    mov [rbp+bs_sym+Sym.module], rbx
    mov al, [r13+FuncDecl.is_private]
    mov [rbp+bs_sym+Sym.is_private], al
    mov rdi, rbx
    mov rsi, [r13+FuncDecl.loc]
    mov edx, [r13+FuncDecl.loc+8]
    lea rcx, [rbp+bs_sym]
    call declare_sym_p
    inc r12d
    jmp .funcs_loop
.globals:
    xor r12d, r12d
.globals_loop:
    cmp r12d, [rbx+Module.nglobals]
    jge .done
    mov rax, [rbx+Module.globals]
    mov r13, [rax+r12*8]              ; g
    mov edi, CVar_size
    call xalloc
    mov r14, rax                      ; v
    mov rax, [r13+GlobalDecl.name]
    mov [r14+CVar.name], rax
    mov byte [r14+CVar.is_global], 1
    mov [r14+CVar.gdecl], r13
    mov [r14+CVar.module], rbx
    mov al, [r13+GlobalDecl.is_fixed]
    mov [r14+CVar.is_fixed], al
    mov rax, [r13+GlobalDecl.loc]
    mov [r14+CVar.loc], rax
    mov eax, [r13+GlobalDecl.loc+8]
    mov [r14+CVar.loc+8], eax
    mov byte [r14+CVar.has_init], 1
    mov dword [r14+CVar.da], -1
    call next_id
    mov [r14+CVar.id], eax
    lea rdi, [str_global_name]        ; v->cname = xfmt("g_%s_%s", m->name, g->name)
    mov rsi, [rbx+Module.name]
    mov rdx, [r13+GlobalDecl.name]
    xor eax, eax
    call xfmt
    mov [r14+CVar.cname], rax
    mov [r13+GlobalDecl.var], r14
    CLEAR_SYM rbp+bs_sym
    mov rax, [r13+GlobalDecl.name]
    mov [rbp+bs_sym+Sym.name], rax
    mov dword [rbp+bs_sym+Sym.kind], SYM_GLOBAL
    mov [rbp+bs_sym+Sym.global], r14
    mov [rbp+bs_sym+Sym.module], rbx
    mov al, [r13+GlobalDecl.is_private]
    mov [rbp+bs_sym+Sym.is_private], al
    mov rdi, rbx
    mov rsi, [r13+GlobalDecl.loc]
    mov edx, [r13+GlobalDecl.loc+8]
    lea rcx, [rbp+bs_sym]
    call declare_sym_p
    inc r12d
    jmp .globals_loop
.done:
    mov eax, [rbp+bs_all]
    mov [rbx+Module.nfuncs], eax
    UNFRAME

; ---------------------------------------------------------------------------
; Sym *mod_lookup_own(Module *m, const char *name)     rdi = m, rsi = name
;   The symbol the module itself declares (or imports) under that name, or NULL.
; ---------------------------------------------------------------------------
mod_lookup_own:
    mov rax, [rdi+Module.scope]
    mov ecx, [rax+ModScope_syms+Vec_len]
    mov rdx, [rax+ModScope_syms+Vec_data]
.loop:
    test ecx, ecx
    jle .none
    cmp [rdx+Sym.name], rsi
    je .found
    add rdx, Sym_size
    dec ecx
    jmp .loop
.found:
    mov rax, rdx
    ret
.none:
    xor eax, eax
    ret

; ---------------------------------------------------------------------------
; Sym *mod_lookup(Module *m, const char *name)         rdi = m, rsi = name
;   Own symbols first; then the prelude's public ones (not its imports or modules).
;   rbx = m, r12 = name
; ---------------------------------------------------------------------------
mod_lookup:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    call mod_lookup_own
    test rax, rax
    jne .out
    mov rdi, [prelude]
    test rdi, rdi
    je .none
    cmp rdi, rbx
    je .none
    mov rsi, r12
    call mod_lookup_own
    test rax, rax
    je .none
    cmp byte [rax+Sym.is_private], 0
    jne .none
    cmp dword [rax+Sym.kind], SYM_MODULE
    je .none
    cmp byte [rax+Sym.imported], 0
    jne .none
    jmp .out
.none:
    xor eax, eax
.out:
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void resolve_imports(Module *m)     rdi = m
;   Puts what each (non-foreign) import brings into the module's scope: the named
;   symbols of `import a, B from m;`, or the module itself under its name or alias.
;   rbx = m, r12d = i, r13 = im, r14 = the imported module, r15d = k; local: sym
; ---------------------------------------------------------------------------
ri_sym      equ -96

resolve_imports:
    FRAME 56
    mov rbx, rdi
    xor r12d, r12d
.imp:
    cmp r12d, [rbx+Module.nimports]
    jge .out
    movsxd rax, r12d
    imul rax, rax, ImportDecl_size
    add rax, [rbx+Module.imports]
    mov r13, rax
    cmp dword [r13+ImportDecl.foreign], 0
    jne .next
    mov r14, [r13+ImportDecl.target]
    cmp dword [r13+ImportDecl.nnames], 0
    je .module_sym
    xor r15d, r15d
.names:
    cmp r15d, [r13+ImportDecl.nnames]
    jge .next
    mov rax, [r13+ImportDecl.names]
    mov rsi, [rax+r15*8]
    mov rdi, r14
    call mod_lookup_own
    test rax, rax
    je .nothing
    cmp byte [rax+Sym.imported], 0
    jne .nothing
    cmp dword [rax+Sym.kind], SYM_MODULE
    je .nothing
    cmp byte [rax+Sym.is_private], 0
    jne .private
    mov rsi, rax                      ; c = *s; c.imported = true
    lea rdi, [rbp+ri_sym]
    mov ecx, Sym_size / 8
    rep movsq
    mov byte [rbp+ri_sym+Sym.imported], 1
    mov rdi, rbx
    mov rsi, [r13+ImportDecl.loc]
    mov edx, [r13+ImportDecl.loc+8]
    lea rcx, [rbp+ri_sym]
    call declare_sym_p
    jmp .names_next
.nothing:
    mov rax, [r13+ImportDecl.names]   ; the closest name the module offers
    mov rdi, [rax+r15*8]
    call near_start
    mov rdi, r14
    mov esi, 15
    mov edx, 1
    call near_syms
    call near_help
    mov r9, rax
    LOADLOC r13, ImportDecl.loc
    lea rdx, [str_nothing_named]
    mov rcx, [r14+Module.name]
    mov rax, [r13+ImportDecl.names]
    mov r8, [rax+r15*8]
    xor eax, eax
    call error_at
    jmp .names_next
.private:
    LOADLOC r13, ImportDecl.loc
    lea rdx, [str_private_to]
    mov rax, [r13+ImportDecl.names]
    mov rcx, [rax+r15*8]
    mov r8, [r14+Module.name]
    xor eax, eax
    call error_at
.names_next:
    inc r15d
    jmp .names
.module_sym:                          ; the module itself, under its alias or its last path name
    CLEAR_SYM rbp+ri_sym
    mov rax, [r13+ImportDecl.alias]
    test rax, rax
    jne .have_name
    mov rcx, [r13+ImportDecl.path]
    mov edx, [r13+ImportDecl.npath]
    mov rax, [rcx+rdx*8-8]
.have_name:
    mov [rbp+ri_sym+Sym.name], rax
    mov dword [rbp+ri_sym+Sym.kind], SYM_MODULE
    mov [rbp+ri_sym+Sym.module], r14
    mov byte [rbp+ri_sym+Sym.imported], 1
    mov rdi, rbx
    mov rsi, [r13+ImportDecl.loc]
    mov edx, [r13+ImportDecl.loc+8]
    lea rcx, [rbp+ri_sym]
    call declare_sym_p
.next:
    inc r12d
    jmp .imp
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; FuncDecl *prelude_func(const char *name)       rdi = name
;   The prelude's function of that name, or NULL.
; ---------------------------------------------------------------------------
prelude_func:
    push rbx
    mov rbx, [prelude]
    test rbx, rbx
    je .none
    call intern
    mov rdi, rbx
    mov rsi, rax
    call mod_lookup_own
    test rax, rax
    je .none
    cmp dword [rax+Sym.kind], SYM_FUNC
    jne .none
    mov rax, [rax+Sym.func]
    pop rbx
    ret
.none:
    xor eax, eax
    pop rbx
    ret

; ---------------------------------------------------------------------------
; types
; ---------------------------------------------------------------------------

; ---------------------------------------------------------------------------
; bool type_is_hashable(Type *t)       rdi = t
;   May the type be a map key or set element? Numbers, bool, char, string, and tuples,
;   optionals, structs and enums made of those.
;   rbx = t, r12d = i, r13 = the TypeInfo, r14d = k
; ---------------------------------------------------------------------------
type_is_hashable:
    FRAME 0
    mov rbx, rdi
    mov eax, [rbx+Type.kind]
    cmp eax, TY_BOOL
    je .yes
    cmp eax, TY_CHAR
    je .yes
    cmp eax, TY_STRING
    je .yes
    cmp eax, TY_ERROR
    je .yes
    cmp eax, TY_PARAM
    je .yes
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_OPT
    je .opt
    cmp eax, TY_STRUCT
    je .struct
    cmp eax, TY_ENUM
    je .enum
    mov rdi, rbx                      ; anything else: only the numbers
    call type_is_number
    jmp .out
.opt:
    mov rdi, [rbx+Type.elem]
    call type_is_hashable
    jmp .out
.tuple:
    xor r12d, r12d
.tuple_loop:
    cmp r12d, [rbx+Type.nargs]
    jge .yes
    mov rax, [rbx+Type.args]
    mov rdi, [rax+r12*8]
    call type_is_hashable
    test al, al
    je .no
    inc r12d
    jmp .tuple_loop
.struct:                              ; every field must be hashable
    mov rdi, rbx
    call type_info
    mov r13, rax
    xor r12d, r12d
.struct_loop:
    cmp r12d, [r13+TypeInfo.nfields]
    jge .yes
    movsxd rax, r12d
    imul rax, rax, Field_size
    add rax, [r13+TypeInfo.fields]
    mov rdi, [rax+Field.type]
    call type_is_hashable
    test al, al
    je .no
    inc r12d
    jmp .struct_loop
.enum:                                ; every field of every case, except fields of the enum's own type
    mov rdi, rbx
    call type_info
    mov r13, rax
    cmp dword [r13+TypeInfo.state], 1 ; still being resolved: assume yes
    je .yes
    xor r12d, r12d
.case_loop:
    cmp r12d, [r13+TypeInfo.ncases]
    jge .yes
    xor r14d, r14d
.field_loop:
    movsxd rax, r12d
    imul rax, rax, Case_size
    add rax, [r13+TypeInfo.cases]     ; rax = &cases[i]
    cmp r14d, [rax+Case.nfields]
    jge .case_next
    mov rcx, [rax+Case.fields]
    movsxd rdx, r14d
    imul rdx, rdx, Field_size
    mov rdi, [rcx+rdx+Field.type]
    cmp rdi, rbx
    je .field_next
    call type_is_hashable
    test al, al
    je .no
.field_next:
    inc r14d
    jmp .field_loop
.case_next:
    inc r12d
    jmp .case_loop
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; bool type_is_ordered(Type *t)        rdi = t
;   Does `<` work on it? Char, string, numbers, tuples and lists of those, and structs
;   and classes with a `compare` method of one parameter and no type placeholders.
;   rbx = t, r12d = i
; ---------------------------------------------------------------------------
section .rodata
str_compare:    db "compare", 0
section .text

type_is_ordered:
    FRAME 0
    mov rbx, rdi
    mov eax, [rbx+Type.kind]
    cmp eax, TY_CHAR
    je .yes
    cmp eax, TY_STRING
    je .yes
    cmp eax, TY_ERROR
    je .yes
    cmp eax, TY_PARAM
    je .yes
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_LIST
    je .list
    cmp eax, TY_STRUCT
    je .nominal
    cmp eax, TY_CLASS
    je .nominal
    mov rdi, rbx
    call type_is_number
    jmp .out
.list:
    mov rdi, [rbx+Type.elem]
    call type_is_ordered
    jmp .out
.tuple:
    xor r12d, r12d
.tuple_loop:
    cmp r12d, [rbx+Type.nargs]
    jge .yes
    mov rax, [rbx+Type.args]
    mov rdi, [rax+r12*8]
    call type_is_ordered
    test al, al
    je .no
    inc r12d
    jmp .tuple_loop
.nominal:
    lea rdi, [str_compare]
    call intern
    mov rdi, rbx
    mov rsi, rax
    call find_method
    test rax, rax
    je .no
    mov rax, [rax+Method.decl]
    cmp dword [rax+FuncDecl.nparams], 1
    jne .no
    cmp dword [rax+FuncDecl.ntparams], 0
    jne .no
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; bool class_is_subclass(Type *sub, Type *sup)     rdi = sub, rsi = sup
;   Is sup sub itself or one of its ancestors?   rbx = c, r12 = sup
; ---------------------------------------------------------------------------
class_is_subclass:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
.loop:
    test rbx, rbx
    je .no
    cmp rbx, r12
    je .yes
    mov rdi, rbx
    call type_info
    mov rbx, [rax+TypeInfo.parent]
    jmp .loop
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; bool type_implements(Type *t, Type *iface)       rdi = t, rsi = iface
;   Does the struct or class list that interface?   rbx = iface, r12 = ti, r13d = i
; ---------------------------------------------------------------------------
type_implements:
    push rbx
    push r12
    push r13
    mov rbx, rsi
    mov eax, [rdi+Type.kind]
    cmp eax, TY_STRUCT
    je .ok
    cmp eax, TY_CLASS
    jne .no
.ok:
    call type_info
    mov r12, rax
    xor r13d, r13d
.loop:
    cmp r13d, [r12+TypeInfo.nifaces]
    jge .no
    mov rax, [r12+TypeInfo.ifaces]
    cmp [rax+r13*8], rbx
    je .yes
    inc r13d
    jmp .loop
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; bool check_constraint(Type *arg, const char *constraint, Module *m, Loc loc, const char *what)
;   rdi = arg, rsi = constraint, rdx = m, rcx:r8d = loc, r9 = what.
;   Does the type argument meet the placeholder's requirement (Ordered, Hashable, Equal,
;   Printable, or an interface)? Complains at loc when it does not.
;   rbx = arg, r12 = constraint, r13 = m, r14:r15d = loc; local: what, ok
; ---------------------------------------------------------------------------
cc_what     equ -48
cc_ok       equ -56

section .rodata
str_Ordered:        db "Ordered", 0
str_Hashable:       db "Hashable", 0
str_Equal:          db "Equal", 0
str_Printable:      db "Printable", 0
str_not_iface:      db "`%s` is not an interface", 0
str_generic_iface:  db "a generic interface cannot be used as a requirement here", 0
str_must_provide:   db "%s must provide `%s`, but `%s` does not", 0
section .text

check_constraint:
    FRAME 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15d, r8d
    mov [rbp+cc_what], r9
    test r12, r12                     ; nothing to check
    je .true
    cmp dword [rbx+Type.kind], TY_ERROR
    je .true
    mov rdi, rbx
    call type_has_param
    test al, al
    jne .true
    mov rdi, r12
    lea rsi, [str_Ordered]
    ccall strcmp
    test eax, eax
    jne .not_ordered
    mov rdi, rbx
    call type_is_ordered
    jmp .have_ok
.not_ordered:
    mov rdi, r12
    lea rsi, [str_Hashable]
    ccall strcmp
    test eax, eax
    jne .not_hashable
    mov rdi, rbx
    call type_is_hashable
    jmp .have_ok
.not_hashable:
    mov rdi, r12
    lea rsi, [str_Equal]
    ccall strcmp
    test eax, eax
    je .always
    mov rdi, r12
    lea rsi, [str_Printable]
    ccall strcmp
    test eax, eax
    jne .interface
.always:
    mov eax, 1
    jmp .have_ok
.interface:
    mov rdi, r13
    mov rsi, r12
    call mod_lookup                   ; s
    test rax, rax
    je .not_iface
    cmp dword [rax+Sym.kind], SYM_TYPE
    jne .not_iface
    mov r13, [rax+Sym.type]           ; the declaration (m is not needed any more)
    cmp dword [r13+TypeDecl.kind], D_INTERFACE
    jne .not_iface
    cmp dword [r13+TypeDecl.ntparams], 0
    je .plain_iface
    mov rdi, r14
    mov esi, r15d
    ERRFMT str_generic_iface
    jmp .false
.plain_iface:
    mov rdi, r13
    xor esi, esi
    xor edx, edx
    call type_nominal
    mov rdi, rbx
    mov rsi, rax
    call type_implements
.have_ok:
    mov [rbp+cc_ok], al
    test al, al
    jne .out_ok
    mov rdi, rbx                      ; !ok: complain
    call type_str
    mov r9, rax
    mov rdi, r14
    mov esi, r15d
    lea rdx, [str_must_provide]
    mov rcx, [rbp+cc_what]
    mov r8, r12
    xor eax, eax
    call error_at
    xor eax, eax
    jmp .out
.out_ok:
    mov eax, 1
    jmp .out
.not_iface:
    mov rdi, r14
    mov esi, r15d
    lea rdx, [str_not_iface]
    mov rcx, r12
    xor eax, eax
    call error_at
.false:
    xor eax, eax
    jmp .out
.true:
    mov eax, 1
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; Type *resolve_type(Module *m, TBind *tb, TypeExpr *te)      rdi = m, rsi = tb, rdx = te
;   The type a type expression written in module m stands for, with the type
;   placeholders in tb bound. Reports an error and gives t_error when it names no type.
;   rbx = m, r12 = tb, r13 = te, r14 = a Type / the symbol / the declaration, r15 = index
;   locals: parts (Type *[64]: parts of a tuple or function type, or generic arguments),
;           n (how many of them), msg (the message for a void part), tp (a TParam)
; ---------------------------------------------------------------------------
rt_parts    equ -560
rt_n        equ -568
rt_msg      equ -576
rt_tp       equ -584

section .rodata
str_list_void:      db "a list cannot hold `void`", 0
str_opt_void:       db "`void?` is not a type", 0
str_tuple_void:     db "a tuple cannot hold `void`", 0
str_param_void:     db "a parameter cannot be `void`", 0
str_map_void:       db "a map cannot hold `void`", 0
str_bad_key:        db "`%s` cannot be a %s", 10, "note: only numbers, bool, char, string and tuples, structs or enums made of those can", 0
str_map_key:        db "map key", 0
str_set_elem:       db "set element", 0
str_not_available:  db "`%s` is not available yet in this version of the compiler", 0
str_ph_no_args:     db "the type placeholder `%s` does not take type arguments", 0
str_not_a_module:   db "`%s` is not an imported module", 0
str_Py:             db "Py", 0
str_Mutex:          db "Mutex", 0
str_Atomic:         db "Atomic", 0
str_py_no_args:     db "`Py` does not take type arguments", 0
str_needs_one:      db "`%s` needs one type argument, as in `%s`", 0
str_mutex_eg:       db "Mutex<int[]>", 0
str_atomic_eg:      db "Atomic<int>", 0
str_void_targ:      db "`void` cannot be a type argument", 0
str_atomic_int:     db "an `Atomic` holds an `int`", 0
str_no_type:        db "there is no type named `%s`%s", 0
str_no_targs:       db "`%s` does not take type arguments", 0
str_needs_n:        db "`%s` needs %d type argument%s, as in `%s<...>`", 0
str_empty:          db 0
str_s:              db "s", 0
str_type_for:       db "the type for `%s`", 0

; The keyword tokens that name a simple type, and the variable holding that type.
section .data
align 8
simple_types:
    dd K_INT, 0
    dq t_int
    dd K_I64, 0
    dq t_int
    dd K_FLOAT, 0
    dq t_float
    dd K_F64, 0
    dq t_float
    dd K_BOOL, 0
    dq t_bool
    dd K_BYTE, 0
    dq t_byte
    dd K_U8, 0
    dq t_byte
    dd K_CHAR, 0
    dq t_char
    dd K_STRING, 0
    dq t_string
    dd K_VOID, 0
    dq t_void
    dd K_I8, 0
    dq t_i8
    dd K_I16, 0
    dq t_i16
    dd K_I32, 0
    dq t_i32
    dd K_U16, 0
    dq t_u16
    dd K_U32, 0
    dq t_u32
    dd K_U64, 0
    dq t_u64
    dd K_F32, 0
    dq t_f32
    dd 0, 0                           ; end of the table
    dq 0
section .text

resolve_type:
    FRAME 544
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [r13+TypeExpr.kind]
    cmp eax, TE_LIST
    je .list
    cmp eax, TE_OPT
    je .opt
    cmp eax, TE_TUPLE
    je .tuple
    cmp eax, TE_FUNC
    je .func
    jmp .name
.list:                                ; elem[]
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+TypeExpr.elem]
    call resolve_type
    mov r14, rax
    cmp r14, [t_void]
    jne .list_ok
    LOADLOC r13, TypeExpr.loc
    ERRFMT str_list_void
    jmp .ret_error
.list_ok:
    cmp dword [r14+Type.kind], TY_ERROR
    je .ret_r14
    mov rdi, r14
    call type_list
    jmp .out
.opt:                                 ; elem?
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+TypeExpr.elem]
    call resolve_type
    mov r14, rax
    cmp r14, [t_void]
    jne .opt_ok
    LOADLOC r13, TypeExpr.loc
    ERRFMT str_opt_void
    jmp .ret_error
.opt_ok:
    mov rdi, r14
    call type_opt
    jmp .out
.tuple:
    lea rax, [str_tuple_void]
    jmp .parts
.func:
    lea rax, [str_param_void]
.parts:                               ; the parts: at most 64 of them are looked at
    mov [rbp+rt_msg], rax
    mov eax, [r13+TypeExpr.nargs]
    cmp eax, 64
    jle .n_ok
    mov eax, 64
.n_ok:
    movsxd rax, eax
    mov [rbp+rt_n], rax
    xor r15d, r15d
.parts_loop:
    cmp r15, [rbp+rt_n]
    jge .parts_done
    mov rax, [r13+TypeExpr.args]
    mov rdx, [rax+r15*8]
    mov rdi, rbx
    mov rsi, r12
    call resolve_type
    mov [rbp+rt_parts+r15*8], rax
    cmp rax, [t_void]
    jne .part_not_void
    mov rax, [r13+TypeExpr.args]
    mov rcx, [rax+r15*8]
    LOADLOC rcx, TypeExpr.loc
    mov rdx, [rbp+rt_msg]
    xor eax, eax
    call error_at
    jmp .ret_error
.part_not_void:
    cmp dword [rax+Type.kind], TY_ERROR
    je .ret_error
    inc r15
    jmp .parts_loop
.parts_done:
    cmp dword [r13+TypeExpr.kind], TE_TUPLE
    jne .func_type
    lea rdi, [rbp+rt_parts]
    mov esi, [rbp+rt_n]
    call type_tuple
    jmp .out
.func_type:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+TypeExpr.ret]
    call resolve_type
    mov r14, rax
    cmp dword [r14+Type.kind], TY_ERROR
    je .ret_r14
    lea rdi, [rbp+rt_parts]
    mov esi, [rbp+rt_n]
    mov rdx, r14
    call type_func
    jmp .out

.name:                                ; a named type: a keyword type, a placeholder, or a declared one
    mov eax, [r13+TypeExpr.tok]
    test eax, eax
    je .user
    lea rcx, [simple_types]
.simple_loop:
    mov edx, [rcx]
    test edx, edx
    je .not_simple
    cmp edx, eax
    je .simple_found
    add rcx, 16
    jmp .simple_loop
.simple_found:
    mov rax, [rcx+8]
    mov rax, [rax]                    ; the type held by that variable
    jmp .out
.not_simple:
    cmp eax, K_MAP
    je .map_set
    cmp eax, K_SET
    je .map_set
    cmp eax, K_STREAM
    je .stream
    mov edi, eax                      ; any other keyword
    call tok_name
    mov rcx, rax
    LOADLOC r13, TypeExpr.loc
    ERRFMT str_not_available
    jmp .ret_error
.stream:
    mov rax, [r13+TypeExpr.args]
    mov rdx, [rax]
    mov rdi, rbx
    mov rsi, r12
    call resolve_type
    cmp dword [rax+Type.kind], TY_ERROR
    je .out
    mov rdi, rax
    call type_stream
    jmp .out
.map_set:                             ; set<K> or map<K, V>: the key must be hashable
    mov rax, [r13+TypeExpr.args]
    mov rdx, [rax]
    mov rdi, rbx
    mov rsi, r12
    call resolve_type
    mov r14, rax                      ; k
    cmp dword [r14+Type.kind], TY_ERROR
    je .ret_r14
    mov rdi, r14
    call type_is_hashable
    test al, al
    jne .hashable
    mov rdi, r14
    call type_str
    mov rcx, rax
    lea r8, [str_map_key]
    cmp dword [r13+TypeExpr.tok], K_MAP
    je .key_word
    lea r8, [str_set_elem]
.key_word:
    mov rax, [r13+TypeExpr.args]
    mov rax, [rax]
    LOADLOC rax, TypeExpr.loc
    lea rdx, [str_bad_key]
    xor eax, eax
    call error_at
    jmp .ret_error
.hashable:
    cmp dword [r13+TypeExpr.tok], K_SET
    jne .map
    mov rdi, r14
    call type_set
    jmp .out
.map:
    mov rax, [r13+TypeExpr.args]
    mov rdx, [rax+8]
    mov rdi, rbx
    mov rsi, r12
    call resolve_type
    mov r15, rax                      ; v
    cmp r15, [t_void]
    jne .map_val_ok
    mov rax, [r13+TypeExpr.args]
    mov rcx, [rax+8]
    LOADLOC rcx, TypeExpr.loc
    ERRFMT str_map_void
    jmp .ret_error
.map_val_ok:
    cmp dword [r15+Type.kind], TY_ERROR
    je .ret_r15
    mov rdi, r14
    mov rsi, r15
    call type_map
    jmp .out

.user:                                ; no keyword: a placeholder, or a name from some module
    cmp qword [r13+TypeExpr.qual], 0
    jne .qualified
    mov rax, r12
.tb_loop:                             ; a placeholder of that name?
    test rax, rax
    je .unqualified
    mov rcx, [r13+TypeExpr.name]
    cmp [rax+TBind.name], rcx
    je .tb_found
    mov rax, [rax+TBind.next]
    jmp .tb_loop
.tb_found:
    mov r14, rax
    cmp dword [r13+TypeExpr.nargs], 0
    je .tb_return
    LOADLOC r13, TypeExpr.loc
    lea rdx, [str_ph_no_args]
    mov rcx, [r13+TypeExpr.name]
    xor eax, eax
    call error_at
.tb_return:
    mov rax, [r14+TBind.type]
    jmp .out
.unqualified:
    mov rdi, rbx
    mov rsi, [r13+TypeExpr.name]
    call mod_lookup
    mov r14, rax                      ; s
    jmp .have_s
.qualified:                           ; module.Name
    mov rdi, rbx
    mov rsi, [r13+TypeExpr.qual]
    call mod_lookup
    test rax, rax
    je .not_module
    cmp dword [rax+Sym.kind], SYM_MODULE
    jne .not_module
    mov rdi, [rax+Sym.module]
    mov rsi, [r13+TypeExpr.name]
    call mod_lookup_own
    mov r14, rax
    test r14, r14
    je .have_s
    cmp byte [r14+Sym.imported], 0
    jne .drop_s
    cmp dword [r14+Sym.kind], SYM_MODULE
    je .drop_s
    cmp byte [r14+Sym.is_private], 0
    je .have_s
    LOADLOC r13, TypeExpr.loc
    lea rdx, [str_private_to]
    mov rcx, [r13+TypeExpr.name]
    mov r8, [r13+TypeExpr.qual]
    xor eax, eax
    call error_at
    jmp .ret_error
.drop_s:
    xor r14d, r14d
    jmp .have_s
.not_module:
    LOADLOC r13, TypeExpr.loc
    lea rdx, [str_not_a_module]
    mov rcx, [r13+TypeExpr.qual]
    xor eax, eax
    call error_at
    jmp .ret_error

.have_s:
    test r14, r14
    jne .have_sym
    cmp qword [r13+TypeExpr.qual], 0  ; no such name: the built-in `Py`, `Mutex` and `Atomic`
    jne .no_type
    mov rdi, [r13+TypeExpr.name]
    lea rsi, [str_Py]
    ccall strcmp
    test eax, eax
    jne .not_py
    cmp dword [r13+TypeExpr.nargs], 0
    je .py_ok
    LOADLOC r13, TypeExpr.loc
    ERRFMT str_py_no_args
    jmp .ret_error
.py_ok:
    mov byte [program_uses_python], 1
    mov rax, [t_py]
    jmp .out
.not_py:
    mov rdi, [r13+TypeExpr.name]
    lea rsi, [str_Mutex]
    ccall strcmp
    test eax, eax
    je .mutex_atomic
    mov rdi, [r13+TypeExpr.name]
    lea rsi, [str_Atomic]
    ccall strcmp
    test eax, eax
    jne .no_type
.mutex_atomic:
    mov rax, [r13+TypeExpr.name]
    cmp byte [rax], 'M'               ; r14d = is_mutex
    sete r14b
    movzx r14d, r14b
    cmp dword [r13+TypeExpr.nargs], 1
    je .one_arg
    lea r8, [str_atomic_eg]           ; `%s` needs one type argument, as in `%s`
    lea rax, [str_mutex_eg]
    test r14d, r14d
    cmovne r8, rax
    mov rcx, [r13+TypeExpr.name]
    LOADLOC r13, TypeExpr.loc
    lea rdx, [str_needs_one]
    xor eax, eax
    call error_at
    jmp .ret_error
.one_arg:
    mov rax, [r13+TypeExpr.args]
    mov rdx, [rax]
    mov rdi, rbx
    mov rsi, r12
    call resolve_type
    mov r15, rax                      ; e
    cmp dword [r15+Type.kind], TY_ERROR
    je .ret_r15
    cmp r15, [t_void]
    jne .not_void_arg
    mov rax, [r13+TypeExpr.args]
    mov rcx, [rax]
    LOADLOC rcx, TypeExpr.loc
    ERRFMT str_void_targ
    jmp .ret_error
.not_void_arg:
    test r14d, r14d
    jne .arg_ok
    cmp r15, [t_int]
    je .arg_ok
    mov rax, [r13+TypeExpr.args]
    mov rcx, [rax]
    LOADLOC rcx, TypeExpr.loc
    ERRFMT str_atomic_int
    jmp .ret_error
.arg_ok:
    mov byte [program_uses_threads], 1
    mov rdi, r15
    test r14d, r14d
    je .atomic
    call type_mutex
    jmp .out
.atomic:
    call type_atomic
    jmp .out

.have_sym:
    cmp dword [r14+Sym.kind], SYM_TYPE
    jne .no_type
    mov r14, [r14+Sym.type]           ; d
    cmp dword [r14+TypeDecl.kind], D_FOREIGN
    jne .not_foreign
    cmp dword [r13+TypeExpr.nargs], 0
    je .foreign_ok
    LOADLOC r13, TypeExpr.loc
    lea rdx, [str_no_targs]
    mov rcx, [r14+TypeDecl.name]
    xor eax, eax
    call error_at
    jmp .ret_error
.foreign_ok:
    mov rdi, r14
    call type_foreign
    jmp .out
.not_foreign:
    mov eax, [r13+TypeExpr.nargs]
    cmp eax, [r14+TypeDecl.ntparams]
    je .count_ok
    cmp dword [r14+TypeDecl.ntparams], 0
    jne .needs_n
    LOADLOC r13, TypeExpr.loc
    lea rdx, [str_no_targs]
    mov rcx, [r14+TypeDecl.name]
    xor eax, eax
    call error_at
    jmp .ret_error
.needs_n:                             ; `%s` needs %d type argument%s, as in `%s<...>`
    mov r8d, [r14+TypeDecl.ntparams]
    lea r9, [str_empty]
    lea rax, [str_s]
    cmp r8d, 1
    cmovne r9, rax
    mov rcx, [r14+TypeDecl.name]
    LOADLOC r13, TypeExpr.loc
    lea rdx, [str_needs_n]
    sub rsp, 8                        ; the 7th argument goes on the stack (16-aligned)
    push qword [r14+TypeDecl.name]
    xor eax, eax
    call error_at
    add rsp, 16
    jmp .ret_error
.count_ok:                            ; resolve each argument and check what the placeholder needs
    xor r15d, r15d
.arg_loop:
    cmp r15d, [r13+TypeExpr.nargs]
    jge .args_done
    cmp r15d, 64
    jge .args_done
    mov rax, [r13+TypeExpr.args]
    mov rdx, [rax+r15*8]
    mov rdi, rbx
    mov rsi, r12
    call resolve_type
    mov [rbp+rt_parts+r15*8], rax
    cmp dword [rax+Type.kind], TY_ERROR
    je .ret_error
    cmp rax, [t_void]
    jne .targ_ok
    mov rax, [r13+TypeExpr.args]
    mov rcx, [rax+r15*8]
    LOADLOC rcx, TypeExpr.loc
    ERRFMT str_void_targ
    jmp .ret_error
.targ_ok:
    mov rax, [r14+TypeDecl.tparams]   ; tp = &d->tparams[i]
    mov rcx, r15
    shl rcx, 5                        ; sizeof(TParam) is 32
    add rax, rcx
    mov [rbp+rt_tp], rax
    lea rdi, [str_type_for]
    mov rsi, [rax+TParam.name]
    xor eax, eax
    call xfmt
    mov r9, rax                       ; what
    mov rax, [rbp+rt_tp]
    mov rsi, [rax+TParam.constraint]
    mov rdx, [r14+TypeDecl.module]
    mov rax, [r13+TypeExpr.args]
    mov rax, [rax+r15*8]
    mov rcx, [rax+TypeExpr.loc]
    mov r8d, [rax+TypeExpr.loc+8]
    mov rdi, [rbp+rt_parts+r15*8]
    call check_constraint
    inc r15d
    jmp .arg_loop
.args_done:
    mov rdi, r14
    lea rsi, [rbp+rt_parts]
    mov edx, [r13+TypeExpr.nargs]
    call type_nominal
    jmp .out
.no_type:                             ; the closest type or placeholder name (r14 = b)
    mov rdi, [r13+TypeExpr.name]
    call near_start
    mov rdi, rbx
    mov esi, 2
    xor edx, edx
    call near_syms
    mov r14, r12
.no_type_binds:
    test r14, r14
    je .no_type_report
    mov rdi, [r14+TBind.name]
    call near_try
    mov r14, [r14+TBind.next]
    jmp .no_type_binds
.no_type_report:
    call near_help
    mov r8, rax
    LOADLOC r13, TypeExpr.loc
    lea rdx, [str_no_type]
    mov rcx, [r13+TypeExpr.name]
    xor eax, eax
    call error_at
.ret_error:
    mov rax, [t_error]
    jmp .out
.ret_r14:
    mov rax, r14
    jmp .out
.ret_r15:
    mov rax, r15
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; TBind *type_tbinds(Type *t, TBind *next)      rdi = t, rsi = next
;   The type's placeholder bindings (name -> argument) in front of `next`: a chain in
;   declaration order. A type without declaration binds nothing.
;   rbx = t->decl, r12 = the chain so far, r13 = t, r14d = i (counting down)
; ---------------------------------------------------------------------------
type_tbinds:
    FRAME 0
    mov r12, rsi
    test rdi, rdi
    je .out
    mov rbx, [rdi+Type.decl]
    test rbx, rbx
    je .out
    mov r13, rdi
    mov r14d, [rbx+TypeDecl.ntparams]
    dec r14d
.loop:
    test r14d, r14d
    js .out
    mov edi, TBind_size
    call xalloc
    mov rcx, [rbx+TypeDecl.tparams]
    mov rdx, r14
    shl rdx, 5                        ; sizeof(TParam) is 32
    mov rcx, [rcx+rdx+TParam.name]
    mov [rax+TBind.name], rcx
    mov rcx, [r13+Type.args]
    mov rcx, [rcx+r14*8]
    mov [rax+TBind.type], rcx
    mov [rax+TBind.next], r12
    mov r12, rax
    dec r14d
    jmp .loop
.out:
    mov rax, r12
    UNFRAME

; ---------------------------------------------------------------------------
; TBind *func_tbinds(Func *f)          rdi = f
;   The placeholders in scope in a function: its owner's, then its own. A lambda has
;   those of the function around it.   rbx = f, r12 = the chain, r13d = i
; ---------------------------------------------------------------------------
func_tbinds:
    FRAME 0
    mov rbx, rdi
    cmp byte [rbx+Func.is_lambda], 0
    je .not_lambda
    mov rdi, [rbx+Func.outer]
    test rdi, rdi
    je .not_lambda
    call func_tbinds
    jmp .out
.not_lambda:
    xor r12d, r12d
    mov rdi, [rbx+Func.owner]
    test rdi, rdi
    je .no_owner
    xor esi, esi
    call type_tbinds
    mov r12, rax
.no_owner:
    mov rax, [rbx+Func.decl]
    test rax, rax
    je .done
    mov r13d, [rax+FuncDecl.ntparams]
    dec r13d
.loop:
    test r13d, r13d
    js .done
    mov edi, TBind_size
    call xalloc
    mov rcx, [rbx+Func.decl]
    mov rcx, [rcx+FuncDecl.tparams]
    mov rdx, r13
    shl rdx, 5
    mov rcx, [rcx+rdx+TParam.name]
    mov [rax+TBind.name], rcx
    mov rcx, [rbx+Func.targs]
    mov rcx, [rcx+r13*8]
    mov [rax+TBind.type], rcx
    mov [rax+TBind.next], r12
    mov r12, rax
    dec r13d
    jmp .loop
.done:
    mov rax, r12
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; Type *nominal_template(TypeDecl *d, Type ***params)      rdi = d, rsi = params
;   The declared type applied to its own placeholders; they are stored in *params
;   when that is not NULL.   rbx = d, r12 = params, r13 = the array, r14d = i
; ---------------------------------------------------------------------------
nominal_template:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    movsxd rdi, dword [rbx+TypeDecl.ntparams]
    lea rdi, [rdi*8+8]                ; sizeof(Type *) * (ntparams + 1)
    call xalloc
    mov r13, rax
    xor r14d, r14d
.loop:
    cmp r14d, [rbx+TypeDecl.ntparams]
    jge .done
    mov rax, [rbx+TypeDecl.tparams]
    mov rdx, r14
    shl rdx, 5
    mov rdi, [rax+rdx+TParam.name]
    mov rsi, rbx
    mov edx, r14d
    call type_param
    mov [r13+r14*8], rax
    inc r14d
    jmp .loop
.done:
    test r12, r12
    je .no_out
    mov [r12], r13
.no_out:
    mov rdi, rbx
    mov rsi, r13
    mov edx, [rbx+TypeDecl.ntparams]
    call type_nominal
    UNFRAME

; ---------------------------------------------------------------------------
; void func_template(FuncDecl *d, Type *owner, Type ***tparams, Type ***params, Type **ret)
;   rdi = d, rsi = owner, rdx = tparams, rcx = params, r8 = ret.
;   The signature of a declared function with its own placeholders left open: the
;   placeholder types, the parameter types and the result type.
;   rbx = d, r12 = owner, r13 = tps, r14 = tb, r15d = i
;   locals: tparams, params, ret (the out pointers), ps
; ---------------------------------------------------------------------------
ft_tparams  equ -48
ft_params   equ -56
ft_ret      equ -64
ft_ps       equ -72

func_template:
    FRAME 32
    mov rbx, rdi
    mov r12, rsi
    mov [rbp+ft_tparams], rdx
    mov [rbp+ft_params], rcx
    mov [rbp+ft_ret], r8
    movsxd rdi, dword [rbx+FuncDecl.ntparams]
    lea rdi, [rdi*8+8]
    call xalloc
    mov r13, rax                      ; tps
    mov rdi, r12
    xor esi, esi
    call type_tbinds
    mov r14, rax                      ; tb
    mov r15d, [rbx+FuncDecl.ntparams]
    dec r15d
.tp_loop:                             ; the placeholders, last first, so tb ends up in order
    test r15d, r15d
    js .tp_done
    mov rax, [rbx+FuncDecl.tparams]
    mov rdx, r15
    shl rdx, 5
    mov rdi, [rax+rdx+TParam.name]
    mov rsi, rbx
    mov edx, r15d
    call type_param
    mov [r13+r15*8], rax
    mov edi, TBind_size
    call xalloc
    mov rcx, [rbx+FuncDecl.tparams]
    mov rdx, r15
    shl rdx, 5
    mov rcx, [rcx+rdx+TParam.name]
    mov [rax+TBind.name], rcx
    mov rcx, [r13+r15*8]
    mov [rax+TBind.type], rcx
    mov [rax+TBind.next], r14
    mov r14, rax
    dec r15d
    jmp .tp_loop
.tp_done:
    movsxd rdi, dword [rbx+FuncDecl.nparams]
    lea rdi, [rdi*8+8]
    call xalloc
    mov [rbp+ft_ps], rax
    xor r15d, r15d
.param_loop:
    cmp r15d, [rbx+FuncDecl.nparams]
    jge .params_done
    movsxd rax, r15d
    imul rax, rax, Param_size
    add rax, [rbx+FuncDecl.params]
    mov rdx, [rax+Param.type]
    mov rdi, [rbx+FuncDecl.module]
    mov rsi, r14
    call resolve_type
    mov rcx, [rbp+ft_ps]
    mov [rcx+r15*8], rax
    inc r15d
    jmp .param_loop
.params_done:
    mov rax, [rbp+ft_tparams]
    mov [rax], r13
    mov rax, [rbp+ft_params]
    mov rcx, [rbp+ft_ps]
    mov [rax], rcx
    cmp byte [rbx+FuncDecl.is_ctor], 0
    je .resolve_ret
    mov rax, r12                      ; a constructor gives its owner
    jmp .store_ret
.resolve_ret:
    mov rdi, [rbx+FuncDecl.module]
    mov rsi, r14
    mov rdx, [rbx+FuncDecl.ret]
    call resolve_type
.store_ret:
    mov rcx, [rbp+ft_ret]
    mov [rcx], rax
    UNFRAME

; ---------------------------------------------------------------------------
; functions
; ---------------------------------------------------------------------------

; ---------------------------------------------------------------------------
; static CVar *make_param(Func *f, Param *p, Type *type)    rdi = f, rsi = p, rdx = type
;   The variable standing for a parameter. A parameter of type void is an error.
;   rbx = f, r12 = p, r13 = type, r14 = v
; ---------------------------------------------------------------------------
section .rodata
str_v_fmt:          db "v_%s", 0
str_two_params:     db "two parameters are both named `%s`", 0
str_defaults_last:  db "parameters with default values must come last", 0
section .text

make_param:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov edi, CVar_size
    call xalloc
    mov r14, rax
    mov rax, [r12+Param.name]
    mov [r14+CVar.name], rax
    mov [r14+CVar.type], r13
    call next_id
    mov [r14+CVar.id], eax
    mov rax, [r12+Param.loc]
    mov [r14+CVar.loc], rax
    mov eax, [r12+Param.loc+8]
    mov [r14+CVar.loc+8], eax
    mov [r14+CVar.fn], rbx
    mov byte [r14+CVar.is_param], 1
    mov al, [r12+Param.is_ref]
    mov [r14+CVar.is_ref], al
    xor al, 1                         ; is_fixed = !is_ref
    mov [r14+CVar.is_fixed], al
    mov byte [r14+CVar.has_init], 1
    mov byte [r14+CVar.used], 1
    mov dword [r14+CVar.da], -1
    lea rdi, [str_v_fmt]
    mov rsi, [r12+Param.name]
    xor eax, eax
    call xfmt
    mov [r14+CVar.cname], rax
    cmp r13, [t_void]
    jne .out
    LOADLOC r12, Param.loc
    ERRFMT str_param_void
.out:
    mov rax, r14
    UNFRAME

; ---------------------------------------------------------------------------
; static void fill_signature(Func *f)       rdi = f
;   Gives a function its parameters (as variables, with their types), its result type
;   and its function type, from the declaration; checks the parameter names and defaults.
;   rbx = f, r12 = d, r13 = tb, r14 = pts (the parameter types), r15d = i
;   locals: k, p (the Param being looked at)
; ---------------------------------------------------------------------------
fs_k        equ -48
fs_p        equ -56

fill_signature:
    FRAME 16
    mov rbx, rdi
    mov r12, [rbx+Func.decl]
    call func_tbinds                  ; rdi = f
    mov r13, rax
    mov eax, [r12+FuncDecl.nparams]
    mov [rbx+Func.nparams], eax
    movsxd rdi, eax
    lea rdi, [rdi*8+8]
    call xalloc
    mov [rbx+Func.params], rax
    movsxd rdi, dword [r12+FuncDecl.nparams]
    lea rdi, [rdi*8+8]
    call xalloc
    mov r14, rax
    xor r15d, r15d
.loop:
    cmp r15d, [r12+FuncDecl.nparams]
    jge .done
    movsxd rax, r15d
    imul rax, rax, Param_size
    add rax, [r12+FuncDecl.params]
    mov [rbp+fs_p], rax
    mov rdx, [rax+Param.type]
    mov rdi, [r12+FuncDecl.module]
    mov rsi, r13
    call resolve_type
    mov [r14+r15*8], rax
    mov rdi, rbx
    mov rsi, [rbp+fs_p]
    mov rdx, rax
    call make_param
    mov rcx, [rbx+Func.params]
    mov [rcx+r15*8], rax
    mov qword [rbp+fs_k], 0
.dup_loop:                            ; an earlier parameter with the same name?
    mov rcx, [rbp+fs_k]
    cmp ecx, r15d
    jge .dup_done
    imul rcx, rcx, Param_size
    add rcx, [r12+FuncDecl.params]
    mov rdx, [rbp+fs_p]
    mov rax, [rdx+Param.name]
    cmp [rcx+Param.name], rax
    jne .dup_next
    LOADLOC rdx, Param.loc
    lea rdx, [str_two_params]
    mov rcx, rax
    xor eax, eax
    call error_at
.dup_next:
    inc qword [rbp+fs_k]
    jmp .dup_loop
.dup_done:
    mov rdx, [rbp+fs_p]
    cmp qword [rdx+Param.def], 0      ; a default, followed by a parameter without one
    je .next
    lea eax, [r15+1]
    cmp eax, [r12+FuncDecl.nparams]
    jge .next
    cmp qword [rdx+Param_size+Param.def], 0
    jne .next
    LOADLOC rdx, Param.loc
    ERRFMT str_defaults_last
.next:
    inc r15d
    jmp .loop
.done:
    cmp byte [r12+FuncDecl.is_ctor], 0
    je .resolve_ret
    mov rax, [rbx+Func.owner]
    jmp .have_ret
.resolve_ret:
    mov rdi, [r12+FuncDecl.module]
    mov rsi, r13
    mov rdx, [r12+FuncDecl.ret]
    call resolve_type
.have_ret:
    mov [rbx+Func.ret], rax
    mov rdi, r14
    mov esi, [r12+FuncDecl.nparams]
    mov rdx, rax
    call type_func
    mov [rbx+Func.ftype], rax
    UNFRAME

; ---------------------------------------------------------------------------
; static bool same_targs(Func *f, Type **targs, int n)    rdi = f, rsi = targs, edx = n
; ---------------------------------------------------------------------------
same_targs:
    cmp [rdi+Func.ntargs], edx
    jne .no
    mov rdi, [rdi+Func.targs]
    xor ecx, ecx
.loop:
    cmp ecx, edx
    jge .yes
    mov rax, [rdi+rcx*8]
    cmp rax, [rsi+rcx*8]
    jne .no
    inc ecx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; ---------------------------------------------------------------------------
; static Func *new_func_obj(FuncDecl *d, Type *owner, Type **targs, int n)
;   rdi = d, rsi = owner, rdx = targs, ecx = n.
;   A fresh function object with the next id, a copy of the type arguments, and put
;   at the front of the declaration's chain of instances.
;   rbx = d, r12 = owner, r13 = targs, r14d = n, r15 = f
; ---------------------------------------------------------------------------
new_func_obj:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov edi, Func_size
    call xalloc
    mov r15, rax
    mov [r15+Func.decl], rbx
    mov rax, [rbx+FuncDecl.name]
    mov [r15+Func.name], rax
    mov [r15+Func.owner], r12
    mov rax, [rbx+FuncDecl.module]
    mov [r15+Func.module], rax
    call next_id
    mov [r15+Func.id], eax
    mov dword [r15+Func.slot], -1
    mov [r15+Func.ntargs], r14d
    movsxd rdi, r14d
    lea rdi, [rdi*8+8]
    call xalloc
    mov [r15+Func.targs], rax
    xor ecx, ecx
.copy:
    cmp ecx, r14d
    jge .copied
    mov rdx, [r13+rcx*8]
    mov [rax+rcx*8], rdx
    inc ecx
    jmp .copy
.copied:
    mov rax, [rbx+FuncDecl.insts]
    mov [r15+Func.next_inst], rax
    mov [rbx+FuncDecl.insts], r15
    mov rax, r15
    UNFRAME

; ---------------------------------------------------------------------------
; Func *func_instance(FuncDecl *d, Type **targs, int n)    rdi = d, rsi = targs, edx = n
;   The instance of a (non-method) function for those type arguments: the one made
;   before, or a new one with its signature filled in, added to all_funcs and the
;   worklist.   rbx = d, r12 = targs, r13d = n, r14 = f
; ---------------------------------------------------------------------------
section .rodata
str_f_generic:      db "f_%s_%s_%d", 0
str_f_plain:        db "f_%s_%s", 0
str_x_foreign:      db "x_%s_%s%s%s", 0
str_underscore:     db "_", 0
section .text

func_instance:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov r14, [rbx+FuncDecl.insts]
.search:
    test r14, r14
    je .create
    cmp qword [r14+Func.owner], 0
    jne .next
    mov rdi, r14
    mov rsi, r12
    mov edx, r13d
    call same_targs
    test al, al
    jne .found
.next:
    mov r14, [r14+Func.next_inst]
    jmp .search
.found:
    mov rax, r14
    jmp .out
.create:
    mov rdi, rbx
    xor esi, esi
    mov rdx, r12
    mov ecx, r13d
    call new_func_obj
    mov r14, rax
    mov rax, [rbx+FuncDecl.module]
    mov rsi, [rax+Module.name]
    mov rdx, [rbx+FuncDecl.name]
    test r13d, r13d
    je .plain_name
    lea rdi, [str_f_generic]
    mov ecx, [r14+Func.id]
    xor eax, eax
    call xfmt
    jmp .have_cname
.plain_name:
    lea rdi, [str_f_plain]
    xor eax, eax
    call xfmt
.have_cname:
    mov [r14+Func.cname], rax
    cmp dword [rbx+FuncDecl.foreign], 0
    je .not_foreign
    mov rax, [rbx+FuncDecl.module]    ; x_<module>_<type>_<name> or x_<module>_<name>
    mov rsi, [rax+Module.name]
    mov rdx, [rbx+FuncDecl.recv_type]
    lea rcx, [str_empty]
    lea r8, [str_empty]
    lea r9, [str_underscore]
    test rdx, rdx
    jne .have_recv
    mov rdx, rcx                      ; no receiver type: "" and no underscore
    mov r9, rcx
.have_recv:
    mov rcx, r9
    mov r8, [rbx+FuncDecl.name]
    lea rdi, [str_x_foreign]
    xor eax, eax
    call xfmt
    mov [r14+Func.cname], rax
.not_foreign:
    mov rdi, r14
    call fill_signature
    lea rdi, [all_funcs]
    mov rsi, r14
    call vec_push8
    lea rdi, [worklist]
    mov rsi, r14
    call vec_push8
    mov rax, r14
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; Func *method_instance(Type *owner, FuncDecl *d, Type **targs, int n)
;   rdi = owner, rsi = d, rdx = targs, ecx = n.
;   The same for a method of `owner`: it also gets its `this` variable.
;   rbx = owner, r12 = d, r13 = targs, r14d = n, r15 = f   local: tv
; ---------------------------------------------------------------------------
section .rodata
str_m_fmt:          db "m_%s_%s_%d", 0
str_new:            db "new", 0
str_this:           db "this", 0
str_v_this:         db "v_this", 0
section .text

mi_tv       equ -48

method_instance:
    FRAME 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov r15, [r12+FuncDecl.insts]
.search:
    test r15, r15
    je .create
    cmp [r15+Func.owner], rbx
    jne .next
    mov rdi, r15
    mov rsi, r13
    mov edx, r14d
    call same_targs
    test al, al
    jne .found
.next:
    mov r15, [r15+Func.next_inst]
    jmp .search
.found:
    mov rax, r15
    jmp .out
.create:
    mov rdi, r12
    mov rsi, rbx
    mov rdx, r13
    mov ecx, r14d
    call new_func_obj
    mov r15, rax
    mov byte [r15+Func.is_method], 1
    mov al, [r12+FuncDecl.is_ctor]
    mov [r15+Func.is_ctor], al
    mov rax, [rbx+Type.decl]          ; cname = "m_<type>_<name or new>_<id>"
    mov rsi, [rax+TypeDecl.name]
    mov rdx, [r12+FuncDecl.name]
    cmp byte [r12+FuncDecl.is_ctor], 0
    je .have_name
    lea rdx, [str_new]
.have_name:
    mov ecx, [r15+Func.id]
    lea rdi, [str_m_fmt]
    xor eax, eax
    call xfmt
    mov [r15+Func.cname], rax
    mov edi, CVar_size                ; the `this` variable
    call xalloc
    mov [rbp+mi_tv], rax
    lea rdi, [str_this]
    call intern
    mov rcx, [rbp+mi_tv]
    mov [rcx+CVar.name], rax
    mov [rcx+CVar.type], rbx
    call next_id
    mov rcx, [rbp+mi_tv]
    mov [rcx+CVar.id], eax
    mov rax, [r12+FuncDecl.loc]
    mov [rcx+CVar.loc], rax
    mov eax, [r12+FuncDecl.loc+8]
    mov [rcx+CVar.loc+8], eax
    mov [rcx+CVar.fn], r15
    mov byte [rcx+CVar.is_this], 1
    cmp byte [r12+FuncDecl.is_ctor], 0
    sete al
    mov [rcx+CVar.is_param], al       ; is_param = !is_ctor
    cmp dword [rbx+Type.kind], TY_STRUCT
    sete al
    mov [rcx+CVar.is_ref], al         ; is_ref = owner is a struct
    mov byte [rcx+CVar.has_init], 1
    mov byte [rcx+CVar.used], 1
    mov dword [rcx+CVar.da], -1
    lea rax, [str_v_this]
    mov [rcx+CVar.cname], rax
    mov [r15+Func.this_var], rcx
    mov rdi, r15
    call fill_signature
    lea rdi, [all_funcs]
    mov rsi, r15
    call vec_push8
    lea rdi, [worklist]
    mov rsi, r15
    call vec_push8
    mov rax, r15
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; Func *new_lambda_func(FnCtx *ctx, Expr *lam)     rdi = ctx, rsi = lam
;   A function object for a lambda inside the function being checked: already in the
;   "checked" state (its body is checked in place by the caller).   rbx = ctx, r12 = f
; ---------------------------------------------------------------------------
; FnCtx (check.h) is not in layouts.inc: it holds VEC members. Its first fields:
%define FnCtx_outer     0           ; struct FnCtx *outer

section .rodata
str_lambda:         db "lambda", 0
str_lam_fmt:        db "lam_%d", 0
section .text

new_lambda_func:
    FRAME 0
    mov rbx, rdi
    mov r13, rsi
    mov edi, Func_size
    call xalloc
    mov r12, rax
    mov [r12+Func.lambda], r13
    lea rax, [str_lambda]
    mov [r12+Func.name], rax
    mov rax, [rbx+FnCtx.mod]
    mov [r12+Func.module], rax
    call next_id
    mov [r12+Func.id], eax
    mov dword [r12+Func.slot], -1
    mov byte [r12+Func.is_lambda], 1
    mov rax, [rbx+FnCtx.fn]
    mov [r12+Func.outer], rax
    mov qword [r12+Func.owner], 0
    lea rdi, [str_lam_fmt]
    mov esi, [r12+Func.id]
    xor eax, eax
    call xfmt
    mov [r12+Func.cname], rax
    mov dword [r12+Func.state], 2
    mov rax, r12
    UNFRAME

; ---------------------------------------------------------------------------
; void ensure_checked(Func *f)         rdi = f; checks the body unless that was done
; ---------------------------------------------------------------------------
ensure_checked:
    cmp dword [rdi+Func.state], 0
    jne .done
    sub rsp, 8
    call check_func
    add rsp, 8
.done:
    ret

; ---------------------------------------------------------------------------
; declared types
; ---------------------------------------------------------------------------

; ---------------------------------------------------------------------------
; Method *find_method(Type *t, const char *name)     rdi = t, rsi = name
;   The method of a struct, class or interface with that name, or NULL.
;   rbx = ti, r12 = name, r13d = i
; ---------------------------------------------------------------------------
find_method:
    push rbx
    push r12
    push r13
    mov eax, [rdi+Type.kind]
    cmp eax, TY_STRUCT
    je .ok
    cmp eax, TY_CLASS
    je .ok
    cmp eax, TY_INTERFACE
    jne .none
.ok:
    mov r12, rsi
    call type_info
    mov rbx, rax
    xor r13d, r13d
.loop:
    cmp r13d, [rbx+TypeInfo.nmethods]
    jge .none
    movsxd rax, r13d
    imul rax, rax, Method_size
    add rax, [rbx+TypeInfo.methods]
    cmp [rax+Method.name], r12
    je .out
    inc r13d
    jmp .loop
.none:
    xor eax, eax
.out:
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Field *find_field(Type *t, const char *name, int *index)   rdi = t, rsi = name, rdx = index
;   The field of a struct or class with that name, or NULL; its position goes to
;   *index when that is not NULL.   rbx = ti, r12 = name, r13d = i, r14 = index
; ---------------------------------------------------------------------------
find_field:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov eax, [rdi+Type.kind]
    cmp eax, TY_STRUCT
    je .ok
    cmp eax, TY_CLASS
    jne .none
.ok:
    mov r12, rsi
    mov r14, rdx
    call type_info
    mov rbx, rax
    xor r13d, r13d
.loop:
    cmp r13d, [rbx+TypeInfo.nfields]
    jge .none
    movsxd rax, r13d
    imul rax, rax, Field_size
    add rax, [rbx+TypeInfo.fields]
    cmp [rax+Field.name], r12
    je .found
    inc r13d
    jmp .loop
.found:
    test r14, r14
    je .out
    mov [r14], r13d
    jmp .out
.none:
    xor eax, eax
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; static void resolve_fields(Type *t, TypeInfo *ti, Field *inherited, int ninherited)
;   rdi = t, rsi = ti, rdx = inherited, ecx = ninherited.
;   Fills ti->fields: the inherited fields first, then the type's own, each with its
;   type resolved. A void field is an error; a `weak` field must be `SomeClass?` in a
;   class and is then stored as the weak cell type.
;   rbx = t, r12 = ti, r13 = d, r14 = tb, r15d = i
;   locals: f (the Field being built), fd (its FieldDecl), k, inh, ninh
; ---------------------------------------------------------------------------
rf_f        equ -88                   ; Field f (40 bytes: -88 .. -49)
rf_fd       equ -96
rf_k        equ -104
rf_inh      equ -112
rf_ninh     equ -120

section .rodata
str_dup_field:      db "`%s` already has a field named `%s`", 0
str_void_field:     db "a field cannot be `void`", 0
str_weak_class:     db "only a class can have `weak` fields", 0
str_weak_type:      db "the type of a `weak` field must be `SomeClass?`, not `%s`", 10
                    db "note: a `weak` field refers to a class instance that may be gone, and reads as `none` once it is", 0
section .text

resolve_fields:
    FRAME 80
    mov rbx, rdi
    mov r12, rsi
    mov [rbp+rf_inh], rdx
    mov [rbp+rf_ninh], rcx
    mov r13, [rbx+Type.decl]
    mov rdi, rbx
    xor esi, esi
    call type_tbinds
    mov r14, rax
    movsxd rax, dword [rbp+rf_ninh]   ; ti->fields = xalloc(sizeof(Field) * (ninherited + d->nfields + 1))
    movsxd rcx, dword [r13+TypeDecl.nfields]
    lea rdi, [rax+rcx+1]
    imul rdi, rdi, Field_size
    call xalloc
    mov [r12+TypeInfo.fields], rax
    mov rdi, rax                      ; copy the inherited fields
    mov rsi, [rbp+rf_inh]
    movsxd rcx, dword [rbp+rf_ninh]
    imul rcx, rcx, Field_size
    rep movsb
    mov eax, [rbp+rf_ninh]
    mov [r12+TypeInfo.nfields], eax
    xor r15d, r15d
.loop:
    cmp r15d, [r13+TypeDecl.nfields]
    jge .out
    movsxd rax, r15d                  ; fd = &d->fields[i]
    imul rax, rax, FieldDecl_size
    add rax, [r13+TypeDecl.fields]
    mov [rbp+rf_fd], rax
    mov qword [rbp+rf_k], 0
.dup_loop:                            ; a field of that name already (inherited or earlier)?
    mov rcx, [rbp+rf_k]
    cmp ecx, [r12+TypeInfo.nfields]
    jge .dup_done
    imul rcx, rcx, Field_size
    add rcx, [r12+TypeInfo.fields]
    mov rdx, [rbp+rf_fd]
    mov rax, [rdx+FieldDecl.name]
    cmp [rcx+Field.name], rax
    jne .dup_next
    LOADLOC rdx, FieldDecl.loc
    lea rdx, [str_dup_field]
    mov rcx, [r13+TypeDecl.name]
    mov r8, rax
    xor eax, eax
    call error_at
.dup_next:
    inc qword [rbp+rf_k]
    jmp .dup_loop
.dup_done:
    xor eax, eax                      ; Field f = { name, resolve_type(...), fd, t, fixed, private, weak }
    mov [rbp+rf_f], rax
    mov [rbp+rf_f+8], rax
    mov [rbp+rf_f+16], rax
    mov [rbp+rf_f+24], rax
    mov [rbp+rf_f+32], rax
    mov rax, [rbp+rf_fd]
    mov rdx, [rax+FieldDecl.type]
    mov rdi, [r13+TypeDecl.module]
    mov rsi, r14
    call resolve_type
    mov rcx, [rbp+rf_fd]
    mov [rbp+rf_f+Field.type], rax
    mov rdx, [rcx+FieldDecl.name]
    mov [rbp+rf_f+Field.name], rdx
    mov [rbp+rf_f+Field.decl], rcx
    mov [rbp+rf_f+Field.owner], rbx
    mov dl, [rcx+FieldDecl.is_fixed]
    mov [rbp+rf_f+Field.is_fixed], dl
    mov dl, [rcx+FieldDecl.is_private]
    mov [rbp+rf_f+Field.is_private], dl
    mov dl, [rcx+FieldDecl.is_weak]
    mov [rbp+rf_f+Field.is_weak], dl
    cmp rax, [t_void]
    jne .not_void
    mov rax, [rbp+rf_fd]
    LOADLOC rax, FieldDecl.loc
    ERRFMT str_void_field
    mov rax, [t_error]
    mov [rbp+rf_f+Field.type], rax
.not_void:
    mov rcx, [rbp+rf_fd]
    cmp byte [rcx+FieldDecl.is_weak], 0
    je .push
    mov rax, [rbp+rf_f+Field.type]
    cmp dword [rax+Type.kind], TY_ERROR
    je .push
    cmp dword [r13+TypeDecl.kind], D_CLASS
    je .is_class
    LOADLOC rcx, FieldDecl.loc
    ERRFMT str_weak_class
    jmp .push
.is_class:
    cmp dword [rax+Type.kind], TY_OPT
    jne .weak_bad
    mov rdx, [rax+Type.elem]
    cmp dword [rdx+Type.kind], TY_CLASS
    je .weak_ok
.weak_bad:
    mov rdi, rax
    call type_str
    mov rcx, rax
    mov rax, [rbp+rf_fd]
    LOADLOC rax, FieldDecl.loc
    lea rdx, [str_weak_type]
    xor eax, eax
    call error_at
    jmp .push
.weak_ok:                             ; stored as a cell emptied when the object goes
    mov rdi, rdx
    call type_weak
    mov [rbp+rf_f+Field.type], rax
    mov byte [program_uses_weak], 1
.push:
    movsxd rax, dword [r12+TypeInfo.nfields]
    imul rax, rax, Field_size
    add rax, [r12+TypeInfo.fields]
    mov rdi, rax
    lea rsi, [rbp+rf_f]
    mov ecx, Field_size / 8
    rep movsq
    inc dword [r12+TypeInfo.nfields]
    inc r15d
    jmp .loop
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; static void check_method_names(Type *t, TypeInfo *ti)    rdi = t, rsi = ti
;   A method name may not repeat, nor be that of a field.
;   rbx = t's declaration, r12 = ti, r13d = i, r14d = k, r15 = m
; ---------------------------------------------------------------------------
section .rodata
str_dup_method:     db "`%s` already has a method named `%s`", 0
str_field_method:   db "`%s` has both a field and a method named `%s`", 0
section .text

check_method_names:
    FRAME 0
    mov rbx, [rdi+Type.decl]
    mov r12, rsi
    xor r13d, r13d
.loop:
    cmp r13d, [rbx+TypeDecl.nmethods]
    jge .out
    mov rax, [rbx+TypeDecl.methods]
    mov r15, [rax+r13*8]              ; m
    xor r14d, r14d
.earlier:
    cmp r14d, r13d
    jge .fields
    mov rax, [rbx+TypeDecl.methods]
    mov rax, [rax+r14*8]
    mov rcx, [r15+FuncDecl.name]
    cmp [rax+FuncDecl.name], rcx
    jne .earlier_next
    LOADLOC r15, FuncDecl.loc
    lea rdx, [str_dup_method]
    mov rcx, [rbx+TypeDecl.name]
    mov r8, [r15+FuncDecl.name]
    xor eax, eax
    call error_at
.earlier_next:
    inc r14d
    jmp .earlier
.fields:
    xor r14d, r14d
.field_loop:
    cmp r14d, [r12+TypeInfo.nfields]
    jge .next
    movsxd rax, r14d
    imul rax, rax, Field_size
    add rax, [r12+TypeInfo.fields]
    mov rcx, [r15+FuncDecl.name]
    cmp [rax+Field.name], rcx
    jne .field_next
    LOADLOC r15, FuncDecl.loc
    lea rdx, [str_field_method]
    mov rcx, [rbx+TypeDecl.name]
    mov r8, [r15+FuncDecl.name]
    xor eax, eax
    call error_at
.field_next:
    inc r14d
    jmp .field_loop
.next:
    inc r13d
    jmp .loop
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; static bool sig_matches(Func *a, Func *b)      rdi = a, rsi = b
;   Same number of parameters, same result type, and per parameter the same type and
;   the same `ref`ness?
; ---------------------------------------------------------------------------
sig_matches:
    mov eax, [rdi+Func.nparams]
    cmp eax, [rsi+Func.nparams]
    jne .no
    mov rax, [rdi+Func.ret]
    cmp rax, [rsi+Func.ret]
    jne .no
    mov r8, [rdi+Func.params]
    mov r9, [rsi+Func.params]
    xor ecx, ecx
.loop:
    cmp ecx, [rdi+Func.nparams]
    jge .yes
    mov rax, [r8+rcx*8]
    mov rdx, [r9+rcx*8]
    mov r10, [rax+CVar.type]
    cmp r10, [rdx+CVar.type]
    jne .no
    mov r10b, [rax+CVar.is_ref]
    cmp r10b, [rdx+CVar.is_ref]
    jne .no
    inc ecx
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; ---------------------------------------------------------------------------
; static void check_value_cycle(Type *root, Type *t, int depth)
;   rdi = root, rsi = t, edx = depth.
;   Does the struct `root` hold itself by value, directly or through struct fields,
;   tuples or non-pointer optionals? Complains once per path found (to depth 40); for a
;   struct field it also changes the field's type to the error type.
;   rbx = root, r12 = t, r13d = depth, r14 = ti, r15d = i
; ---------------------------------------------------------------------------
section .rodata
str_cycle_struct:   db "the struct `%s` contains itself directly, which would need endless space", 10, "help: hold it in a list, or make it a class", 0
str_cycle_tuple:    db "the struct `%s` contains itself directly, which would need endless space", 0
str_cycle_opt:      db "the struct `%s` contains `%s?` directly, which would need endless space", 10, "help: hold it in a list, or make it a class", 0
section .text

check_value_cycle:
    FRAME 0
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    cmp r13d, 40
    jg .out
    mov eax, [r12+Type.kind]
    cmp eax, TY_STRUCT
    je .struct
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_OPT
    jne .out
    mov rdi, r12
    call type_opt_is_pointer
    test al, al
    jne .out
    mov rax, [r12+Type.elem]
    cmp rax, rbx
    jne .opt_recurse
    mov rax, [rbx+Type.decl]
    LOADLOC rax, TypeDecl.loc
    lea rdx, [str_cycle_opt]
    mov rcx, [rax+TypeDecl.name]
    mov r8, rcx
    xor eax, eax
    call error_at
    jmp .out
.opt_recurse:
    mov rdi, rbx
    mov rsi, rax
    lea edx, [r13+1]
    call check_value_cycle
    jmp .out
.tuple:
    xor r15d, r15d
.tuple_loop:
    cmp r15d, [r12+Type.nargs]
    jge .out
    mov rax, [r12+Type.args]
    mov rsi, [rax+r15*8]
    cmp rsi, rbx
    jne .tuple_recurse
    mov rax, [rbx+Type.decl]
    LOADLOC rax, TypeDecl.loc
    lea rdx, [str_cycle_tuple]
    mov rcx, [rax+TypeDecl.name]
    xor eax, eax
    call error_at
    jmp .out
.tuple_recurse:
    mov rdi, rbx
    lea edx, [r13+1]
    call check_value_cycle
    inc r15d
    jmp .tuple_loop
.struct:
    mov rdi, r12
    call type_info
    mov r14, rax
    xor r15d, r15d
.struct_loop:
    cmp r15d, [r14+TypeInfo.nfields]
    jge .out
    movsxd rax, r15d
    imul rax, rax, Field_size
    add rax, [r14+TypeInfo.fields]
    mov rsi, [rax+Field.type]
    cmp rsi, rbx
    jne .struct_recurse
    mov rax, [rbx+Type.decl]
    LOADLOC rax, TypeDecl.loc
    lea rdx, [str_cycle_struct]
    mov rcx, [rax+TypeDecl.name]
    xor eax, eax
    call error_at
    movsxd rax, r15d
    imul rax, rax, Field_size
    add rax, [r14+TypeInfo.fields]
    mov rcx, [t_error]
    mov [rax+Field.type], rcx
    jmp .out
.struct_recurse:
    mov rdi, rbx
    lea edx, [r13+1]
    call check_value_cycle
    inc r15d
    jmp .struct_loop
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; static void check_iface_conformance(Type *t, TypeInfo *ti)     rdi = t, rsi = ti
;   Every method each listed interface asks for must exist in t, with the same
;   parameters and result type.
;   rbx = t, r12 = ti, r13d = i (interface), r14d = k (its method), r15 = the interface
;   locals: it_ti (its TypeInfo), tb, sig (the interface's FuncDecl), m (t's Method), ok, a
; ---------------------------------------------------------------------------
cf_iti      equ -48
cf_tb       equ -56
cf_sig      equ -64
cf_m        equ -72
cf_ok       equ -80
cf_a        equ -88

section .rodata
str_no_method:      db "`%s` says it provides `%s` but has no method `%s`", 0
str_lists_name:     db "the interface lists `%s` here", 0
str_mismatch:       db "the method `%s` does not match the one listed in the interface `%s`", 10
                    db "help: it must take the same parameters and return the same type", 0
str_lists_it:       db "the interface lists it here", 0
section .text

check_iface_conformance:
    FRAME 56
    mov rbx, rdi
    mov r12, rsi
    xor r13d, r13d
.iface_loop:
    cmp r13d, [r12+TypeInfo.nifaces]
    jge .out
    mov rax, [r12+TypeInfo.ifaces]
    mov r15, [rax+r13*8]              ; it
    mov rdi, r15
    call type_info
    mov [rbp+cf_iti], rax
    mov rdi, r15
    xor esi, esi
    call type_tbinds
    mov [rbp+cf_tb], rax
    xor r14d, r14d
.method_loop:
    mov rax, [rbp+cf_iti]
    cmp r14d, [rax+TypeInfo.nmethods]
    jge .iface_next
    movsxd rcx, r14d
    imul rcx, rcx, Method_size
    add rcx, [rax+TypeInfo.methods]
    mov rax, [rcx+Method.decl]
    mov [rbp+cf_sig], rax
    mov rdi, rbx
    mov rsi, [rax+FuncDecl.name]
    call find_method
    mov [rbp+cf_m], rax
    test rax, rax
    je .missing
    cmp qword [rax+Method.impl], 0
    jne .have_impl
.missing:
    mov rdi, r15
    call type_str
    mov rcx, [rbx+Type.decl]
    mov r8, rax
    mov rax, [rbp+cf_sig]
    mov r9, [rax+FuncDecl.name]
    mov rax, [rcx+TypeDecl.loc]       ; error_at(t->decl->loc, fmt, t->decl->name, type_str(it), sig->name)
    mov rdi, rax
    mov esi, [rcx+TypeDecl.loc+8]
    lea rdx, [str_no_method]
    mov rcx, [rcx+TypeDecl.name]
    xor eax, eax
    call error_at
    mov rcx, [rbp+cf_sig]
    LOADLOC rcx, FuncDecl.loc
    lea rdx, [str_lists_name]
    mov rcx, [rcx+FuncDecl.name]
    xor eax, eax
    call note_at
    jmp .method_next
.have_impl:                           ; ok = same count and result type, then each parameter
    mov rcx, [rax+Method.impl]
    mov rdx, [rbp+cf_sig]
    mov dword [rbp+cf_ok], 0
    mov eax, [rcx+Func.nparams]
    cmp eax, [rdx+FuncDecl.nparams]
    jne .check_done
    mov rdi, [rdx+FuncDecl.module]
    mov rsi, [rbp+cf_tb]
    mov rdx, [rdx+FuncDecl.ret]
    call resolve_type
    mov rcx, [rbp+cf_m]
    mov rcx, [rcx+Method.impl]
    cmp rax, [rcx+Func.ret]
    jne .check_done
    mov dword [rbp+cf_ok], 1
    mov qword [rbp+cf_a], 0
.param_loop:
    mov rdx, [rbp+cf_sig]
    mov rax, [rbp+cf_a]
    cmp eax, [rdx+FuncDecl.nparams]
    jge .check_done
    imul rax, rax, Param_size
    add rax, [rdx+FuncDecl.params]    ; sig->params[a]
    mov rdx, [rax+Param.type]
    mov rdi, [rbp+cf_sig]
    mov rdi, [rdi+FuncDecl.module]
    mov rsi, [rbp+cf_tb]
    call resolve_type
    mov rcx, [rbp+cf_m]
    mov rcx, [rcx+Method.impl]
    mov rcx, [rcx+Func.params]
    mov rdx, [rbp+cf_a]
    mov rcx, [rcx+rdx*8]              ; m->impl->params[a]
    cmp rax, [rcx+CVar.type]
    jne .param_bad
    mov rdx, [rbp+cf_sig]
    mov rax, [rbp+cf_a]
    imul rax, rax, Param_size
    add rax, [rdx+FuncDecl.params]
    mov al, [rax+Param.is_ref]
    cmp al, [rcx+CVar.is_ref]
    je .param_next
.param_bad:
    mov dword [rbp+cf_ok], 0
    jmp .check_done
.param_next:
    inc qword [rbp+cf_a]
    jmp .param_loop
.check_done:
    cmp dword [rbp+cf_ok], 0
    jne .method_next
    mov rdi, r15
    call type_str
    mov rcx, [rbp+cf_sig]
    mov rcx, [rcx+FuncDecl.name]
    mov r8, rax
    mov rax, [rbp+cf_m]
    mov rax, [rax+Method.decl]
    LOADLOC rax, FuncDecl.loc
    lea rdx, [str_mismatch]
    xor eax, eax
    call error_at
    mov rcx, [rbp+cf_sig]
    LOADLOC rcx, FuncDecl.loc
    lea rdx, [str_lists_it]
    xor eax, eax
    call note_at
.method_next:
    inc r14d
    jmp .method_loop
.iface_next:
    inc r13d
    jmp .iface_loop
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; TypeInfo *type_info(Type *t)         rdi = t
;   The members of a struct, class, enum or interface, worked out the first time they
;   are asked for (state 0 -> 1 while being worked out -> 2). Types without a declaration
;   have an empty TypeInfo.
;   rbx = t, r12 = ti, r13 = d (t's declaration), r14 = tb, r15d = i
;   locals: concrete (no type placeholder left in t), ifs / all_ifs / subs (VECs of
;   Type *), parent, pi (the parent's TypeInfo), ninh (inherited methods), k, found, m,
;   case (a Case being built, for an enum), cd (its CaseDecl)
; ---------------------------------------------------------------------------
ti_concrete equ -48
ti_ifs      equ -64
ti_allifs   equ -80
ti_subs     equ -96
ti_parent   equ -104
ti_pi       equ -112
ti_ninh     equ -120
ti_k        equ -128
ti_found    equ -136
ti_m        equ -144
ti_case     equ -192                  ; Case (40 bytes: -192 .. -153)
ti_cd       equ -200

section .rodata
str_dup_case:       db "the enum `%s` already has a case named `%s`", 0
str_case_void:      db "a case cannot carry `void`", 0
str_iface_tparams:  db "a method listed in an interface cannot have its own type placeholders", 0
str_struct_super:   db "a struct can only list interfaces after `:`; `%s` is not one", 0
str_one_parent:     db "a class has at most one parent class, and it is listed first", 0
str_own_parent:     db "a class cannot be its own parent", 0
str_not_class_iface: db "`%s` is neither a class nor an interface", 0
str_own_ancestor:   db "the class `%s` is its own ancestor", 0
str_mark_override:  db "`%s` replaces a method inherited from `%s`", 10
                    db "help: if that is meant, mark it `override`; if not, give it another name", 0
str_inherited_here: db "the inherited method is declared here", 0
str_cannot_replace: db "the inherited method `%s` is private or generic and cannot be replaced", 0
str_no_parent_meth: db "`%s` is marked `override` but no parent class has a method with that name%s", 0
str_same_params:    db "`%s` must take the same parameters and return the same type as the method it overrides", 0
str_overrides_here: db "the method it overrides is declared here", 0
str_one_ctor:       db "a class can have only one constructor (there is no overloading)", 0
section .text

type_info:
    FRAME 160
    mov rbx, rdi
    cmp qword [rbx+Type.info], 0
    jne .have_info
    mov edi, TypeInfo_size
    call xalloc
    mov [rbx+Type.info], rax
.have_info:
    mov r12, [rbx+Type.info]
    cmp dword [r12+TypeInfo.state], 0
    jne .return_ti
    mov r13, [rbx+Type.decl]
    test r13, r13
    je .return_ti
    mov dword [r12+TypeInfo.state], 1
    mov rdi, rbx
    xor esi, esi
    call type_tbinds
    mov r14, rax
    mov rdi, rbx
    call type_has_param
    xor al, 1                         ; concrete = !type_has_param(t)
    movzx eax, al
    mov [rbp+ti_concrete], rax
    mov eax, [rbx+Type.kind]
    cmp eax, TY_ENUM
    je .enum
    cmp eax, TY_INTERFACE
    je .interface
    cmp eax, TY_STRUCT
    je .struct
    cmp eax, TY_CLASS
    je .class
    mov dword [r12+TypeInfo.state], 2 ; any other type has no members
    jmp .return_ti

; ---- enum: its cases, each with the fields it carries
.enum:
    mov eax, [r13+TypeDecl.ncases]
    mov [r12+TypeInfo.ncases], eax
    movsxd rdi, eax
    inc rdi
    imul rdi, rdi, Case_size
    call xalloc
    mov [r12+TypeInfo.cases], rax
    xor r15d, r15d
.enum_loop:
    cmp r15d, [r13+TypeDecl.ncases]
    jge .enum_done
    movsxd rax, r15d                  ; cd = &d->cases[i]
    imul rax, rax, CaseDecl_size
    add rax, [r13+TypeDecl.cases]
    mov [rbp+ti_cd], rax
    mov qword [rbp+ti_k], 0
.enum_dup:                            ; an earlier case with the same name?
    mov rcx, [rbp+ti_k]
    cmp ecx, r15d
    jge .enum_dup_done
    imul rcx, rcx, CaseDecl_size
    add rcx, [r13+TypeDecl.cases]
    mov rdx, [rbp+ti_cd]
    mov rax, [rdx+CaseDecl.name]
    cmp [rcx+CaseDecl.name], rax
    jne .enum_dup_next
    LOADLOC rdx, CaseDecl.loc
    lea rdx, [str_dup_case]
    mov rcx, [r13+TypeDecl.name]
    mov r8, rax
    xor eax, eax
    call error_at
.enum_dup_next:
    inc qword [rbp+ti_k]
    jmp .enum_dup
.enum_dup_done:                       ; Case c = { name, i, fields, nfields, cd }
    mov rdx, [rbp+ti_cd]
    mov rax, [rdx+CaseDecl.name]
    mov [rbp+ti_case+Case.name], rax
    mov [rbp+ti_case+Case.tag], r15   ; (r15's upper half is zero)
    mov eax, [rdx+CaseDecl.nfields]
    mov [rbp+ti_case+Case.nfields], rax
    mov [rbp+ti_case+Case.decl], rdx
    movsxd rdi, dword [rdx+CaseDecl.nfields]
    inc rdi
    imul rdi, rdi, Field_size
    call xalloc
    mov [rbp+ti_case+Case.fields], rax
    mov qword [rbp+ti_k], 0
.enum_fields:
    mov rdx, [rbp+ti_cd]
    mov rcx, [rbp+ti_k]
    cmp ecx, [rdx+CaseDecl.nfields]
    jge .enum_fields_done
    imul rcx, rcx, FieldDecl_size
    add rcx, [rdx+CaseDecl.fields]    ; &cd->fields[k]
    mov rdx, [rcx+FieldDecl.type]
    mov rdi, [r13+TypeDecl.module]
    mov rsi, r14
    call resolve_type
    cmp rax, [t_void]
    jne .enum_field_ok
    mov rdx, [rbp+ti_cd]
    mov rcx, [rbp+ti_k]
    imul rcx, rcx, FieldDecl_size
    add rcx, [rdx+CaseDecl.fields]
    LOADLOC rcx, FieldDecl.loc
    ERRFMT str_case_void
    mov rax, [t_error]
.enum_field_ok:                       ; c.fields[k] = { name, ft, &cd->fields[k], t, true, false, false }
    mov rdx, [rbp+ti_cd]
    mov rcx, [rbp+ti_k]
    imul rcx, rcx, FieldDecl_size
    add rcx, [rdx+CaseDecl.fields]
    mov rdx, [rbp+ti_k]
    imul rdx, rdx, Field_size
    add rdx, [rbp+ti_case+Case.fields]
    mov rsi, [rcx+FieldDecl.name]
    mov [rdx+Field.name], rsi
    mov [rdx+Field.type], rax
    mov [rdx+Field.decl], rcx
    mov [rdx+Field.owner], rbx
    mov byte [rdx+Field.is_fixed], 1
    inc qword [rbp+ti_k]
    jmp .enum_fields
.enum_fields_done:
    mov rdx, [rbp+ti_cd]
    cmp dword [rdx+CaseDecl.nfields], 0
    je .enum_store
    mov byte [r12+TypeInfo.has_payload], 1
.enum_store:                          ; ti->cases[i] = c
    movsxd rdi, r15d
    imul rdi, rdi, Case_size
    add rdi, [r12+TypeInfo.cases]
    lea rsi, [rbp+ti_case]
    mov ecx, Case_size / 8
    rep movsq
    inc r15d
    jmp .enum_loop
.enum_done:
    mov dword [r12+TypeInfo.state], 2
    jmp .return_ti

; ---- interface: its method signatures, numbered
.interface:
    mov eax, [r13+TypeDecl.nmethods]
    mov [r12+TypeInfo.nmethods], eax
    movsxd rdi, eax
    inc rdi
    imul rdi, rdi, Method_size
    call xalloc
    mov [r12+TypeInfo.methods], rax
    xor r15d, r15d
.iface_loop:
    cmp r15d, [r13+TypeDecl.nmethods]
    jge .iface_done
    mov rax, [r13+TypeDecl.methods]
    mov rdx, [rax+r15*8]              ; d->methods[i]
    movsxd rcx, r15d
    imul rcx, rcx, Method_size
    add rcx, [r12+TypeInfo.methods]
    mov rax, [rdx+FuncDecl.name]
    mov [rcx+Method.name], rax
    mov [rcx+Method.decl], rdx
    mov [rcx+Method.owner], rbx
    mov [rcx+Method.slot], r15d
    cmp dword [rdx+FuncDecl.ntparams], 0
    je .iface_next
    LOADLOC rdx, FuncDecl.loc
    ERRFMT str_iface_tparams
.iface_next:
    inc r15d
    jmp .iface_loop
.iface_done:
    mov rdi, rbx
    mov rsi, r12
    call check_method_names
    mov dword [r12+TypeInfo.state], 2
    jmp .return_ti

; ---- struct: fields, interfaces it lists, methods (instantiated when concrete)
.struct:
    mov rdi, rbx
    mov rsi, r12
    xor edx, edx
    xor ecx, ecx
    call resolve_fields
    mov qword [rbp+ti_ifs], 0         ; VEC(Type *) ifs = {0}
    mov qword [rbp+ti_ifs+8], 0
    xor r15d, r15d
.st_supers:
    cmp r15d, [r13+TypeDecl.nsupers]
    jge .st_supers_done
    mov rax, [r13+TypeDecl.supers]
    mov rdx, [rax+r15*8]
    mov rdi, [r13+TypeDecl.module]
    mov rsi, r14
    call resolve_type
    mov [rbp+ti_k], rax               ; s
    cmp dword [rax+Type.kind], TY_ERROR
    je .st_next
    cmp dword [rax+Type.kind], TY_INTERFACE
    je .st_push
    mov rdi, rax
    call type_str
    mov rcx, rax
    mov rax, [r13+TypeDecl.supers]
    mov rax, [rax+r15*8]
    LOADLOC rax, TypeExpr.loc
    lea rdx, [str_struct_super]
    xor eax, eax
    call error_at
    jmp .st_next
.st_push:
    lea rdi, [rbp+ti_ifs]
    mov rsi, [rbp+ti_k]
    call vec_push8
.st_next:
    inc r15d
    jmp .st_supers
.st_supers_done:
    mov rax, [rbp+ti_ifs]
    mov [r12+TypeInfo.ifaces], rax
    mov eax, [rbp+ti_ifs+Vec_len]
    mov [r12+TypeInfo.nifaces], eax
    mov eax, [r13+TypeDecl.nmethods]
    mov [r12+TypeInfo.nmethods], eax
    movsxd rdi, eax
    inc rdi
    imul rdi, rdi, Method_size
    call xalloc
    mov [r12+TypeInfo.methods], rax
    xor r15d, r15d
.st_methods:                          ; methods[i] = { name, decl, t, -1, NULL }
    cmp r15d, [r13+TypeDecl.nmethods]
    jge .st_methods_done
    mov rax, [r13+TypeDecl.methods]
    mov rdx, [rax+r15*8]
    movsxd rcx, r15d
    imul rcx, rcx, Method_size
    add rcx, [r12+TypeInfo.methods]
    mov rax, [rdx+FuncDecl.name]
    mov [rcx+Method.name], rax
    mov [rcx+Method.decl], rdx
    mov [rcx+Method.owner], rbx
    mov dword [rcx+Method.slot], -1
    inc r15d
    jmp .st_methods
.st_methods_done:
    mov rdi, rbx
    mov rsi, r12
    call check_method_names
    mov dword [r12+TypeInfo.state], 2
    cmp qword [rbp+ti_concrete], 0
    je .return_ti
    mov rdi, rbx
    mov rsi, rbx
    xor edx, edx
    call check_value_cycle
    xor r15d, r15d
.st_impls:                            ; each method without placeholders gets its instance
    cmp r15d, [r12+TypeInfo.nmethods]
    jge .st_impls_done
    mov rax, [r13+TypeDecl.methods]
    mov rsi, [rax+r15*8]
    cmp dword [rsi+FuncDecl.ntparams], 0
    jne .st_impls_next
    mov rdi, rbx
    xor edx, edx
    xor ecx, ecx
    call method_instance
    movsxd rcx, r15d
    imul rcx, rcx, Method_size
    add rcx, [r12+TypeInfo.methods]
    mov [rcx+Method.impl], rax
.st_impls_next:
    inc r15d
    jmp .st_impls
.st_impls_done:
    mov rdi, rbx
    mov rsi, r12
    call check_iface_conformance
    jmp .return_ti

; ---- class: parent, fields, interfaces, methods (inherited, overridden, new), subclass
;      list, and when concrete the method table, instances and constructor
.class:
    mov qword [rbp+ti_parent], 0
    mov qword [rbp+ti_ifs], 0
    mov qword [rbp+ti_ifs+8], 0
    xor r15d, r15d
.cl_supers:
    cmp r15d, [r13+TypeDecl.nsupers]
    jge .cl_supers_done
    mov rax, [r13+TypeDecl.supers]
    mov rdx, [rax+r15*8]
    mov rdi, [r13+TypeDecl.module]
    mov rsi, r14
    call resolve_type
    mov [rbp+ti_k], rax               ; s
    mov ecx, [rax+Type.kind]
    cmp ecx, TY_ERROR
    je .cl_next
    cmp ecx, TY_CLASS
    je .cl_class
    cmp ecx, TY_INTERFACE
    je .cl_iface
    mov rdi, rax                      ; neither a class nor an interface
    call type_str
    mov rcx, rax
    mov rax, [r13+TypeDecl.supers]
    mov rax, [rax+r15*8]
    LOADLOC rax, TypeExpr.loc
    lea rdx, [str_not_class_iface]
    xor eax, eax
    call error_at
    jmp .cl_next
.cl_iface:
    lea rdi, [rbp+ti_ifs]
    mov rsi, [rbp+ti_k]
    call vec_push8
    jmp .cl_next
.cl_class:
    test r15d, r15d
    je .cl_first
    mov rax, [r13+TypeDecl.supers]
    mov rax, [rax+r15*8]
    LOADLOC rax, TypeExpr.loc
    ERRFMT str_one_parent
    jmp .cl_next
.cl_first:
    mov rax, [rbp+ti_k]
    cmp rax, rbx
    jne .cl_set_parent
    mov rax, [r13+TypeDecl.supers]
    mov rax, [rax+r15*8]
    LOADLOC rax, TypeExpr.loc
    ERRFMT str_own_parent
    jmp .cl_next
.cl_set_parent:
    mov [rbp+ti_parent], rax
.cl_next:
    inc r15d
    jmp .cl_supers
.cl_supers_done:
    mov qword [rbp+ti_pi], 0
    mov rax, [rbp+ti_parent]
    test rax, rax
    je .cl_no_parent
    mov rdi, rax
    call type_info
    mov [rbp+ti_pi], rax
    cmp dword [rax+TypeInfo.state], 1
    jne .cl_no_parent
    LOADLOC r13, TypeDecl.loc         ; the parent is still being worked out: a cycle
    lea rdx, [str_own_ancestor]
    mov rcx, [r13+TypeDecl.name]
    xor eax, eax
    call error_at
    mov qword [rbp+ti_parent], 0
    mov qword [rbp+ti_pi], 0
.cl_no_parent:
    mov rax, [rbp+ti_parent]
    mov [r12+TypeInfo.parent], rax
    mov rdi, rbx                      ; resolve_fields(t, ti, pi ? pi->fields : NULL, pi ? pi->nfields : 0)
    mov rsi, r12
    mov rax, [rbp+ti_pi]
    xor edx, edx
    xor ecx, ecx
    test rax, rax
    je .cl_fields
    mov rdx, [rax+TypeInfo.fields]
    mov ecx, [rax+TypeInfo.nfields]
.cl_fields:
    call resolve_fields
    mov qword [rbp+ti_allifs], 0      ; all_ifs: the parent's interfaces, then the new ones
    mov qword [rbp+ti_allifs+8], 0
    mov rax, [rbp+ti_pi]
    test rax, rax
    je .cl_own_ifs
    xor r15d, r15d
.cl_parent_ifs:
    mov rax, [rbp+ti_pi]
    cmp r15d, [rax+TypeInfo.nifaces]
    jge .cl_own_ifs
    mov rax, [rax+TypeInfo.ifaces]
    mov rsi, [rax+r15*8]
    lea rdi, [rbp+ti_allifs]
    call vec_push8
    inc r15d
    jmp .cl_parent_ifs
.cl_own_ifs:
    xor r15d, r15d
.cl_own_loop:
    cmp r15d, [rbp+ti_ifs+Vec_len]
    jge .cl_ifs_done
    mov rax, [rbp+ti_ifs]
    mov rsi, [rax+r15*8]
    lea rdi, [rbp+ti_allifs]
    call vec_push8
    inc r15d
    jmp .cl_own_loop
.cl_ifs_done:
    mov rax, [rbp+ti_allifs]
    mov [r12+TypeInfo.ifaces], rax
    mov eax, [rbp+ti_allifs+Vec_len]
    mov [r12+TypeInfo.nifaces], eax
    xor eax, eax                      ; ninh = pi ? pi->nmethods : 0
    mov rcx, [rbp+ti_pi]
    test rcx, rcx
    je .cl_ninh
    mov eax, [rcx+TypeInfo.nmethods]
.cl_ninh:
    mov [rbp+ti_ninh], rax
    movsxd rdi, eax                   ; ti->methods = xalloc(sizeof(Method) * (ninh + d->nmethods + 1))
    movsxd rdx, dword [r13+TypeDecl.nmethods]
    lea rdi, [rdi+rdx+1]
    imul rdi, rdi, Method_size
    call xalloc
    mov [r12+TypeInfo.methods], rax
    mov rcx, [rbp+ti_pi]
    xor edx, edx                      ; (nvtable inherited too)
    test rcx, rcx
    je .cl_copy_methods
    mov rdi, rax                      ; the inherited methods
    mov rsi, [rcx+TypeInfo.methods]
    mov rcx, [rbp+ti_ninh]
    imul rcx, rcx, Method_size
    rep movsb
    mov rcx, [rbp+ti_pi]
    mov edx, [rcx+TypeInfo.nvtable]
.cl_copy_methods:
    mov eax, [rbp+ti_ninh]
    mov [r12+TypeInfo.nmethods], eax
    mov [r12+TypeInfo.nvtable], edx
    mov rdi, rbx
    mov rsi, r12
    call check_method_names
    xor r15d, r15d
.cl_methods:                          ; each method of the class: replaces an inherited one, or is new
    cmp r15d, [r13+TypeDecl.nmethods]
    jge .cl_methods_done
    mov rax, [r13+TypeDecl.methods]
    mov rax, [rax+r15*8]
    mov [rbp+ti_m], rax               ; m
    mov qword [rbp+ti_found], -1
    xor ecx, ecx
.cl_find:                             ; the last inherited method of that name
    cmp ecx, [rbp+ti_ninh]
    jge .cl_found_done
    movsxd rdx, ecx
    imul rdx, rdx, Method_size
    add rdx, [r12+TypeInfo.methods]
    mov rsi, [rbp+ti_m]
    mov rsi, [rsi+FuncDecl.name]
    cmp [rdx+Method.name], rsi
    jne .cl_find_next
    mov [rbp+ti_found], rcx
.cl_find_next:
    inc ecx
    jmp .cl_find
.cl_found_done:
    cmp qword [rbp+ti_found], 0
    jl .cl_new_method
    mov rsi, [rbp+ti_m]
    cmp byte [rsi+FuncDecl.is_override], 0
    jne .cl_has_override
    mov rdx, [rbp+ti_found]           ; `%s` replaces a method inherited from `%s`; mark it `override`
    imul rdx, rdx, Method_size
    add rdx, [r12+TypeInfo.methods]
    mov rdi, [rdx+Method.owner]
    call type_str
    mov r8, rax
    mov rax, [rbp+ti_m]
    LOADLOC rax, FuncDecl.loc
    mov rcx, [rax+FuncDecl.name]
    lea rdx, [str_mark_override]
    xor eax, eax
    call error_at
    mov rdx, [rbp+ti_found]           ; note_at(ti->methods[found].decl->loc, ...)
    imul rdx, rdx, Method_size
    add rdx, [r12+TypeInfo.methods]
    mov rax, [rdx+Method.decl]
    LOADLOC rax, FuncDecl.loc
    lea rdx, [str_inherited_here]
    xor eax, eax
    call note_at
.cl_has_override:
    mov rdx, [rbp+ti_found]
    imul rdx, rdx, Method_size
    add rdx, [r12+TypeInfo.methods]
    cmp dword [rdx+Method.slot], 0
    jge .cl_replace
    mov rax, [rbp+ti_m]
    LOADLOC rax, FuncDecl.loc
    lea rdx, [str_cannot_replace]
    mov rcx, [rax+FuncDecl.name]
    xor eax, eax
    call error_at
.cl_replace:
    mov rdx, [rbp+ti_found]
    imul rdx, rdx, Method_size
    add rdx, [r12+TypeInfo.methods]
    mov rsi, [rbp+ti_m]
    mov [rdx+Method.decl], rsi
    mov [rdx+Method.owner], rbx
    mov qword [rdx+Method.impl], 0
    jmp .cl_method_next
.cl_new_method:
    mov rax, [rbp+ti_m]
    cmp byte [rax+FuncDecl.is_override], 0
    je .cl_slot
    mov rdi, [rax+FuncDecl.name]      ; the closest inherited method name
    call near_start
    mov qword [rbp+ti_k], 0
.cl_near:
    mov rcx, [rbp+ti_k]
    cmp ecx, [rbp+ti_ninh]
    jge .cl_near_done
    imul rcx, rcx, Method_size
    add rcx, [r12+TypeInfo.methods]
    mov rdi, [rcx+Method.name]
    call near_try
    inc qword [rbp+ti_k]
    jmp .cl_near
.cl_near_done:
    call near_help
    mov r8, rax
    mov rax, [rbp+ti_m]
    LOADLOC rax, FuncDecl.loc
    lea rdx, [str_no_parent_meth]
    mov rcx, [rax+FuncDecl.name]
    xor eax, eax
    call error_at
.cl_slot:                             ; a vtable slot unless generic or private
    mov rsi, [rbp+ti_m]
    mov eax, -1
    cmp dword [rsi+FuncDecl.ntparams], 0
    jne .cl_have_slot
    cmp byte [rsi+FuncDecl.is_private], 0
    jne .cl_have_slot
    mov eax, [r12+TypeInfo.nvtable]
    inc dword [r12+TypeInfo.nvtable]
.cl_have_slot:
    movsxd rcx, dword [r12+TypeInfo.nmethods]
    imul rcx, rcx, Method_size
    add rcx, [r12+TypeInfo.methods]
    mov rdx, [rsi+FuncDecl.name]
    mov [rcx+Method.name], rdx
    mov [rcx+Method.decl], rsi
    mov [rcx+Method.owner], rbx
    mov [rcx+Method.slot], eax
    mov qword [rcx+Method.impl], 0
    inc dword [r12+TypeInfo.nmethods]
.cl_method_next:
    inc r15d
    jmp .cl_methods
.cl_methods_done:
    mov dword [r12+TypeInfo.state], 2
    mov rax, [rbp+ti_parent]
    test rax, rax
    je .cl_concrete
    mov qword [rbp+ti_subs], 0        ; pi->subclasses = pi->subclasses + t
    mov qword [rbp+ti_subs+8], 0
    xor r15d, r15d
.cl_subs:
    mov rax, [rbp+ti_pi]
    cmp r15d, [rax+TypeInfo.nsubclasses]
    jge .cl_subs_done
    mov rax, [rax+TypeInfo.subclasses]
    mov rsi, [rax+r15*8]
    lea rdi, [rbp+ti_subs]
    call vec_push8
    inc r15d
    jmp .cl_subs
.cl_subs_done:
    lea rdi, [rbp+ti_subs]
    mov rsi, rbx
    call vec_push8
    mov rax, [rbp+ti_pi]
    mov rcx, [rbp+ti_subs]
    mov [rax+TypeInfo.subclasses], rcx
    mov ecx, [rbp+ti_subs+Vec_len]
    mov [rax+TypeInfo.nsubclasses], ecx
.cl_concrete:
    cmp qword [rbp+ti_concrete], 0
    je .return_ti
    movsxd rdi, dword [r12+TypeInfo.nvtable]    ; ti->vtable = xalloc(sizeof(Func *) * (nvtable + 1))
    lea rdi, [rdi*8+8]
    call xalloc
    mov [r12+TypeInfo.vtable], rax
    mov rcx, [rbp+ti_pi]
    test rcx, rcx
    je .cl_vt_done
    xor edx, edx
.cl_vt_copy:                          ; the parent's table first
    cmp edx, [rcx+TypeInfo.nvtable]
    jge .cl_vt_done
    mov rsi, [rcx+TypeInfo.vtable]
    mov rsi, [rsi+rdx*8]
    mov [rax+rdx*8], rsi
    inc edx
    jmp .cl_vt_copy
.cl_vt_done:
    xor r15d, r15d
.cl_inst:                             ; instantiate the class's own non-generic methods
    cmp r15d, [r12+TypeInfo.nmethods]
    jge .cl_inst_done
    movsxd rax, r15d
    imul rax, rax, Method_size
    add rax, [r12+TypeInfo.methods]
    mov [rbp+ti_m], rax               ; &ti->methods[i]
    cmp [rax+Method.owner], rbx
    jne .cl_inst_next
    mov rcx, [rax+Method.decl]
    cmp dword [rcx+FuncDecl.ntparams], 0
    jne .cl_inst_next
    mov rdi, rbx
    mov rsi, rcx
    xor edx, edx
    xor ecx, ecx
    call method_instance
    mov rcx, [rbp+ti_m]
    mov [rcx+Method.impl], rax
    mov edx, [rcx+Method.slot]
    test edx, edx
    jl .cl_inst_next
    xor esi, esi                      ; base = (pi && slot < pi->nvtable) ? pi->vtable[slot] : NULL
    mov rdi, [rbp+ti_pi]
    test rdi, rdi
    je .cl_have_base
    cmp edx, [rdi+TypeInfo.nvtable]
    jge .cl_have_base
    mov rdi, [rdi+TypeInfo.vtable]
    movsxd rdx, edx
    mov rsi, [rdi+rdx*8]
.cl_have_base:
    test rsi, rsi
    je .cl_set_slot
    mov [rax+Func.overridden], rsi    ; m->impl->overridden = base
    mov rdx, rsi
.cl_has_over:                         ; every function down the chain has overrides
    test rdx, rdx
    je .cl_check_sig
    mov byte [rdx+Func.has_overrides], 1
    mov rdx, [rdx+Func.overridden]
    jmp .cl_has_over
.cl_check_sig:
    mov rdi, rax
    call sig_matches
    test al, al
    jne .cl_set_slot
    mov rcx, [rbp+ti_m]
    mov rdx, [rcx+Method.decl]
    LOADLOC rdx, FuncDecl.loc
    lea rdx, [str_same_params]
    mov rcx, [rcx+Method.name]
    xor eax, eax
    call error_at
    mov rcx, [rbp+ti_m]               ; base is m->impl->overridden; if (base->decl) note_at(...)
    mov rax, [rcx+Method.impl]
    mov rax, [rax+Func.overridden]
    mov rax, [rax+Func.decl]
    test rax, rax
    je .cl_set_slot
    LOADLOC rax, FuncDecl.loc
    lea rdx, [str_overrides_here]
    xor eax, eax
    call note_at
.cl_set_slot:
    mov rcx, [rbp+ti_m]
    movsxd rdx, dword [rcx+Method.slot]
    mov rax, [rcx+Method.impl]
    mov rsi, [r12+TypeInfo.vtable]
    mov [rsi+rdx*8], rax              ; ti->vtable[slot] = impl
    mov [rax+Func.slot], edx
    mov byte [rax+Func.is_virtual], 1
.cl_inst_next:
    inc r15d
    jmp .cl_inst
.cl_inst_done:
    mov eax, [r13+TypeDecl.nctors]
    mov [r12+TypeInfo.nctors], eax
    movsxd rdi, eax
    lea rdi, [rdi*8+8]
    call xalloc
    mov [r12+TypeInfo.ctors], rax
    xor r15d, r15d
.cl_ctors:
    cmp r15d, [r13+TypeDecl.nctors]
    jge .cl_ctors_done
    mov rax, [r13+TypeDecl.ctors]
    mov rsi, [rax+r15*8]
    mov rdi, rbx
    xor edx, edx
    xor ecx, ecx
    call method_instance
    mov rcx, [r12+TypeInfo.ctors]
    mov [rcx+r15*8], rax
    inc r15d
    jmp .cl_ctors
.cl_ctors_done:
    cmp dword [r13+TypeDecl.nctors], 1
    jle .cl_conform
    mov rax, [r13+TypeDecl.ctors]
    mov rax, [rax+8]
    LOADLOC rax, FuncDecl.loc
    ERRFMT str_one_ctor
.cl_conform:
    mov rdi, rbx
    mov rsi, r12
    call check_iface_conformance
.return_ti:
    mov rax, r12
    UNFRAME

; ---------------------------------------------------------------------------
; bool type_is_boxed_enum(Type *t)     rdi = t; an enum some case of which carries data
; ---------------------------------------------------------------------------
type_is_boxed_enum:
    cmp dword [rdi+Type.kind], TY_ENUM
    jne .no
    sub rsp, 8
    call type_info
    add rsp, 8
    movzx eax, byte [rax+TypeInfo.has_payload]
    ret
.no:
    xor eax, eax
    ret

; ---------------------------------------------------------------------------
; bool type_opt_is_pointer(Type *t)    rdi = t
;   Is the optional stored as a nullable pointer (strings, lists, maps, sets, functions,
;   streams, classes, Mutex, Atomic, Py, and enums with payload)?
; ---------------------------------------------------------------------------
type_opt_is_pointer:
    cmp dword [rdi+Type.kind], TY_OPT
    jne .no
    mov rdi, [rdi+Type.elem]
    mov eax, [rdi+Type.kind]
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
    cmp eax, TY_CLASS
    je .yes
    cmp eax, TY_MUTEX
    je .yes
    cmp eax, TY_ATOMIC
    je .yes
    cmp eax, TY_PY
    je .yes
    cmp eax, TY_ENUM
    je type_is_boxed_enum             ; (tail call: rdi is the element type)
.no:
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret

; ---------------------------------------------------------------------------
; bool find_case(Module *m, const char *name, const char *qual, Type *expected,
;                TypeDecl **decl, int *idx, Loc loc, bool quiet)
;   rdi = m, rsi = name, rdx = qual, rcx = expected, r8 = decl, r9 = idx;
;   loc and quiet are on the stack: loc at [rbp+16] (file and line) and [rbp+24] (column),
;   quiet at [rbp+32].
;   Finds the enum case called `name`: in the enum or module `qual` when given, else in
;   the expected enum, else in the module's (and the prelude's) enums; it must be
;   unique. On success *decl is the enum's declaration and *idx the case number.
;   Unless quiet, a failure is reported.
;   rbx = m, r12 = name, r13 = qual, r14 = a symbol / declaration, r15d = i
;   locals: expected, decl, idx, found, fidx, count, pass, k, e
; ---------------------------------------------------------------------------
fc_expected equ -48
fc_decl     equ -56
fc_idx      equ -64
fc_found    equ -72
fc_fidx     equ -80
fc_count    equ -88
fc_pass     equ -96
fc_k        equ -104
fc_e        equ -112
fc_loc      equ 16                    ; [rbp+16], [rbp+24]
fc_quiet    equ 32

section .rodata
str_enum_no_case:   db "the enum `%s` has no case `%s`%s", 0
str_declared_here:  db "`%s` is declared here", 0
str_mod_no_case:    db "the module `%s` has no enum case `%s`", 0
str_neither:        db "`%s` is neither an enum nor an imported module", 0
str_many_enums:     db "more than one enum has a case `%s`", 10, "help: say which enum is meant, as in `%s.%s`", 0
str_no_case_type:   db "there is no enum case or type named `%s`%s", 0
str_none:           db "none", 0
str_true:           db "true", 0
str_false:          db "false", 0
section .text

; FC_LOC: load the Loc argument of find_case for error_at
%macro FC_LOC 0
    mov rdi, [rbp+fc_loc]
    mov esi, [rbp+fc_loc+8]
%endmacro

find_case:
    FRAME 72
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov [rbp+fc_decl], r8
    mov [rbp+fc_idx], r9
    test rcx, rcx                     ; if (expected is T?) expected = T
    je .no_expected
    cmp dword [rcx+Type.kind], TY_OPT
    jne .no_expected
    mov rcx, [rcx+Type.elem]
.no_expected:
    mov [rbp+fc_expected], rcx
    test r13, r13
    je .unqualified
    mov rdi, rbx                      ; Enum.Case or module.Case
    mov rsi, r13
    call mod_lookup
    mov r14, rax
    test r14, r14
    je .neither
    cmp dword [r14+Sym.kind], SYM_TYPE
    jne .not_enum
    mov rax, [r14+Sym.type]
    cmp dword [rax+TypeDecl.kind], D_ENUM
    jne .not_enum
    mov r14, rax                      ; the enum's declaration
    xor r15d, r15d
.qual_cases:
    cmp r15d, [r14+TypeDecl.ncases]
    jge .enum_missing
    movsxd rax, r15d
    imul rax, rax, CaseDecl_size
    add rax, [r14+TypeDecl.cases]
    cmp [rax+CaseDecl.name], r12
    je .hit_r14
    inc r15d
    jmp .qual_cases
.enum_missing:
    cmp byte [rbp+fc_quiet], 0
    jne .false
    mov rdi, r12                      ; the closest case of that enum
    call near_start
    xor r15d, r15d
.enum_near:
    cmp r15d, [r14+TypeDecl.ncases]
    jge .enum_near_done
    movsxd rax, r15d
    imul rax, rax, CaseDecl_size
    add rax, [r14+TypeDecl.cases]
    mov rdi, [rax+CaseDecl.name]
    call near_try
    inc r15d
    jmp .enum_near
.enum_near_done:
    call near_help
    mov r9, rax
    FC_LOC
    lea rdx, [str_enum_no_case]
    mov rcx, r13
    mov r8, r12
    xor eax, eax
    call error_at
    LOADLOC r14, TypeDecl.loc
    lea rdx, [str_declared_here]
    mov rcx, r13
    xor eax, eax
    call note_at
    jmp .false
.not_enum:
    cmp dword [r14+Sym.kind], SYM_MODULE
    jne .neither
    mov rax, [r14+Sym.module]
    mov rax, [rax+Module.scope]
    mov [rbp+fc_e], rax               ; the module's scope
    mov qword [rbp+fc_k], 0
.mod_syms:
    mov rax, [rbp+fc_e]
    mov rcx, [rbp+fc_k]
    cmp ecx, [rax+ModScope_syms+Vec_len]
    jge .mod_missing
    imul rcx, rcx, Sym_size
    add rcx, [rax+ModScope_syms+Vec_data]
    cmp dword [rcx+Sym.kind], SYM_TYPE
    jne .mod_next
    mov r14, [rcx+Sym.type]
    cmp dword [r14+TypeDecl.kind], D_ENUM
    jne .mod_next
    cmp byte [rcx+Sym.is_private], 0
    jne .mod_next
    cmp byte [rcx+Sym.imported], 0
    jne .mod_next
    xor r15d, r15d
.mod_cases:
    cmp r15d, [r14+TypeDecl.ncases]
    jge .mod_next
    movsxd rax, r15d
    imul rax, rax, CaseDecl_size
    add rax, [r14+TypeDecl.cases]
    cmp [rax+CaseDecl.name], r12
    je .hit_r14
    inc r15d
    jmp .mod_cases
.mod_next:
    inc qword [rbp+fc_k]
    jmp .mod_syms
.mod_missing:
    cmp byte [rbp+fc_quiet], 0
    jne .false
    FC_LOC
    lea rdx, [str_mod_no_case]
    mov rcx, r13
    mov r8, r12
    xor eax, eax
    call error_at
    jmp .false
.neither:
    cmp byte [rbp+fc_quiet], 0
    jne .false
    FC_LOC
    lea rdx, [str_neither]
    mov rcx, r13
    xor eax, eax
    call error_at
    jmp .false
.hit_r14:                             ; *decl = r14; *idx = r15d
    mov rax, [rbp+fc_decl]
    mov [rax], r14
    mov rax, [rbp+fc_idx]
    mov [rax], r15d
    jmp .true

.unqualified:
    mov rax, [rbp+fc_expected]        ; the enum the context expects, if it has such a case
    test rax, rax
    je .search
    cmp dword [rax+Type.kind], TY_ENUM
    jne .search
    mov r14, [rax+Type.decl]
    xor r15d, r15d
.exp_cases:
    cmp r15d, [r14+TypeDecl.ncases]
    jge .search
    movsxd rax, r15d
    imul rax, rax, CaseDecl_size
    add rax, [r14+TypeDecl.cases]
    cmp [rax+CaseDecl.name], r12
    je .hit_r14
    inc r15d
    jmp .exp_cases
.search:                              ; the module's own enums, then the prelude's: exactly one must have it
    mov qword [rbp+fc_found], 0
    mov qword [rbp+fc_fidx], -1
    mov qword [rbp+fc_count], 0
    mov qword [rbp+fc_pass], 0
.pass:
    mov rax, rbx                      ; mm = pass == 0 ? m : prelude
    cmp qword [rbp+fc_pass], 0
    je .have_mm
    mov rax, [prelude]
.have_mm:
    test rax, rax
    je .pass_next
    cmp qword [rbp+fc_pass], 1
    jne .scan
    cmp rbx, [prelude]
    je .pass_next                     ; m is the prelude itself
    cmp qword [rbp+fc_found], 0
    jne .pass_next
.scan:
    mov rax, [rax+Module.scope]
    mov [rbp+fc_e], rax
    mov qword [rbp+fc_k], 0
.scan_syms:
    mov rax, [rbp+fc_e]
    mov rcx, [rbp+fc_k]
    cmp ecx, [rax+ModScope_syms+Vec_len]
    jge .pass_next
    imul rcx, rcx, Sym_size
    add rcx, [rax+ModScope_syms+Vec_data]
    cmp dword [rcx+Sym.kind], SYM_TYPE
    jne .scan_next
    mov r14, [rcx+Sym.type]
    cmp dword [r14+TypeDecl.kind], D_ENUM
    jne .scan_next
    cmp qword [rbp+fc_pass], 1
    jne .scan_cases
    cmp byte [rcx+Sym.is_private], 0
    jne .scan_next
.scan_cases:
    xor r15d, r15d
.scan_case_loop:
    cmp r15d, [r14+TypeDecl.ncases]
    jge .scan_next
    movsxd rax, r15d
    imul rax, rax, CaseDecl_size
    add rax, [r14+TypeDecl.cases]
    cmp [rax+CaseDecl.name], r12
    jne .scan_case_next
    cmp r14, [rbp+fc_found]
    je .same_enum
    inc qword [rbp+fc_count]
.same_enum:
    mov [rbp+fc_found], r14
    mov [rbp+fc_fidx], r15
.scan_case_next:
    inc r15d
    jmp .scan_case_loop
.scan_next:
    inc qword [rbp+fc_k]
    jmp .scan_syms
.pass_next:
    inc qword [rbp+fc_pass]
    cmp qword [rbp+fc_pass], 2
    jl .pass
    cmp qword [rbp+fc_count], 1
    jne .not_unique
    mov rax, [rbp+fc_decl]
    mov rcx, [rbp+fc_found]
    mov [rax], rcx
    mov rax, [rbp+fc_idx]
    mov ecx, [rbp+fc_fidx]
    mov [rax], ecx
    jmp .true
.not_unique:
    cmp byte [rbp+fc_quiet], 0
    jne .false
    cmp qword [rbp+fc_count], 1
    jg .several
    mov rdi, r12                      ; the closest case, type or reserved value
    call near_start
    mov rdi, rbx
    call near_cases
    mov rdi, rbx
    mov esi, 2
    xor edx, edx
    call near_syms
    lea rdi, [str_none]
    call near_word
    lea rdi, [str_true]
    call near_word
    lea rdi, [str_false]
    call near_word
    call near_help
    mov r8, rax
    FC_LOC
    lea rdx, [str_no_case_type]
    mov rcx, r12
    xor eax, eax
    call error_at
    jmp .false
.several:
    FC_LOC
    mov rax, [rbp+fc_found]
    lea rdx, [str_many_enums]
    mov rcx, r12
    mov r8, [rax+TypeDecl.name]
    mov r9, r12
    xor eax, eax
    call error_at
.false:
    xor eax, eax
    jmp .out
.true:
    mov eax, 1
.out:
    UNFRAME

; ---------------------------------------------------------------------------
; driver
; ---------------------------------------------------------------------------

; ---------------------------------------------------------------------------
; void check_program(const char *main_path)      rdi = main_path
;   Loads the main file and everything it imports, builds the scopes, resolves the
;   globals, instantiates every declaration the programmer wrote, then checks all the
;   function bodies (the worklist grows while that goes on). Exits with status 1 when
;   there were errors at the points where the C version does.
;   rbx = the main module, r12 = main_path, r13d = i, r14 = m, r15d = k
;   locals: base / mname, order (VEC(Module *) given to check_global_inits), ms
; ---------------------------------------------------------------------------
cp_mname    equ -48
cp_order    equ -64                   ; VEC: data, len, cap
cp_ms       equ -72
cp_path     equ -80

section .rodata
str_prelude_fmt:    db "%s/prelude.csafe", 0
str_prelude:        db "prelude", 0
str_no_lib:         db "cannot find the standard library at `%s` (set CSAFE_LIB)", 0
str_var_void:       db "a variable cannot be `void`", 0
str_globals:        db "<globals>", 0
str_init_globals:   db "cs_init_globals", 0
str_main:           db "main", 0
str_no_main:        db "the program has no `main` function", 10, "help: a program starts at `int main() { ... }`", 0
str_main_tparams:   db "`main` cannot have type placeholders", 0
str_main_shape:     db "`main` must be `int main()`, `void main()` or `int main(string[] args)`", 0
section .text

check_program:
    FRAME 48
    mov r12, rdi
    call types_init
    lea rdi, [str_prelude_fmt]
    mov rsi, [lib_dir]
    xor eax, eax
    call xfmt
    mov [rbp+cp_path], rax
    mov rdi, rax
    call file_exists
    test al, al
    jne .have_lib
    lea rdi, [str_no_lib]
    mov rsi, [lib_dir]
    xor eax, eax
    call fatal
.have_lib:
    mov rdi, [rbp+cp_path]
    lea rsi, [str_prelude]
    mov edx, 1
    call load_module
    mov [prelude], rax
    mov rdi, r12                      ; base = the part of the path after the last '/'
    mov esi, '/'
    ccall strrchr
    mov rcx, r12
    test rax, rax
    je .have_base
    lea rcx, [rax+1]
.have_base:
    mov r13, rcx                      ; base
    mov rdi, rcx
    mov esi, '.'
    ccall strrchr
    test rax, rax
    je .no_dot
    mov rsi, rax
    sub rsi, r13                      ; the length up to the last '.'
    jmp .have_len
.no_dot:
    mov rdi, r13
    ccall strlen
    mov rsi, rax
.have_len:
    mov rdi, r13
    call xstrndup
    mov [rbp+cp_mname], rax
    mov rdx, rax                      ; every character that is no letter, digit or '_' becomes '_'
.sanitize:
    movzx eax, byte [rdx]
    test al, al
    je .sanitized
    cmp al, '_'
    je .keep
    lea ecx, [rax-'0']
    cmp cl, 9
    jbe .keep
    lea ecx, [rax-'A']
    cmp cl, 25
    jbe .keep
    lea ecx, [rax-'a']
    cmp cl, 25
    jbe .keep
    mov byte [rdx], '_'
.keep:
    inc rdx
    jmp .sanitize
.sanitized:
    mov rdi, r12
    mov rsi, [rbp+cp_mname]
    xor edx, edx
    call load_module
    mov rbx, rax                      ; mainm
    cmp dword [error_count], 0        ; syntax errors: what was read is not complete,
    je .loaded                        ; so nothing is checked
    mov edi, 1
    ccall exit
.loaded:
    xor r13d, r13d
.scopes:
    cmp r13d, [modules+ModuleList.len]
    jge .scopes_done
    mov rax, [modules+ModuleList.data]
    mov rdi, [rax+r13*8]
    call build_scope
    inc r13d
    jmp .scopes
.scopes_done:
    xor r13d, r13d
.imports:
    cmp r13d, [modules+ModuleList.len]
    jge .imports_done
    mov rax, [modules+ModuleList.data]
    mov rdi, [rax+r13*8]
    call resolve_imports
    inc r13d
    jmp .imports
.imports_done:
    cmp dword [error_count], 0
    je .globals
    mov edi, 1
    ccall exit
.globals:                             ; the types of the global variables
    xor r13d, r13d
.g_modules:
    cmp r13d, [modules+ModuleList.len]
    jge .g_done
    mov rax, [modules+ModuleList.data]
    mov r14, [rax+r13*8]              ; m
    xor r15d, r15d
.g_loop:
    cmp r15d, [r14+Module.nglobals]
    jge .g_next_module
    mov rax, [r14+Module.globals]
    mov rax, [rax+r15*8]              ; the GlobalDecl
    mov rdx, [rax+GlobalDecl.type]
    mov rax, [rax+GlobalDecl.var]
    mov [rbp+cp_ms], rax              ; v
    mov rdi, r14
    xor esi, esi
    call resolve_type
    mov rcx, [rbp+cp_ms]
    mov [rcx+CVar.type], rax
    cmp rax, [t_void]
    jne .g_next
    LOADLOC rcx, CVar.loc
    ERRFMT str_var_void
    mov rcx, [rbp+cp_ms]
    mov rax, [t_error]
    mov [rcx+CVar.type], rax
.g_next:
    inc r15d
    jmp .g_loop
.g_next_module:
    inc r13d
    jmp .g_modules
.g_done:
    mov edi, Func_size                ; the pseudo function that holds the globals' initial values
    call xalloc
    mov [init_func], rax
    mov r14, rax
    lea rax, [str_globals]
    mov [r14+Func.name], rax
    lea rax, [str_init_globals]
    mov [r14+Func.cname], rax
    call next_id
    mov [r14+Func.id], eax
    mov [r14+Func.module], rbx
    mov rax, [t_void]
    mov [r14+Func.ret], rax
    mov dword [r14+Func.slot], -1
    mov dword [r14+Func.state], 2
    mov qword [rbp+cp_order], 0       ; a copy of the load order
    mov qword [rbp+cp_order+8], 0
    xor r13d, r13d
.copy_order:
    cmp r13d, [init_order+Vec_len]
    jge .order_done
    mov rax, [init_order+Vec_data]
    mov rsi, [rax+r13*8]
    lea rdi, [rbp+cp_order]
    call vec_push8
    inc r13d
    jmp .copy_order
.order_done:
    mov rdi, [init_func]
    lea rsi, [rbp+cp_order]
    call check_global_inits
    xor r13d, r13d                    ; every declaration the programmer wrote is checked, used or not
.decls:
    cmp r13d, [modules+ModuleList.len]
    jge .decls_done
    mov rax, [modules+ModuleList.data]
    mov r14, [rax+r13*8]
    cmp byte [r14+Module.is_lib], 0
    jne .decls_next
    xor r15d, r15d
.decl_types:
    cmp r15d, [r14+Module.ntypes]
    jge .decl_funcs
    mov rax, [r14+Module.types]
    mov rdi, [rax+r15*8]
    cmp dword [rdi+TypeDecl.ntparams], 0
    jne .decl_types_next
    xor esi, esi
    xor edx, edx
    call type_nominal
    mov rdi, rax
    call type_info
.decl_types_next:
    inc r15d
    jmp .decl_types
.decl_funcs:
    xor r15d, r15d
.decl_funcs_loop:
    cmp r15d, [r14+Module.nfuncs]
    jge .decls_next
    mov rax, [r14+Module.funcs]
    mov rdi, [rax+r15*8]
    cmp dword [rdi+FuncDecl.ntparams], 0
    jne .decl_funcs_next
    xor esi, esi
    xor edx, edx
    call func_instance
.decl_funcs_next:
    inc r15d
    jmp .decl_funcs_loop
.decls_next:
    inc r13d
    jmp .decls
.decls_done:
    lea rdi, [str_main]
    call intern
    mov rdi, rbx
    mov rsi, rax
    call mod_lookup_own
    mov [rbp+cp_ms], rax
    test rax, rax
    je .no_main
    cmp dword [rax+Sym.kind], SYM_FUNC
    jne .no_main
    cmp byte [rax+Sym.imported], 0
    jne .no_main
    mov rcx, [rax+Sym.func]
    cmp dword [rcx+FuncDecl.ntparams], 0
    jne .main_tparams
    mov rdi, rcx
    xor esi, esi
    xor edx, edx
    call func_instance
    mov [main_func], rax
    mov r14, rax
    mov rax, [r14+Func.ret]           ; ok = (ret is int or void) && (no parameters || one `string[]` by value)
    cmp rax, [t_int]
    je .ret_ok
    cmp rax, [t_void]
    jne .main_bad
.ret_ok:
    mov ecx, [r14+Func.nparams]
    test ecx, ecx
    je .worklist
    cmp ecx, 1
    jne .main_bad
    mov rax, [r14+Func.params]
    mov r15, [rax]
    mov rdi, [t_string]
    call type_list
    cmp [r15+CVar.type], rax
    jne .main_bad
    cmp byte [r15+CVar.is_ref], 0
    je .worklist
.main_bad:
    mov rax, [rbp+cp_ms]
    mov rax, [rax+Sym.func]
    LOADLOC rax, FuncDecl.loc
    ERRFMT str_main_shape
    jmp .worklist
.main_tparams:
    LOADLOC rcx, FuncDecl.loc
    ERRFMT str_main_tparams
    jmp .worklist
.no_main:
    mov edi, [rbx+Module.file]        ; Loc { mainm->file, 0, 0 }
    xor esi, esi
    ERRFMT str_no_main
.worklist:                            ; checking a function may add to the worklist
    xor r13d, r13d
.work_loop:
    cmp r13d, [worklist+Vec_len]
    jge .work_done
    mov rax, [worklist+Vec_data]
    mov rdi, [rax+r13*8]
    call ensure_checked
    inc r13d
    jmp .work_loop
.work_done:
    cmp dword [error_count], 0
    je .regions
    mov edi, 1
    ccall exit
.regions:
    call check_parallel_regions
    cmp dword [error_count], 0
    je .out
    mov edi, 1
    ccall exit
.out:
    UNFRAME

section .note.GNU-stack noexec

