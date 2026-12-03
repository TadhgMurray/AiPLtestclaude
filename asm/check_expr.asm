; check_expr.asm: checker, part 3 (replaces src/check_expr.c; declarations in src/check.h):
; building core expressions, conversions between types, names and captured variables,
; places that can be assigned, operators, literals and quantifiers.
;
; Conventions used in this file:
;   - System V AMD64 everywhere, also between the local helpers.
;   - "rbx = e" in a comment means that register holds that C variable. PROLOGUE n, bytes
;     (check_expr_macros.inc) saves the first n of rbx, r12, r13, r14, r15 and reserves
;     `bytes` of locals at [rsp+0 ..); EPILOGUE undoes it and returns.
;   - A Loc travels in two registers: the first 8 bytes (file | line << 32), then the
;     column (see the LOC_* macros). A StmtVec (a 16-byte VEC) is passed in two registers
;     as data, then len | cap << 32.
;   - bool results are returned as 0 or 1 in eax.

%include "layouts.inc"
%include "macros.inc"
%include "check_expr_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xfmt, error_at, note_at, intern, strcmp
extern near_start, near_help, near_syms, near_members, near_locals, member_help
extern type_str, type_is_int, type_is_float, type_is_number, type_is_signed, type_bits
extern type_opt, type_list, type_set, type_map, type_tuple, type_info, class_is_subclass
extern type_implements, type_is_ordered, type_is_hashable
extern t_error, t_void, t_bool, t_int, t_float, t_char, t_string, t_byte, t_none
extern t_empty_list, t_empty_braces, t_range, t_u64, t_f32, t_py
extern program_uses_python
extern find_field, find_method, mod_lookup, mod_lookup_own, func_instance, method_instance
extern lookup_local, new_tmp, emit, cs_new, cs_let, cs_expr, cs_assign
extern push_scope, pop_scope, declare_local, narrow_from_cond, pop_narrows, next_id
extern py_coerce, py_attr, py_from, py_binary, py_starts_in
extern check_call, check_typename, check_struct_lit, check_lambda, check_comp
extern check_parallel_comp, check_try, check_conv, tok_name, note_ctor_this_use

global ce_new, ce_var, ce_int, ce_bool, ce_str, ce_intr, ce_bin, ce_cmp, ce_not, ce_and
global field_read, ce_field, ce_index, ce_block, ce_copy, is_pure, to_tmp, stabilize_place
global place_root, place_through_object, expr_mentions, unify_types, try_coerce, coerce
global check_expr_to, check_cond, capture_by_ref, read_var, resolve_this, ctor_this_used
global require_writable, field_access, place_expr, check_place, show_expr, binary_values, check_expr

section .text

; ===========================================================================
; Building core expressions
; ===========================================================================

; CExpr *ce_new(CEKind k, Type *t, Loc loc)
;   edi = k, rsi = t, rdx:ecx = loc.   rbx = k, r12 = t, r13:r14d = loc
ce_new:
    PROLOGUE 4, 0
    mov ebx, edi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov edi, CExpr_size
    call xalloc
    mov [rax+CExpr.kind], ebx
    mov [rax+CExpr.type], r12
    mov [rax+CExpr.loc], r13
    mov [rax+CExpr.loc+8], r14d
    EPILOGUE

; CExpr *ce_var(CVar *v, Loc loc)            rdi = v, rsi:edx = loc.   rbx = v
ce_var:
    PROLOGUE 1, 0
    mov rbx, rdi
    mov ecx, edx                       ; ce_new(CE_VAR, v->type, loc)
    mov rdx, rsi
    mov rsi, [rbx+CVar.type]
    mov edi, CE_VAR
    call ce_new
    mov [rax+CExpr.var], rbx
    EPILOGUE

; CExpr *ce_int(int64_t v, Type *t, Loc loc)   rdi = v, rsi = t, rdx:ecx = loc.   rbx = v
ce_int:
    PROLOGUE 1, 0
    mov rbx, rdi
    mov edi, CE_INT
    call ce_new
    mov [rax+CExpr.ival], rbx
    EPILOGUE

; CExpr *ce_bool(bool v, Loc loc)            edi = v, rsi:edx = loc.   rbx = v
ce_bool:
    PROLOGUE 1, 0
    movzx ebx, dil
    mov ecx, edx
    mov rdx, rsi
    mov rsi, [t_bool]
    mov edi, CE_BOOL
    call ce_new
    mov [rax+CExpr.ival], rbx
    EPILOGUE

; CExpr *ce_str(const char *s, int len, Loc loc)   rdi = s, esi = len, rdx:ecx = loc
;   rbx = s, r12d = len
ce_str:
    PROLOGUE 2, 0
    mov rbx, rdi
    mov r12d, esi
    mov rsi, [t_string]
    mov edi, CE_STR
    call ce_new
    mov [rax+CExpr.sval], rbx
    mov [rax+CExpr.slen], r12d
    EPILOGUE

; CExpr *ce_intr(int op, Type *t, Loc loc, int nargs, ...)
;   The arguments are the first five integer registers (op, t, loc as two, nargs); the
;   expressions that follow are read from the variadic area like va_arg(ap, CExpr *).
;   [rbp+VA_LOCAL1] = e, r8d = i
ce_intr:
    VA_SAVE 5
    mov edi, CE_INTR                   ; e = ce_new(CE_INTR, t, loc)
    mov rsi, [rbp+VA_REGS+8]
    mov rdx, [rbp+VA_REGS+16]
    mov ecx, [rbp+VA_REGS+24]
    call ce_new
    mov [rbp+VA_LOCAL1], rax
    mov ecx, [rbp+VA_REGS]             ; e->op = op
    mov [rax+CExpr.op], ecx
    mov ecx, [rbp+VA_REGS+32]          ; e->nargs = nargs
    mov [rax+CExpr.nargs], ecx
    movsxd rdi, ecx                    ; e->args = xalloc(sizeof(CExpr *) * (nargs + 1))
    inc rdi
    shl rdi, 3
    call xalloc
    mov rdx, [rbp+VA_LOCAL1]
    mov [rdx+CExpr.args], rax
    xor r8d, r8d
.next:
    cmp r8d, [rbp+VA_REGS+32]
    jge .done
    mov ecx, [rbp+VA_AP]               ; va_arg: from the register save area while gp_offset < 48 ...
    cmp ecx, 48
    jae .stack
    mov rsi, [rbp+VA_AP+16]
    mov rax, [rsi+rcx]
    add ecx, 8
    mov [rbp+VA_AP], ecx
    jmp .got
.stack:                                ; ... then from the overflow area
    mov rsi, [rbp+VA_AP+8]
    mov rax, [rsi]
    add rsi, 8
    mov [rbp+VA_AP+8], rsi
.got:
    mov r9, [rdx+CExpr.args]
    mov [r9+r8*8], rax
    inc r8d
    jmp .next
.done:
    mov byte [rdx+CExpr.checked], 1
    mov rax, rdx
    leave
    ret

; CExpr *ce_bin(int op, CExpr *a, CExpr *b, Type *t, Loc loc)
;   edi = op, rsi = a, rdx = b, rcx = t, r8:r9d = loc.   rbx = e, r12 = t
ce_bin:
    PROLOGUE 4, 0
    mov ebx, edi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov rdx, r8                        ; e = ce_new(CE_BINOP, t, loc)
    mov ecx, r9d
    mov rsi, r14
    mov edi, CE_BINOP
    call ce_new
    mov [rax+CExpr.op], ebx
    mov [rax+CExpr.a], r12
    mov [rax+CExpr.b], r13
    mov rbx, rax
    mov rdi, r14                       ; e->checked = type_is_int(t)
    call type_is_int
    mov [rbx+CExpr.checked], al
    mov rax, rbx
    EPILOGUE

; CExpr *ce_cmp(int op, CExpr *a, CExpr *b, Loc loc)
;   edi = op, rsi = a, rdx = b, rcx:r8d = loc
ce_cmp:
    PROLOGUE 3, 0
    mov ebx, edi
    mov r12, rsi
    mov r13, rdx
    mov rdx, rcx
    mov ecx, r8d
    mov rsi, [t_bool]
    mov edi, CE_CMP
    call ce_new
    mov [rax+CExpr.op], ebx
    mov [rax+CExpr.a], r12
    mov [rax+CExpr.b], r13
    EPILOGUE

; CExpr *ce_not(CExpr *a)                    rdi = a.   rbx = a
ce_not:
    PROLOGUE 1, 0
    mov rbx, rdi
    cmp dword [rbx+CExpr.kind], CE_BOOL
    jne .make
    xor edi, edi                       ; ce_bool(!a->ival, a->loc)
    cmp qword [rbx+CExpr.ival], 0
    sete dil
    LOC_SI rbx+CExpr.loc
    call ce_bool
    EPILOGUE
.make:
    LOC_DX rbx+CExpr.loc
    mov rsi, [t_bool]
    mov edi, CE_NOT
    call ce_new
    mov [rax+CExpr.a], rbx
    EPILOGUE

; CExpr *ce_and(CExpr *a, CExpr *b)          rdi = a, rsi = b.   rbx = a, r12 = b
ce_and:
    test rdi, rdi
    jnz .have_a
    mov rax, rsi
    ret
.have_a:
    test rsi, rsi
    jnz .both
    mov rax, rdi
    ret
.both:
    PROLOGUE 2, 0
    mov rbx, rdi
    mov r12, rsi
    LOC_DX rbx+CExpr.loc
    mov rsi, [t_bool]
    mov edi, CE_AND
    call ce_new
    mov [rax+CExpr.a], rbx
    mov [rax+CExpr.b], r12
    EPILOGUE

; CExpr *field_read(CExpr *a, int index, Type *t, Loc loc)
;   Reading a field. A `weak` field holds a cell; what is read is the object, if it is
;   still there.     rdi = a, esi = index, rdx = t, rcx:r8d = loc
;   rbx = f (the CE_FIELD), r12 = t, r13:r14d = loc
field_read:
    PROLOGUE 4, 0
    mov r12, rdx
    mov r13, rcx
    mov r14d, r8d
    call ce_field                      ; f = ce_field(a, index, t, loc)   (arguments in place)
    mov rbx, rax
    cmp dword [r12+Type.kind], TY_WEAK
    jne .plain
    mov rdi, [r12+Type.elem]           ; ce_intr(I_WEAK_GET, type_opt(t->elem), loc, 1, f)
    call type_opt
    mov rsi, rax
    mov edi, I_WEAK_GET
    mov rdx, r13
    mov ecx, r14d
    mov r8d, 1
    mov r9, rbx
    xor eax, eax
    call ce_intr
    EPILOGUE
.plain:
    mov rax, rbx
    EPILOGUE

; CExpr *ce_field(CExpr *a, int index, Type *t, Loc loc)
;   rdi = a, esi = index, rdx = t, rcx:r8d = loc.   rbx = a, r12d = index
ce_field:
    PROLOGUE 2, 0
    mov rbx, rdi
    mov r12d, esi
    mov rsi, rdx                       ; ce_new(CE_FIELD, t, loc)
    mov rdx, rcx
    mov ecx, r8d
    mov edi, CE_FIELD
    call ce_new
    mov [rax+CExpr.a], rbx
    mov [rax+CExpr.index], r12d
    EPILOGUE

; CExpr *ce_index(CExpr *a, CExpr *i, Type *t, bool checked, Loc loc)
;   rdi = a, rsi = i, rdx = t, ecx = checked, r8:r9d = loc.   rbx = a, r12 = i, r13b = checked
ce_index:
    PROLOGUE 3, 0
    mov rbx, rdi
    mov r12, rsi
    movzx r13d, cl
    mov rsi, rdx                       ; ce_new(CE_INDEX, t, loc)
    mov rdx, r8
    mov ecx, r9d
    mov edi, CE_INDEX
    call ce_new
    mov [rax+CExpr.a], rbx
    mov [rax+CExpr.b], r12
    mov [rax+CExpr.checked], r13b
    EPILOGUE

; CExpr *ce_block(StmtVec stmts, CExpr *value, Type *t, Loc loc)
;   rdi = stmts.data, rsi = stmts.len | cap << 32, rdx = value, rcx = t, r8:r9d = loc
;   rbx = data, r12d = len, r13 = value
ce_block:
    PROLOGUE 3, 0
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov rsi, rcx                       ; ce_new(CE_BLOCK, t, loc)
    mov rdx, r8
    mov ecx, r9d
    mov edi, CE_BLOCK
    call ce_new
    mov [rax+CExpr.stmts], rbx
    mov [rax+CExpr.nstmts], r12d
    mov [rax+CExpr.a], r13
    EPILOGUE

; CExpr *ce_copy(CExpr *e)                   rdi = e.   rbx = e, r12 = c, r13d = i
;   A deep copy of the tree: a, b, c, then the argument list.
ce_copy:
    test rdi, rdi
    jnz .copy
    xor eax, eax
    ret
.copy:
    PROLOGUE 3, 0
    mov rbx, rdi
    mov edi, CExpr_size
    call xalloc
    mov r12, rax
    mov rdi, r12                       ; *c = *e
    mov rsi, rbx
    mov ecx, CExpr_size / 8
    rep movsq
    mov rdi, [rbx+CExpr.a]
    call ce_copy
    mov [r12+CExpr.a], rax
    mov rdi, [rbx+CExpr.b]
    call ce_copy
    mov [r12+CExpr.b], rax
    mov rdi, [rbx+CExpr.c]
    call ce_copy
    mov [r12+CExpr.c], rax
    mov eax, [rbx+CExpr.nargs]
    test eax, eax
    jz .done
    movsxd rdi, eax                    ; c->args = xalloc(sizeof(CExpr *) * nargs)
    shl rdi, 3
    call xalloc
    mov [r12+CExpr.args], rax
    xor r13d, r13d
.arg:
    cmp r13d, [rbx+CExpr.nargs]
    jge .done
    mov rax, [rbx+CExpr.args]
    mov rdi, [rax+r13*8]
    call ce_copy
    mov rcx, [r12+CExpr.args]
    mov [rcx+r13*8], rax
    inc r13d
    jmp .arg
.done:
    mov rax, r12
    EPILOGUE

; static CExpr *ce_error(Loc loc)            rdi:esi = loc
;   An integer expression of the error type, standing in for one that failed.
ce_error:
    mov rdx, rdi
    mov ecx, esi
    mov rsi, [t_error]
    mov edi, CE_INT
    jmp ce_new

; bool is_pure(CExpr *e)                     rdi = e
;   Can the expression be evaluated twice without anything observable happening?
is_pure:
.again:
    test rdi, rdi
    jz .yes
    mov eax, [rdi+CExpr.kind]
    JE_ANY eax, .yes, CE_INT, CE_FLOAT, CE_BOOL, CE_STR, CE_NONE, CE_VAR
    JE_ANY eax, .inner, CE_FIELD, CE_TUPLE_GET, CE_OPT_GET, CE_UPCAST, CE_DOWNCAST
    xor eax, eax
    ret
.inner:
    mov rdi, [rdi+CExpr.a]
    jmp .again
.yes:
    mov eax, 1
    ret

; CExpr *to_tmp(FnCtx *ctx, CExpr *e)        rdi = ctx, rsi = e
;   Evaluate once into a temporary.   rbx = ctx, r12 = e, r13 = the temporary
to_tmp:
    mov eax, [rsi+CExpr.kind]
    JE_ANY eax, .same, CE_VAR, CE_INT, CE_BOOL, CE_FLOAT
    PROLOGUE 3, 0
    mov rbx, rdi
    mov r12, rsi
    mov rsi, [r12+CExpr.type]
    call new_tmp
    mov r13, rax
    mov rdi, r13                       ; emit(ctx, cs_let(t, e, e->loc))
    mov rsi, r12
    LOC_DX r12+CExpr.loc
    call cs_let
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, r13                       ; return ce_var(t, e->loc)
    LOC_SI r12+CExpr.loc
    call ce_var
    EPILOGUE
.same:
    mov rax, rsi
    ret

; CExpr *stabilize_place(FnCtx *ctx, CExpr *p)    rdi = ctx, rsi = p
;   Make a place safe to mention twice: anything with an effect is worked out once, up
;   front.   rbx = ctx, r12 = p
stabilize_place:
    PROLOGUE 2, 0
    mov rbx, rdi
    mov r12, rsi
    mov eax, [r12+CExpr.kind]
    cmp eax, CE_VAR
    je .result
    cmp eax, CE_FIELD
    je .field
    JE_ANY eax, .index, CE_INDEX, CE_MAP_GET
    JE_ANY eax, .inner, CE_TUPLE_GET, CE_OPT_GET, CE_UPCAST, CE_DOWNCAST
    mov rdi, rbx                       ; anything else: to_tmp(ctx, p)
    mov rsi, r12
    call to_tmp
    EPILOGUE
.field:
    mov rax, [r12+CExpr.a]
    mov rdx, [rax+CExpr.type]
    cmp dword [rdx+Type.kind], TY_CLASS
    jne .inner                         ; a struct: stabilize what it is a part of
    mov rdi, rax                       ; an object: only a base with effects is saved
    call is_pure
    test eax, eax
    jnz .result
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call to_tmp
    mov [r12+CExpr.a], rax
    jmp .result
.index:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call stabilize_place
    mov [r12+CExpr.a], rax
    mov rdi, [r12+CExpr.b]
    call is_pure
    test eax, eax
    jnz .result
    mov rdi, rbx
    mov rsi, [r12+CExpr.b]
    call to_tmp
    mov [r12+CExpr.b], rax
    jmp .result
.inner:
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    call stabilize_place
    mov [r12+CExpr.a], rax
.result:
    mov rax, r12
    EPILOGUE

; CVar *place_root(CExpr *p)                 rdi = p
;   The variable a place is a part of; NULL when it goes through an object.
place_root:
.again:
    mov eax, [rdi+CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    JE_ANY eax, .inner, CE_INDEX, CE_MAP_GET, CE_TUPLE_GET, CE_OPT_GET
    xor eax, eax
    ret
.var:
    mov rax, [rdi+CExpr.var]
    ret
.field:
    mov rax, [rdi+CExpr.a]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_CLASS
    jne .inner
    xor eax, eax
    ret
.inner:
    mov rdi, [rdi+CExpr.a]
    jmp .again

; bool place_through_object(CExpr *p)        rdi = p
;   Does writing the place reach something outside the variable itself?
place_through_object:
.again:
    mov eax, [rdi+CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    JE_ANY eax, .inner, CE_INDEX, CE_MAP_GET, CE_TUPLE_GET, CE_OPT_GET
    mov eax, 1
    ret
.var:
    mov rax, [rdi+CExpr.var]
    movzx eax, byte [rax+CVar.is_global]
    ret
.field:
    mov rax, [rdi+CExpr.a]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_CLASS
    jne .inner
    mov eax, 1
    ret
.inner:
    mov rdi, [rdi+CExpr.a]
    jmp .again

; bool expr_mentions(Expr *e, const char *name)   rdi = e, rsi = name
;   Does the syntax tree mention the identifier anywhere?
;   rbx = e, r12 = name, r13d = i
expr_mentions:
    test rdi, rdi
    jz .no
    PROLOGUE 3, 0
    mov rbx, rdi
    mov r12, rsi
    cmp dword [rbx+Expr.kind], E_IDENT
    jne .parts
    cmp [rbx+Expr.name], r12
    je .yes
.parts:
    mov rdi, [rbx+Expr.a]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
    mov rdi, [rbx+Expr.b]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
    mov rdi, [rbx+Expr.c]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
    xor r13d, r13d
.items:
    cmp r13d, [rbx+Expr.nitems]
    jge .strparts
    mov rax, [rbx+Expr.items]
    test rax, rax
    jz .vals
    mov rdi, [rax+r13*8]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
.vals:
    mov rax, [rbx+Expr.vals]
    test rax, rax
    jz .items_next
    mov rdi, [rax+r13*8]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
.items_next:
    inc r13d
    jmp .items
.strparts:
    xor r13d, r13d
.part:
    cmp r13d, [rbx+Expr.nparts]
    jge .body
    imul rax, r13, StrPart_size
    add rax, [rbx+Expr.parts]
    cmp byte [rax+StrPart.is_expr], 0
    je .part_next
    mov rdi, [rax+StrPart.e]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
.part_next:
    inc r13d
    jmp .part
.body:
    mov rdi, [rbx+Expr.body_expr]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
    xor r13d, r13d
.comp:
    cmp r13d, [rbx+Expr.ncomps]
    jge .none
    imul rax, r13, CompClause_size
    add rax, [rbx+Expr.comps]
    mov rdi, [rax+CompClause.iter]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
    imul rax, r13, CompClause_size
    add rax, [rbx+Expr.comps]
    mov rdi, [rax+CompClause.cond]
    mov rsi, r12
    call expr_mentions
    test eax, eax
    jnz .yes
    inc r13d
    jmp .comp
.none:
    xor eax, eax
    EPILOGUE
.yes:
    mov eax, 1
    EPILOGUE
.no:
    xor eax, eax
    ret

; ===========================================================================
; Conversions between types
; ===========================================================================

section .rodata
s_empty:        db 0
s_fmt_nofit:    db "%lld does not fit in `%s`", 0
s_hint_conv:    db 10, "help: convert it with `%s(...)`", 0
s_hint_opt:     db 10, "note: it may be `none`", 10, "help: test it against `none` first, or give a fallback with `??`", 0
s_hint_none:    db 10, "note: `none` fits only a type that ends in `?`, such as `%s?`", 0
s_hint_void:    db 10, "note: this gives no value", 0
s_hint_func:    db 10, "help: this is a function; call it with `()` to get its value", 0
s_hint_char:    db 10, "help: a character is written between single quotes, as in `'a'`", 0
s_hint_parse:   db 10, "help: `parse_%s(...)` reads a number from text, and gives `none` when the text is not a number", 0
s_hint_float:   db "float", 0
s_hint_int:     db "int", 0
s_hint_string:  db 10, "help: convert it with `string(...)`, or put it in text, as in `", 34, "{value}", 34, "`", 0
s_hint_one:     db 10, "help: a list with one element is written `[value]`", 0
s_fmt_needs:    db "%s needs `%s`, but this is `%s`%s", 0
s_fmt_expected: db "expected `%s`, but this is `%s`%s", 0
s_cond_num:     db "%s must be a `bool`, but this is `%s`", 10, "help: a number is not a truth value, so compare it, as in `x != 0`", 0
s_cond_opt:     db "%s must be a `bool`, but this is `%s`", 10, "help: compare it with `none`, as in `x != none`", 0
s_cond_plain:   db "%s must be a `bool`, but this is `%s`", 0
section .text

; static bool int_fits(int64_t v, Type *t, bool is_u64_bits)
;   rdi = v, rsi = t, dl = is_u64_bits.  Does the literal value v fit in whole-number type t?
;   A literal written as a u64 whose top bit is set arrives as a negative v with
;   is_u64_bits true.
int_fits:
    movzx edx, dl
    mov eax, [rsi+Type.kind]
    cmp eax, TY_U64
    je .u64
    test edx, edx                      ; every other type: not for a 64-bit pattern
    jnz .no
    JE_ANY eax, .yes, TY_INT
    cmp eax, TY_I8
    je .i8
    cmp eax, TY_I16
    je .i16
    cmp eax, TY_I32
    je .i32
    cmp eax, TY_U8
    je .u8
    cmp eax, TY_U16
    je .u16
    cmp eax, TY_U32
    je .u32
.no:
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret
.u64:                                  ; is_u64_bits || v >= 0
    test edx, edx
    jnz .yes
    test rdi, rdi
    setns al
    movzx eax, al
    ret
.i8:                                   ; -128 <= v <= 127, as (v + 128) <= 255 unsigned
    lea rax, [rdi+128]
    cmp rax, 255
    jmp .below
.i16:
    lea rax, [rdi+32768]
    cmp rax, 65535
    jmp .below
.i32:
    mov rax, 0x80000000
    add rax, rdi
    mov rcx, 0xFFFFFFFF
    cmp rax, rcx
    jmp .below
.u8:
    cmp rdi, 255
    jmp .below
.u16:
    cmp rdi, 65535
    jmp .below
.u32:
    mov rcx, 0xFFFFFFFF
    cmp rdi, rcx
.below:                                ; flags from `cmp x, limit`: fits when x <= limit unsigned
    setbe al
    movzx eax, al
    ret

; static bool int_widens(Type *from, Type *to)    rdi = from, rsi = to
;   Does every value of whole-number type `from` fit in `to`?
;   rbx = from, r12 = to, r13d = bits(from), r14d = bits(to); then rbx, r12 = signedness
int_widens:
    cmp rdi, rsi
    jne .differ
    mov eax, 1
    ret
.differ:
    PROLOGUE 4, 0
    mov rbx, rdi
    mov r12, rsi
    call type_bits
    mov r13d, eax
    mov rdi, r12
    call type_bits
    mov r14d, eax
    mov rdi, rbx
    call type_is_signed
    movzx ebx, al                      ; fs
    mov rdi, r12
    call type_is_signed
    movzx r12d, al                     ; ts
    cmp ebx, r12d
    jne .mixed
    cmp r14d, r13d                     ; same signedness: tb >= fb
    setge al
    jmp .done
.mixed:
    xor eax, eax
    test ebx, ebx                      ; signed into unsigned never fits
    jnz .done
    cmp r14d, r13d                     ; unsigned into signed: tb > fb
    setg al
.done:
    movzx eax, al
    EPILOGUE

; Type *unify_types(Type *a, Type *b)        rdi = a, rsi = b
;   The one type two values can both be converted to, or NULL.
;   rbx = a, r12 = b, r13 = u / i;  parts[64] at [rsp+0 ..)
unify_types:
    cmp rdi, rsi
    jne .go
    mov rax, rdi
    ret
.go:
    PROLOGUE 3, 512
    mov rbx, rdi
    mov r12, rsi
    cmp dword [rbx+Type.kind], TY_ERROR
    je .ret_b
    cmp dword [r12+Type.kind], TY_ERROR
    je .ret_a
    cmp dword [rbx+Type.kind], TY_NONE
    jne .b_none
    cmp dword [r12+Type.kind], TY_OPT      ; a is none: b?, unless b already is
    je .ret_b
    mov rdi, r12
    jmp .opt_of
.b_none:
    cmp dword [r12+Type.kind], TY_NONE
    jne .opt_elem
    cmp dword [rbx+Type.kind], TY_OPT
    je .ret_a
    mov rdi, rbx
.opt_of:
    call type_opt
    jmp .out
.opt_elem:
    cmp dword [rbx+Type.kind], TY_OPT      ; T? with T
    jne .b_opt
    cmp [rbx+Type.elem], r12
    je .ret_a
.b_opt:
    cmp dword [r12+Type.kind], TY_OPT
    jne .ints
    cmp [r12+Type.elem], rbx
    je .ret_b
    cmp dword [rbx+Type.kind], TY_OPT      ; T? with U?
    jne .ints
    mov rdi, [rbx+Type.elem]
    mov rsi, [r12+Type.elem]
    call unify_types
    test rax, rax
    jz .out
    mov rdi, rax
    jmp .opt_of
.ints:
    mov rdi, rbx
    call type_is_int
    test al, al
    jz .numbers
    mov rdi, r12
    call type_is_int
    test al, al
    jz .numbers
    mov rdi, rbx
    mov rsi, r12
    call int_widens
    test eax, eax
    jnz .ret_b
    mov rdi, r12
    mov rsi, rbx
    call int_widens
    test eax, eax
    jnz .ret_a
    jmp .null
.numbers:
    mov rdi, rbx
    call type_is_number
    test al, al
    jz .empties
    mov rdi, r12
    call type_is_number
    test al, al
    jz .empties
    mov rax, [t_float]                 ; (a == b == f32 was settled at the start)
    jmp .out
.empties:
    mov eax, [rbx+Type.kind]
    mov edx, [r12+Type.kind]
    cmp eax, TY_EMPTY_LIST
    jne .b_empty_list
    cmp edx, TY_LIST
    je .ret_b
.b_empty_list:
    cmp edx, TY_EMPTY_LIST
    jne .braces
    cmp eax, TY_LIST
    je .ret_a
.braces:
    cmp eax, TY_EMPTY_BRACES
    jne .b_braces
    cmp edx, TY_MAP
    je .ret_b
    cmp edx, TY_SET
    je .ret_b
.b_braces:
    cmp edx, TY_EMPTY_BRACES
    jne .lists
    cmp eax, TY_MAP
    je .ret_a
    cmp eax, TY_SET
    je .ret_a
.lists:
    cmp eax, TY_LIST
    jne .classes
    cmp edx, TY_LIST
    jne .classes
    mov rdi, [rbx+Type.elem]
    mov rsi, [r12+Type.elem]
    call unify_types
    test rax, rax
    jz .out
    mov rdi, rax
    call type_list
    jmp .out
.classes:
    cmp eax, TY_CLASS
    jne .tuples
    cmp edx, TY_CLASS
    jne .tuples
    mov r13, rbx                       ; for (c = a; c; c = type_info(c)->parent)
.chain:
    test r13, r13
    jz .null
    mov rdi, r12                       ;   if (class_is_subclass(b, c)) return c
    mov rsi, r13
    call class_is_subclass
    test al, al
    jnz .ret_c
    mov rdi, r13
    call type_info
    mov r13, [rax+TypeInfo.parent]
    jmp .chain
.ret_c:
    mov rax, r13
    jmp .out
.tuples:
    cmp eax, TY_TUPLE
    jne .null
    cmp edx, TY_TUPLE
    jne .null
    mov ecx, [rbx+Type.nargs]
    cmp ecx, [r12+Type.nargs]
    jne .null
    xor r13d, r13d                     ; for (i = 0; i < a->nargs && i < 64; i++)
.part:
    cmp r13d, [rbx+Type.nargs]
    jge .tuple
    cmp r13d, 64
    jge .tuple
    mov rax, [rbx+Type.args]
    mov rdi, [rax+r13*8]
    mov rax, [r12+Type.args]
    mov rsi, [rax+r13*8]
    call unify_types
    mov [rsp+r13*8], rax
    test rax, rax
    jz .out
    inc r13d
    jmp .part
.tuple:
    mov rdi, rsp
    mov esi, [rbx+Type.nargs]
    call type_tuple
    jmp .out
.null:
    xor eax, eax
    jmp .out
.ret_a:
    mov rax, rbx
    jmp .out
.ret_b:
    mov rax, r12
.out:
    EPILOGUE

; static CExpr *coerce_parts(FnCtx *ctx, CExpr *e, Type *to, CEKind kind)
;   The part of try_coerce shared by the four literal collections (list, set, map, tuple):
;   a new literal of type `to` whose parts are the parts of e converted to the type each
;   one needs; NULL if one of them does not convert exactly.
;   rdi = ctx, rsi = e, rdx = to, ecx = kind.
;   rbx = ctx, r12 = e, r13 = to, r14d = kind, r15 = c;  [rsp] = i, [rsp+8] = wanted type
coerce_parts:
    PROLOGUE 5, 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov edi, r14d                      ; c = ce_new(kind, to, e->loc)
    mov rsi, r13
    LOC_DX r12+CExpr.loc
    call ce_new
    mov r15, rax
    mov eax, [r12+CExpr.nargs]         ; c->nargs = e->nargs
    mov [r15+CExpr.nargs], eax
    movsxd rdi, eax                    ; c->args = xalloc(sizeof(CExpr *) * (nargs + 1))
    inc rdi
    shl rdi, 3
    call xalloc
    mov [r15+CExpr.args], rax
    mov dword [rsp], 0
.part:
    mov eax, [rsp]
    cmp eax, [r12+CExpr.nargs]
    jge .ok
    cmp r14d, CE_TUPLE                 ; the type part i must have
    je .tuple
    cmp r14d, CE_MAP
    je .map
    mov rdx, [r13+Type.elem]
    jmp .have
.map:                                  ; keys at even positions, values at odd ones
    test al, 1
    jnz .map_val
    mov rdx, [r13+Type.elem]
    jmp .have
.map_val:
    mov rdx, [r13+Type.val]
    jmp .have
.tuple:
    mov rcx, [r13+Type.args]
    mov rdx, [rcx+rax*8]
.have:
    mov [rsp+8], rdx
    mov rcx, [r12+CExpr.args]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    call try_coerce
    mov rcx, [r15+CExpr.args]
    mov edx, [rsp]
    mov [rcx+rdx*8], rax
    test rax, rax
    jz .fail
    mov rdx, [rsp+8]
    cmp [rax+CExpr.type], rdx
    jne .fail
    inc dword [rsp]
    jmp .part
.ok:
    mov rax, r15
    EPILOGUE
.fail:
    xor eax, eax
    EPILOGUE

; CExpr *try_coerce(FnCtx *ctx, CExpr *e, Type *to)    rdi = ctx, rsi = e, rdx = to
;   e converted to type `to` if that can be done without losing anything; NULL if not.
;   rbx = ctx, r12 = e, r13 = to, r14 = from (e's type); r15d = a kind for .mk / .mk_a
try_coerce:
    PROLOGUE 5, 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, [r12+CExpr.type]
    cmp r14, r13
    je .ret_e
    cmp dword [r14+Type.kind], TY_ERROR
    je .ret_e
    cmp dword [r13+Type.kind], TY_ERROR
    je .ret_e
    cmp dword [r13+Type.kind], TY_PARAM
    je .ret_e
    cmp dword [r14+Type.kind], TY_PY       ; copied across, and tested coming back
    je .py
    cmp dword [r13+Type.kind], TY_PY
    je .py
    cmp dword [r13+Type.kind], TY_WEAK
    je .weak
    ; --- literals take the type that is wanted
    cmp dword [r12+CExpr.kind], CE_INT
    jne .float_lit
    mov rdi, r14
    call type_is_int
    test al, al
    jz .float_lit
    mov rdi, r13
    call type_is_int
    test al, al
    jnz .int_to_int
    mov rdi, r13
    call type_is_float
    test al, al
    jz .float_lit
    mov edi, CE_FLOAT                  ; an integer literal as a floating-point one
    mov rsi, r13
    LOC_DX r12+CExpr.loc
    call ce_new
    mov rcx, [r12+CExpr.ival]
    cmp r14, [t_u64]
    jne .signed
    test rcx, rcx
    js .unsigned_big
.signed:
    cvtsi2sd xmm0, rcx
    jmp .store_fval
.unsigned_big:                         ; (double)(uint64_t): halve, keep the low bit, double again
    mov rdx, rcx
    shr rcx, 1
    and edx, 1
    or rcx, rdx
    cvtsi2sd xmm0, rcx
    addsd xmm0, xmm0
.store_fval:
    movsd [rax+CExpr.fval], xmm0
    jmp .out
.int_to_int:
    xor edx, edx                       ; is_u64_bits = from == t_u64 && e->ival < 0
    cmp r14, [t_u64]
    jne .fits
    cmp qword [r12+CExpr.ival], 0
    jge .fits
    mov edx, 1
.fits:
    mov rdi, [r12+CExpr.ival]
    mov rsi, r13
    call int_fits
    test eax, eax
    jz .null
    mov rdi, [r12+CExpr.ival]
    mov rsi, r13
    LOC_DX r12+CExpr.loc
    call ce_int
    jmp .out
.float_lit:
    cmp dword [r12+CExpr.kind], CE_FLOAT
    jne .widen
    mov rdi, r13
    call type_is_float
    test al, al
    jz .widen
    mov edi, CE_FLOAT
    mov rsi, r13
    LOC_DX r12+CExpr.loc
    call ce_new
    mov rcx, [r12+CExpr.fval]
    mov [rax+CExpr.fval], rcx
    jmp .out
    ; --- whole numbers and floats that widen
.widen:
    mov rdi, r14
    call type_is_int
    movzx r15d, al                     ; r15d = type_is_int(from)
    test r15d, r15d
    jz .to_float
    mov rdi, r13
    call type_is_int
    test al, al
    jz .to_float
    mov rdi, r14
    mov rsi, r13
    call int_widens
    test eax, eax
    jz .to_float
    mov r15d, CE_CONV
    jmp .mk_a
.to_float:                             ; a whole number or an f32 into float, a small one into f32
    cmp r13, [t_float]
    jne .to_f32
    test r15d, r15d
    jnz .conv
    cmp r14, [t_f32]
    je .conv
    jmp .nominal
.to_f32:
    cmp r13, [t_f32]
    jne .nominal
    test r15d, r15d
    jz .nominal
    mov rdi, r14
    call type_bits
    cmp eax, 16
    jg .nominal
.conv:
    mov r15d, CE_CONV
    jmp .mk_a
    ; --- none, empty collections, optionals, classes, interfaces
.nominal:
    mov eax, [r14+Type.kind]
    mov edx, [r13+Type.kind]
    cmp eax, TY_NONE
    jne .empty_list
    cmp edx, TY_OPT
    jne .empty_list
    mov r15d, CE_NONE
    jmp .mk
.empty_list:
    cmp eax, TY_EMPTY_LIST
    jne .empty_braces
    cmp edx, TY_LIST
    jne .empty_braces
    mov r15d, CE_LIST
    jmp .mk
.empty_braces:
    cmp eax, TY_EMPTY_BRACES
    jne .to_opt
    cmp edx, TY_MAP
    jne .braces_set
    mov r15d, CE_MAP
    jmp .mk
.braces_set:
    cmp edx, TY_SET
    jne .to_opt
    mov r15d, CE_SET
    jmp .mk
.to_opt:
    cmp edx, TY_OPT
    jne .classes
    mov rdi, rbx                       ; inner = try_coerce(ctx, e, to->elem)
    mov rsi, r12
    mov rdx, [r13+Type.elem]
    call try_coerce
    test rax, rax
    jz .out
    mov rdx, [r13+Type.elem]
    cmp [rax+CExpr.type], rdx
    jne .null
    mov r15, rax
    mov edi, CE_OPT_WRAP
    mov rsi, r13
    LOC_DX r12+CExpr.loc
    call ce_new
    mov [rax+CExpr.a], r15
    jmp .out
.classes:
    mov eax, [r14+Type.kind]
    mov edx, [r13+Type.kind]
    cmp eax, TY_CLASS
    jne .iface
    cmp edx, TY_CLASS
    jne .iface
    mov rdi, r14
    mov rsi, r13
    call class_is_subclass
    test al, al
    jz .iface
    mov r15d, CE_UPCAST
    jmp .mk_a
.iface:
    cmp dword [r13+Type.kind], TY_INTERFACE
    jne .literals
    mov rdi, r14
    mov rsi, r13
    call type_implements
    test al, al
    jz .literals
    mov r15d, CE_TO_IFACE
    jmp .mk_a
    ; --- a literal collection whose parts convert
.literals:
    mov eax, [r12+CExpr.kind]
    mov edx, [r13+Type.kind]
    cmp eax, CE_LIST
    jne .lit_set
    cmp edx, TY_LIST
    jne .lit_set
    mov ecx, CE_LIST
    jmp .parts
.lit_set:
    cmp eax, CE_SET
    jne .lit_map
    cmp edx, TY_SET
    jne .lit_map
    mov ecx, CE_SET
    jmp .parts
.lit_map:
    cmp eax, CE_MAP
    jne .lit_tuple
    cmp edx, TY_MAP
    jne .lit_tuple
    mov ecx, CE_MAP
    jmp .parts
.lit_tuple:
    cmp eax, CE_TUPLE
    jne .null
    cmp edx, TY_TUPLE
    jne .null
    mov ecx, [r12+CExpr.nargs]
    cmp ecx, [r13+Type.nargs]
    jne .null
    mov ecx, CE_TUPLE
.parts:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call coerce_parts
    jmp .out
.py:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call py_coerce
    jmp .out
.weak:                                 ; a weak field holds the cell for a T? object
    mov rdi, [r13+Type.elem]
    call type_opt
    mov rdx, rax
    mov rdi, rbx
    mov rsi, r12
    call try_coerce
    test rax, rax
    jz .out
    mov r9, rax
    mov edi, I_WEAK_NEW
    mov rsi, r13
    LOC_DX r12+CExpr.loc
    mov r8d, 1
    xor eax, eax
    call ce_intr
    jmp .out
.mk_a:                                 ; a node of kind r15d of type `to` over e
    mov edi, r15d
    mov rsi, r13
    LOC_DX r12+CExpr.loc
    call ce_new
    mov [rax+CExpr.a], r12
    jmp .out
.mk:                                   ; a bare node of kind r15d of type `to`
    mov edi, r15d
    mov rsi, r13
    LOC_DX r12+CExpr.loc
    call ce_new
    jmp .out
.null:
    xor eax, eax
    jmp .out
.ret_e:
    mov rax, r12
.out:
    EPILOGUE

; CExpr *coerce(FnCtx *ctx, CExpr *e, Type *to, Loc loc, const char *what)
;   rdi = ctx, rsi = e, rdx = to, rcx:r8d = loc, r9 = what.
;   e converted to `to`, or an error message and an error expression.
;   rbx = e, r12 = to, r13 = what, r14:r15d = loc; [rsp] = hint (a stack argument)
coerce:
    test rdx, rdx
    jnz .go
    mov rax, rsi
    ret
.go:
    PROLOGUE 5, 16
    mov rbx, rsi
    mov r12, rdx
    mov r13, r9
    mov r14, rcx
    mov r15d, r8d
    call try_coerce                    ; (arguments still in place)
    test rax, rax
    jnz .out
    lea rax, [s_empty]
    mov [rsp], rax                     ; hint = ""
    ; --- a literal that does not fit
    cmp dword [rbx+CExpr.kind], CE_INT
    jne .hints
    mov rdi, [rbx+CExpr.type]
    call type_is_int
    test al, al
    jz .hints
    mov rdi, r12
    call type_is_int
    test al, al
    jz .hints
    mov rdi, r12
    call type_str
    mov rdi, r14
    mov esi, r15d
    lea rdx, [s_fmt_nofit]
    mov rcx, [rbx+CExpr.ival]
    mov r8, rax
    xor eax, eax
    call error_at
    jmp .fail
.hints:
    mov rdi, [rbx+CExpr.type]
    call type_is_number
    test al, al
    jz .opt_hint
    mov rdi, r12
    call type_is_number
    test al, al
    jz .opt_hint
    mov rdi, r12                       ; hint = xfmt("\nhelp: convert it with `%s(...)`", type_str(to))
    call type_str
    lea rdi, [s_hint_conv]
    mov rsi, rax
    xor eax, eax
    call xfmt
    mov [rsp], rax
    jmp .report
.opt_hint:
    mov rax, [rbx+CExpr.type]
    cmp dword [rax+Type.kind], TY_OPT
    jne .none_hint
    cmp [rax+Type.elem], r12
    jne .none_hint
    lea rax, [s_hint_opt]
    mov [rsp], rax
    jmp .report
.none_hint:
    cmp dword [rax+Type.kind], TY_NONE
    jne .void_hint
    mov rdi, r12                       ; hint = xfmt("\nnote: `none` fits only a type that ends in `?`, such as `%s?`", type_str(to))
    call type_str
    lea rdi, [s_hint_none]
    mov rsi, rax
    xor eax, eax
    call xfmt
    mov [rsp], rax
    jmp .report
.void_hint:                            ; rax = from
    lea rcx, [s_hint_void]
    cmp rax, [t_void]
    je .set_hint
    cmp dword [rax+Type.kind], TY_FUNC ; a function that takes nothing and gives a `to`
    jne .char_hint
    cmp dword [rax+Type.nargs], 0
    jne .char_hint
    cmp [rax+Type.ret], r12
    jne .char_hint
    lea rcx, [s_hint_func]
    jmp .set_hint
.char_hint:
    cmp rax, [t_string]
    jne .string_hint
    lea rcx, [s_hint_char]
    cmp r12, [t_char]
    je .set_hint
    mov rdi, r12                       ; text to a number, unless the text is written out
    call type_is_number
    test al, al
    jz .string_hint
    cmp dword [rbx+CExpr.kind], CE_STR
    je .string_hint
    mov rdi, r12
    call type_is_float
    lea rsi, [s_hint_float]
    lea rcx, [s_hint_int]
    test al, al
    cmovz rsi, rcx
    lea rdi, [s_hint_parse]            ; hint = xfmt("\nhelp: `parse_%s(...)` reads ...", "float" or "int")
    xor eax, eax
    call xfmt
    mov [rsp], rax
    jmp .report
.string_hint:
    lea rcx, [s_hint_string]
    cmp r12, [t_string]
    je .set_hint
    cmp dword [r12+Type.kind], TY_LIST ; one value where a list of them is wanted
    jne .report
    mov rax, [rbx+CExpr.type]
    cmp [r12+Type.elem], rax
    jne .report
    lea rcx, [s_hint_one]
.set_hint:
    mov [rsp], rcx
.report:
    mov rdi, r12                       ; type_str(to), type_str(from) into r12.. kept in rcx/r8/r9
    call type_str
    mov [rsp+8], rax                   ; [rsp+8] = type_str(to)
    mov rax, [rbx+CExpr.type]
    mov rdi, rax
    call type_str
    mov r8, [rsp+8]                    ; to
    mov r9, rax                        ; from
    mov rdi, r14
    mov esi, r15d
    test r13, r13
    jz .no_what
    lea rdx, [s_fmt_needs]             ; "%s needs `%s`, but this is `%s`%s"
    mov rcx, r13
    xor eax, eax
    call error_at
    jmp .fail
.no_what:
    lea rdx, [s_fmt_expected]          ; "expected `%s`, but this is `%s`%s": to, from, hint
    mov rcx, r8
    mov r8, r9
    mov r9, [rsp]
    xor eax, eax
    call error_at
.fail:
    mov rdi, r14
    mov esi, r15d
    call ce_error
.out:
    EPILOGUE

; CExpr *check_expr_to(FnCtx *ctx, Expr *e, Type *to, const char *what)
;   rdi = ctx, rsi = e, rdx = to, rcx = what.   rbx = ctx, r12 = e, r13 = to, r14 = what
check_expr_to:
    PROLOGUE 4, 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    call check_expr                    ; (arguments still in place: ctx, e, expected = to)
    mov rsi, rax                       ; coerce(ctx, c, to, e->loc, what)
    mov rdi, rbx
    mov rdx, r13
    LOC_CX r12+Expr.loc
    mov r9, r14
    call coerce
    EPILOGUE

; CExpr *check_cond(FnCtx *ctx, Expr *e, const char *what)    rdi = ctx, rsi = e, rdx = what
;   A condition: it must be a bool.   rbx = ctx, r12 = e, r13 = what, r14 = c;  [rsp] = format
check_cond:
    PROLOGUE 4, 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rdx, [t_bool]
    call check_expr
    mov r14, rax
    mov rcx, [r14+CExpr.type]
    cmp rcx, [t_bool]
    je .ret_c
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret_c
    cmp dword [rcx+Type.kind], TY_PY       ; Python's own idea of true and false
    jne .report
    mov rdi, rbx
    mov rsi, r14
    mov rdx, [t_bool]
    call py_coerce
    EPILOGUE
.report:
    mov rdi, rcx
    call type_is_number
    test al, al
    lea rax, [s_cond_num]
    jnz .say
    mov rcx, [r14+CExpr.type]
    cmp dword [rcx+Type.kind], TY_OPT
    lea rax, [s_cond_opt]
    je .say
    lea rax, [s_cond_plain]
.say:
    mov [rsp], rax                     ; the format, kept across the call
    mov rdi, [r14+CExpr.type]
    call type_str
    mov r8, rax
    mov rdx, [rsp]
    mov rcx, r13
    LOC_DI r12+Expr.loc
    xor eax, eax
    call error_at
    mov edi, 1                         ; return ce_bool(true, e->loc)
    LOC_SI r12+Expr.loc
    call ce_bool
    EPILOGUE
.ret_c:
    mov rax, r14
    EPILOGUE

; ===========================================================================
; Names: variables, captures, `this`, fields of `this`
; ===========================================================================

section .rodata
s_c_name:       db "c_%s_%d", 0
s_this_early:   db "the object cannot be used here: its field `%s` has no value yet", 10, "note: a constructor must give every field a value before it calls a method of the object, hands `this` on, or makes a function that uses it", 0
s_this:         db "this", 0
s_result:       db "result", 0
s_print:        db "print", 0
s_len:          db "len", 0
s_write:        db "write", 0
s_global_early: db "the global `%s` is used here before its own starting value is set", 10, "note: a global's starting value may use only the globals declared before it", 0
s_no_value:     db "`%s` may not have a value yet here", 10, "note: a variable must be given a value on every path before it is used", 0
s_no_value_decl: db "`%s` is declared here without a value", 0
s_priv_field:   db "the field `%s` is private to `%s`", 0
s_ctor_field:   db "the field `%s` has no value yet at this point in the constructor", 0
s_generic_val:  db "`%s` works for any type, so it cannot be used as a value directly", 10, "help: wrap it in a lambda", 0
s_ref_val:      db "`%s` has a `ref` parameter and cannot be used as a value", 0
s_is_module:    db "`%s` is a module, not a value", 10, "help: use something from it, as in `%s.name`", 0
s_is_method:    db "`%s` is a method, not a value", 10, "help: call it with `(...)`, or wrap it in a lambda to use it as a value", 0
s_builtin:      db "`%s` is built in and can only be called", 10, "help: wrap it in a lambda to use it as a value", 0
s_no_name:      db "there is no variable or function named `%s` here%s", 0
section .text

; static void vec_push_ptr(VEC *v, void *x)       rdi = v, rsi = x
;   vec_push for a vector of pointers: grows to 8, then doubles, with xgrow.
;   rbx = v, r12 = x, r13d = new capacity
vec_push_ptr:
    PROLOGUE 3, 0
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx+Vec_len]
    cmp eax, [rbx+Vec_cap]
    jne .room
    mov r13d, [rbx+Vec_cap]
    add r13d, r13d
    jnz .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx+Vec_data]
    mov esi, [rbx+Vec_cap]
    shl rsi, 3
    mov edx, r13d
    shl rdx, 3
    call xgrow
    mov [rbx+Vec_data], rax
    mov [rbx+Vec_cap], r13d
.room:
    movsxd rax, dword [rbx+Vec_len]
    mov rdx, [rbx+Vec_data]
    mov [rdx+rax*8], r12
    inc dword [rbx+Vec_len]
    EPILOGUE

; Definite assignment bits. FnCtx.flow.assigned / .maybe are four qwords each; slot `da` of
; a variable is bit da % 64 of word da / 64. rdi = the FnCtx, esi = da (never negative).
; The three helpers change only rax, rcx, rdx, rsi.

; static bool da_is_assigned(FnCtx *c, int da)
da_is_assigned:
    mov ecx, esi
    shr esi, 6
    mov rax, [rdi+FnCtx.flow+Flow.assigned+rsi*8]
    shr rax, cl
    and eax, 1
    ret

; static void da_set_assigned(FnCtx *c, int da)
da_set_assigned:
    mov ecx, esi
    shr esi, 6
    mov eax, 1
    shl rax, cl
    or [rdi+FnCtx.flow+Flow.assigned+rsi*8], rax
    ret

; static void da_clear_both(FnCtx *c, int da)     clears the `assigned` and the `maybe` bit
da_clear_both:
    mov ecx, esi
    shr esi, 6
    mov eax, 1
    shl rax, cl
    not rax
    and [rdi+FnCtx.flow+Flow.assigned+rsi*8], rax
    and [rdi+FnCtx.flow+Flow.maybe+rsi*8], rax
    ret

; CVar *capture_by_ref(FnCtx *ctx, CVar *v, FnCtx *owner, Loc loc)
;   rdi = ctx, rsi = v, rdx = owner, rcx:r8d = loc.
;   A parallel task reaches the variables around it in place, through a pointer: the code
;   that started the tasks waits for them, so the variables outlive every task.
;   rbx = ctx, r12 = v, r13 = owner, r14:r15d = loc;
;   [rsp] = src, [rsp+8] = inner, [rsp+16] = unassigned
capture_by_ref:
    PROLOGUE 5, 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15d, r8d
    xor ecx, ecx                       ; already captured?
.known:
    cmp ecx, [rbx+FnCtx.cap_outer+Vec_len]
    jge .new
    mov rax, [rbx+FnCtx.cap_outer+Vec_data]
    cmp [rax+rcx*8], r12
    je .found
    inc ecx
    jmp .known
.found:
    mov rax, [rbx+FnCtx.cap_inner+Vec_data]
    mov rax, [rax+rcx*8]
    EPILOGUE
.new:
    mov [rsp], r12                     ; src = v
    mov qword [rsp+16], 0              ; unassigned = false
    mov rdi, [rbx+FnCtx.outer]
    cmp rdi, r13
    je .same_owner
    mov rsi, r12                       ; src = capture_by_ref(ctx->outer, v, owner, loc)
    mov rdx, r13
    mov rcx, r14
    mov r8d, r15d
    call capture_by_ref
    mov [rsp], rax
    jmp .alloc
.same_owner:                           ; v is declared right outside: has it a value yet?
    mov esi, [r12+CVar.da]
    test esi, esi
    js .alloc
    call da_is_assigned                ; (rdi = ctx->outer)
    test eax, eax
    jnz .alloc
    mov qword [rsp+16], 1
.alloc:
    mov edi, CVar_size
    call xalloc
    mov [rsp+8], rax
    mov rdx, [r12+CVar.name]           ; inner->name = v->name; ->type; ->id; ->loc
    mov [rax+CVar.name], rdx
    mov rdx, [r12+CVar.type]
    mov [rax+CVar.type], rdx
    call next_id
    mov rdx, [rsp+8]
    mov [rdx+CVar.id], eax
    mov rax, [r12+CVar.loc]
    mov [rdx+CVar.loc], rax
    mov eax, [r12+CVar.loc+8]
    mov [rdx+CVar.loc+8], eax
    mov rax, [rbx+FnCtx.fn]
    mov [rdx+CVar.fn], rax
    mov byte [rdx+CVar.is_ref], 1
    mov rcx, [rsp]                     ; is_fixed = src->is_fixed || (src->is_param && !src->is_ref)
    movzx eax, byte [rcx+CVar.is_fixed]    ;                       || (src->is_this && !src->is_ref)
    test al, al
    jnz .fixed_set
    cmp byte [rcx+CVar.is_ref], 0
    jne .fixed_set
    movzx eax, byte [rcx+CVar.is_param]
    or al, [rcx+CVar.is_this]
.fixed_set:
    mov [rdx+CVar.is_fixed], al
    mov al, [r12+CVar.is_this]
    mov [rdx+CVar.is_this], al
    mov al, [rcx+CVar.locked]
    mov [rdx+CVar.locked], al
    mov byte [rdx+CVar.has_init], 1
    mov byte [rdx+CVar.used], 1
    mov dword [rdx+CVar.da], -1
    cmp qword [rsp+16], 0
    je .name
    mov byte [rdx+CVar.has_init], 0    ; the task may give it its first value
    cmp dword [rbx+FnCtx.nda], 256
    jge .name
    mov esi, [rbx+FnCtx.nda]
    mov [rdx+CVar.da], esi
    inc dword [rbx+FnCtx.nda]
    mov rdi, rbx
    call da_clear_both
.name:                                 ; inner->cname = xfmt("c_%s_%d", this or name, id)
    mov rdx, [rsp+8]
    lea rsi, [s_this]
    cmp byte [r12+CVar.is_this], 0
    jne .have_name
    mov rsi, [r12+CVar.name]
.have_name:
    lea rdi, [s_c_name]
    mov edx, [rdx+CVar.id]
    xor eax, eax
    call xfmt
    mov rdx, [rsp+8]
    mov [rdx+CVar.cname], rax
    lea rdi, [rbx+FnCtx.cap_outer]     ; vec_push(ctx->cap_outer, v) ...
    mov rsi, r12
    call vec_push_ptr
    lea rdi, [rbx+FnCtx.cap_inner]
    mov rsi, [rsp+8]
    call vec_push_ptr
    mov rdi, [rsp]                     ; vec_push(ctx->cap_init, ce_var(src, loc))
    mov rsi, r14
    mov edx, r15d
    call ce_var
    lea rdi, [rbx+FnCtx.cap_init]
    mov rsi, rax
    call vec_push_ptr
    mov rax, [rsp+8]
    EPILOGUE

; static CVar *task_capture(FnCtx *ctx, CVar *v, FnCtx *owner, Loc loc)
;   rdi = ctx, rsi = v, rdx = owner, rcx:r8d = loc.
;   In a parallel task, the task's handle on an outer variable; NULL where it gets a copy
;   instead.   rbx = ctx
task_capture:
    cmp byte [rdi+FnCtx.is_task], 0
    je .null
    cmp qword [rsi+CVar.narrowed], 0
    jne .null
    cmp qword [rsi+CVar.alias], 0
    jne .null
    cmp byte [rsi+CVar.is_tmp], 0
    jne .null
    cmp byte [rsi+CVar.is_field_proxy], 0
    jne .null
    cmp byte [rsi+CVar.is_this], 0     ; (v->is_this && !v->is_ref)
    je .scan
    cmp byte [rsi+CVar.is_ref], 0
    je .null
.scan:
    mov rax, [rdi+FnCtx.outer]         ; for (c = ctx->outer; c && c != owner; c = c->outer)
.walk:
    test rax, rax
    jz .go
    cmp rax, rdx
    je .go
    cmp byte [rax+FnCtx.is_task], 0    ;   a lambda in between has its own copy
    je .null
    mov rax, [rax+FnCtx.outer]
    jmp .walk
.go:
    jmp capture_by_ref
.null:
    xor eax, eax
    ret

; CExpr *read_var(FnCtx *ctx, CVar *v, FnCtx *owner, Loc loc)
;   rdi = ctx, rsi = v, rdx = owner, rcx:r8d = loc.
;   The expression that reads variable v from inside ctx: a lambda or task that mentions
;   a variable of a function around it gets a private copy (or, in a task, a handle on the
;   variable itself).
;   rbx = ctx, r12 = v, r13 = owner, r14:r15d = loc;  [rsp] = outer_read / e, [rsp+8] = inner
read_var:
    PROLOGUE 5, 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15d, r8d
    mov byte [r12+CVar.used], 1
    test r13, r13
    jz .own
    cmp r13, rbx
    je .own
    cmp byte [r12+CVar.is_global], 0
    jne .own
    xor ecx, ecx                       ; already copied in?
.known:
    cmp ecx, [rbx+FnCtx.cap_outer+Vec_len]
    jge .make
    mov rax, [rbx+FnCtx.cap_outer+Vec_data]
    cmp [rax+rcx*8], r12
    je .found
    inc ecx
    jmp .known
.found:
    mov rax, [rbx+FnCtx.cap_inner+Vec_data]
    mov rdi, [rax+rcx*8]
    cmp byte [rdi+CVar.is_ref], 0
    je .known_copy
    mov r12, rdi                       ; a handle in place: read that
    jmp .own
.known_copy:
    mov rsi, r14
    mov edx, r15d
    call ce_var
    EPILOGUE
.make:
    mov rdi, rbx                       ; in_place = task_capture(ctx, v, owner, loc)
    mov rsi, r12
    mov rdx, r13
    mov rcx, r14
    mov r8d, r15d
    call task_capture
    test rax, rax
    jz .copy
    mov r12, rax
    jmp .own
.copy:
    mov rdi, [rbx+FnCtx.outer]         ; outer_read = read_var(ctx->outer, v, owner, loc)
    mov rsi, r12
    mov rdx, r13
    mov rcx, r14
    mov r8d, r15d
    call read_var
    mov [rsp], rax
    mov edi, CVar_size
    call xalloc
    mov [rsp+8], rax
    mov rdx, [r12+CVar.name]
    mov [rax+CVar.name], rdx
    mov rdx, [rsp]
    mov rdx, [rdx+CExpr.type]
    mov [rax+CVar.type], rdx
    call next_id
    mov rdx, [rsp+8]
    mov [rdx+CVar.id], eax
    mov rax, [r12+CVar.loc]
    mov [rdx+CVar.loc], rax
    mov eax, [r12+CVar.loc+8]
    mov [rdx+CVar.loc+8], eax
    mov rax, [rbx+FnCtx.fn]
    mov [rdx+CVar.fn], rax
    mov byte [rdx+CVar.is_fixed], 1
    mov byte [rdx+CVar.has_init], 1
    mov byte [rdx+CVar.used], 1
    mov dword [rdx+CVar.da], -1
    mov byte [rdx+CVar.is_tmp], 1      ; its own copy; not a declared local
    lea rsi, [s_this]
    cmp byte [r12+CVar.is_this], 0
    jne .have_name
    mov rsi, [r12+CVar.name]
.have_name:
    lea rdi, [s_c_name]
    mov edx, [rdx+CVar.id]
    xor eax, eax
    call xfmt
    mov rdx, [rsp+8]
    mov [rdx+CVar.cname], rax
    lea rdi, [rbx+FnCtx.cap_outer]
    mov rsi, r12
    call vec_push_ptr
    lea rdi, [rbx+FnCtx.cap_inner]
    mov rsi, [rsp+8]
    call vec_push_ptr
    lea rdi, [rbx+FnCtx.cap_init]
    mov rsi, [rsp]
    call vec_push_ptr
    mov rdi, [rsp+8]
    mov rsi, r14
    mov edx, r15d
    call ce_var
    EPILOGUE
.own:
    cmp byte [r12+CVar.is_global], 0
    je .flow
    cmp byte [rbx+FnCtx.in_global_init], 0
    je .flow
    cmp qword [r12+CVar.ginit], 0
    jne .flow
    mov rdi, r14                       ; the global is read before it has its value
    mov esi, r15d
    lea rdx, [s_global_early]
    mov rcx, [r12+CVar.name]
    xor eax, eax
    call error_at
    mov rdi, r14
    mov esi, r15d
    call ce_error
    EPILOGUE
.flow:
    mov esi, [r12+CVar.da]
    test esi, esi
    js .alias
    mov rax, [r12+CVar.fn]
    cmp rax, [rbx+FnCtx.fn]
    jne .alias
    cmp byte [rbx+FnCtx.flow+Flow.dead], 0
    jne .alias
    mov rdi, rbx
    call da_is_assigned
    test eax, eax
    jnz .alias
    mov rdi, r14                       ; used before it has a value
    mov esi, r15d
    lea rdx, [s_no_value]
    mov rcx, [r12+CVar.name]
    xor eax, eax
    call error_at
    LOC_DI r12+CVar.loc                ; note_at(v->loc, "`%s` is declared here without a value", v->name)
    lea rdx, [s_no_value_decl]
    mov rcx, [r12+CVar.name]
    xor eax, eax
    call note_at
    mov rdi, rbx
    mov esi, [r12+CVar.da]
    call da_set_assigned
.alias:
    mov rdi, [r12+CVar.alias]
    test rdi, rdi
    jz .plain
    call ce_copy
    EPILOGUE
.plain:
    mov rdi, r12                       ; e = ce_var(v, loc)
    mov rsi, r14
    mov edx, r15d
    call ce_var
    mov [rsp], rax
    mov rcx, [r12+CVar.narrowed]
    test rcx, rcx
    jz .done
    cmp rcx, [r12+CVar.type]
    je .done
    mov [rsp+8], rcx
    mov r13, [r12+CVar.type]           ; t = v->type; while (t != v->narrowed && t is optional)
.unwrap:
    cmp r13, [rsp+8]
    je .done
    cmp dword [r13+Type.kind], TY_OPT
    jne .done
    mov edi, CE_OPT_GET                ;   g = ce_new(CE_OPT_GET, t->elem, loc); g->a = e
    mov rsi, [r13+Type.elem]
    mov rdx, r14
    mov ecx, r15d
    call ce_new
    mov rdx, [rsp]
    mov [rax+CExpr.a], rdx
    mov [rsp], rax
    mov r13, [r13+Type.elem]
    jmp .unwrap
.done:
    mov rax, [rsp]
    EPILOGUE

; void ctor_this_used(FnCtx *ctx, Loc loc)           rdi = ctx, rsi:edx = loc
;   In a constructor, calling a method of the object, handing `this` on or capturing it
;   needs every field to have its value: until then the object is not a complete one.
;   rbx = c, r12:r13d = loc, r14d = i
ctor_this_used:
    PROLOGUE 4, 0
    mov r12, rsi
    mov r13d, edx
    mov rbx, rdi
.find:                                 ; c = the nearest context that is a method
    test rbx, rbx
    jz .out
    cmp qword [rbx+FnCtx.this_type], 0
    jne .found
    mov rbx, [rbx+FnCtx.outer]
    jmp .find
.found:
    cmp byte [rbx+FnCtx.in_ctor], 0
    je .out
    cmp qword [rbx+FnCtx.field_proxy], 0
    je .out
    cmp byte [rbx+FnCtx.flow+Flow.dead], 0
    jne .escapes
    xor r14d, r14d
.field:
    cmp r14d, [rbx+FnCtx.nfield_proxy]
    jge .escapes
    mov rax, [rbx+FnCtx.field_proxy]
    mov rax, [rax+r14*8]
    mov esi, [rax+CVar.da]
    test esi, esi
    js .next
    mov rdi, rbx
    call da_is_assigned
    test eax, eax
    jnz .next
    mov rax, [rbx+FnCtx.field_proxy]   ; the first field without a value is named
    mov rax, [rax+r14*8]
    mov rcx, [rax+CVar.name]
    mov rdi, r12
    mov esi, r13d
    lea rdx, [s_this_early]
    xor eax, eax
    call error_at
    jmp .out
.next:
    inc r14d
    jmp .field
.escapes:
    mov rax, [rbx+FnCtx.fn]
    mov byte [rax+Func.this_escapes], 1
    mov rdi, [rbx+FnCtx.this_type]
    mov rsi, r12
    mov edx, r13d
    call note_ctor_this_use
.out:
    EPILOGUE

; CExpr *resolve_this(FnCtx *ctx, Loc loc, FnCtx **method_ctx)
;   rdi = ctx, rsi:edx = loc, rcx = method_ctx.
;   `this` as seen from ctx: found by going outwards to the method; NULL outside one.
;   rbx = ctx, r12 = c, r13:r14d = loc, r15 = method_ctx
resolve_this:
    PROLOGUE 5, 0
    mov rbx, rdi
    mov r12, rdi
    mov r13, rsi
    mov r14d, edx
    mov r15, rcx
.walk:
    test r12, r12
    jz .none
    cmp qword [r12+FnCtx.this_type], 0
    jne .found
    mov r12, [r12+FnCtx.outer]
    jmp .walk
.found:
    test r15, r15
    jz .read
    mov [r15], r12
.read:
    mov rdi, rbx
    mov rsi, [r12+FnCtx.this_var]
    mov rdx, r12
    mov rcx, r13
    mov r8d, r14d
    call read_var
    EPILOGUE
.none:
    xor eax, eax
    EPILOGUE

; static bool inside_type(FnCtx *ctx, Type *owner)    rdi = ctx, rsi = owner
;   Is the code inside a method of the type declared by owner->decl?
inside_type:
    mov rdx, [rsi+Type.decl]
.walk:
    test rdi, rdi
    jz .no
    mov rax, [rdi+FnCtx.this_type]
    test rax, rax
    jz .next
    cmp [rax+Type.decl], rdx
    je .yes
.next:
    mov rdi, [rdi+FnCtx.outer]
    jmp .walk
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static CExpr *field_of_this(FnCtx *ctx, const char *name, Loc loc, bool reading)
;   rdi = ctx, rsi = name, rdx:ecx = loc, r8b = reading.
;   A bare name that is a field of `this` (of the method or of one it is nested in).
;   rbx = ctx, r12 = name, r13 = c, r14:r15d = loc;
;   [rsp] = f, [rsp+8] = idx (int), [rsp+12] = reading
field_of_this:
    PROLOGUE 5, 32
    mov rbx, rdi
    mov r12, rsi
    mov r14, rdx
    mov r15d, ecx
    movzx eax, r8b
    mov [rsp+12], eax
    mov r13, rdi
.walk:
    test r13, r13
    jz .none
    cmp qword [r13+FnCtx.this_type], 0
    jne .have_this
    mov r13, [r13+FnCtx.outer]
    jmp .walk
.have_this:
    mov rdi, [r13+FnCtx.this_type]     ; f = find_field(c->this_type, name, &idx)
    mov rsi, r12
    lea rdx, [rsp+8]
    call find_field
    mov [rsp], rax
    test rax, rax
    jz .none
    cmp byte [rax+Field.is_private], 0
    je .access_ok
    mov rdx, [rax+Field.owner]
    mov rcx, [r13+FnCtx.this_type]
    mov rdx, [rdx+Type.decl]
    cmp rdx, [rcx+Type.decl]
    je .access_ok
    mov rdi, [rax+Field.owner]         ; private to another class
    call type_str
    mov rdi, r14
    mov esi, r15d
    lea rdx, [s_priv_field]
    mov rcx, r12
    mov r8, rax
    xor eax, eax
    call error_at
    mov rdi, r14
    mov esi, r15d
    call ce_error
    EPILOGUE
.access_ok:
    cmp dword [rsp+12], 0              ; inside a constructor, a field must have a value before it is read
    je .read
    cmp r13, rbx
    jne .read
    cmp byte [r13+FnCtx.in_ctor], 0
    je .read
    mov rax, [r13+FnCtx.field_proxy]
    test rax, rax
    jz .read
    mov ecx, [rsp+8]
    cmp ecx, [r13+FnCtx.nfield_proxy]
    jge .read
    mov rax, [rax+rcx*8]               ; p = c->field_proxy[idx]
    mov esi, [rax+CVar.da]
    test esi, esi
    js .read
    cmp byte [r13+FnCtx.flow+Flow.dead], 0
    jne .read
    mov rdi, r13
    call da_is_assigned
    test eax, eax
    jnz .read
    mov rdi, r14
    mov esi, r15d
    lea rdx, [s_ctor_field]
    mov rcx, r12
    xor eax, eax
    call error_at
    mov rax, [r13+FnCtx.field_proxy]   ; c->flow.assigned |= bit
    mov ecx, [rsp+8]
    mov rax, [rax+rcx*8]
    mov esi, [rax+CVar.da]
    mov rdi, r13
    call da_set_assigned
.read:
    cmp r13, rbx                       ; a lambda in a constructor takes the object with it
    je .read_self
    mov rdi, rbx
    mov rsi, r14
    mov edx, r15d
    call ctor_this_used
.read_self:
    mov rdi, rbx                       ; self = read_var(ctx, c->this_var, c, loc)
    mov rsi, [r13+FnCtx.this_var]
    mov rdx, r13
    mov rcx, r14
    mov r8d, r15d
    call read_var
    mov rdi, rax                       ; field_read(self, idx, f->type, loc)
    mov esi, [rsp+8]
    mov rdx, [rsp]
    mov rdx, [rdx+Field.type]
    mov rcx, r14
    mov r8d, r15d
    call field_read
    EPILOGUE
.none:
    xor eax, eax
    EPILOGUE

; static CExpr *check_ident(FnCtx *ctx, Expr *e, bool reading)
;   rdi = ctx, rsi = e, dl = reading.   A bare name: variable, field of this, global,
;   function or module; or a message saying it is none of them.
;   rbx = ctx, r12 = e, r13 = name, r14 = v / s / c, r15d = reading;  [rsp] = owner
check_ident:
    PROLOGUE 5, 16
    mov rbx, rdi
    mov r12, rsi
    movzx r15d, dl
    mov r13, [r12+Expr.name]
    cmp byte [rbx+FnCtx.in_contract], 0
    je .local
    cmp qword [rbx+FnCtx.result_var], 0
    je .local
    mov rdi, r13
    lea rsi, [s_result]
    ccall strcmp
    test eax, eax
    jne .local
    mov rdi, [rbx+FnCtx.result_var]    ; inside a contract, `result` is the result
    LOC_SI r12+Expr.loc
    call ce_var
    EPILOGUE
.local:
    mov qword [rsp], 0
    mov rdi, rbx                       ; v = lookup_local(ctx, name, &owner)
    mov rsi, r13
    mov rdx, rsp
    call lookup_local
    test rax, rax
    jz .field
    mov rdi, rbx
    mov rsi, rax
    mov rdx, [rsp]
    LOC_CX r12+Expr.loc
    call read_var
    EPILOGUE
.field:
    mov rdi, rbx
    mov rsi, r13
    LOC_DX r12+Expr.loc
    mov r8d, r15d
    call field_of_this
    test rax, rax
    jnz .out
    mov rdi, [rbx+FnCtx.mod]           ; s = mod_lookup(ctx->mod, name)
    mov rsi, r13
    call mod_lookup
    mov r14, rax
    test r14, r14
    jz .method
    mov eax, [r14+Sym.kind]
    cmp eax, SYM_GLOBAL
    je .global
    cmp eax, SYM_FUNC
    je .func
    cmp eax, SYM_MODULE
    jne .method
    lea rdx, [s_is_module]             ; `%s` is a module
    mov rcx, r13
    mov r8, r13
    jmp .fail
.global:
    mov rdi, rbx
    mov rsi, [r14+Sym.global]
    xor edx, edx
    LOC_CX r12+Expr.loc
    call read_var
    jmp .out
.func:
    mov rax, [r14+Sym.func]
    cmp dword [rax+FuncDecl.ntparams], 0
    je .instance
    lea rdx, [s_generic_val]
    mov rcx, r13
    jmp .fail
.instance:
    mov rdi, rax                       ; fn = func_instance(s->func, NULL, 0)
    xor esi, esi
    xor edx, edx
    call func_instance
    mov r14, rax
    xor ecx, ecx
.param:
    cmp ecx, [r14+Func.nparams]
    jge .funcref
    mov rax, [r14+Func.params]
    mov rax, [rax+rcx*8]
    cmp byte [rax+CVar.is_ref], 0
    jne .ref_param
    inc ecx
    jmp .param
.ref_param:
    lea rdx, [s_ref_val]
    mov rcx, r13
    jmp .fail
.funcref:
    mov edi, CE_FUNCREF
    mov rsi, [r14+Func.ftype]
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rax+CExpr.fn], r14
    jmp .out
.method:
    mov r14, rbx                       ; for (c = ctx; c; c = c->outer)
.method_walk:
    test r14, r14
    jz .unknown
    cmp qword [r14+FnCtx.this_type], 0
    je .method_next
    mov rdi, [r14+FnCtx.this_type]
    mov rsi, r13
    call find_method
    test rax, rax
    jnz .is_method
.method_next:
    mov r14, [r14+FnCtx.outer]
    jmp .method_walk
.is_method:
    lea rdx, [s_is_method]
    mov rcx, r13
    jmp .fail
.unknown:
    mov rdi, r13                       ; print, len and write are built in
    lea rsi, [s_print]
    ccall strcmp
    test eax, eax
    jz .builtin
    mov rdi, r13
    lea rsi, [s_len]
    ccall strcmp
    test eax, eax
    jz .builtin
    mov rdi, r13
    lea rsi, [s_write]
    ccall strcmp
    test eax, eax
    jz .builtin
    mov rdi, r13                       ; the closest of the names that could stand here
    call near_start
    mov rdi, rbx
    call near_locals
    mov rdi, [rbx+FnCtx.mod]           ; near_syms(ctx->mod, 13, false): functions, globals, modules
    mov esi, 13
    xor edx, edx
    call near_syms
    call near_help
    mov r8, rax
    lea rdx, [s_no_name]
    mov rcx, r13
    jmp .fail
.builtin:
    LOC_DI r12+Expr.loc
    lea rdx, [s_builtin]
    mov rcx, r13
    xor eax, eax
    call error_at
    jmp .error_expr
.fail:                                 ; error_at(loc, rdx, rcx, r8) and an error expression
    LOC_DI r12+Expr.loc
    xor eax, eax
    call error_at
.error_expr:
    LOC_DI r12+Expr.loc
    call ce_error
.out:
    EPILOGUE

; ===========================================================================
; Places
; ===========================================================================

section .rodata
s_cant_this:    db "cannot %s `this`", 0
s_lambda_this:  db "a lambda cannot change the struct it was created in; it has its own copy", 0
s_cant_this_here: db "cannot %s `this` here", 0
s_from_here:    db "cannot %s `%s` from here", 0
s_task_cap:     db "cannot %s `%s` in a parallel task: it was narrowed or copied in from outside", 0
s_lambda_cap:   db "cannot %s `%s` inside a lambda", 10, "note: a lambda gets its own copy of the variables around it and cannot change them", 0
s_locked:       db "cannot %s `%s` while a `for` loop is going through it", 0
s_param_fixed:  db "cannot %s `%s`: a parameter is fixed", 10, "help: copy it into a local variable, or declare the parameter `ref` to change the caller's variable", 0
s_var_fixed:    db "cannot %s `%s`: it is fixed", 0
s_var_fixed_decl: db "`%s` is declared here, and keeps the first value it is given", 0
s_field_fixed:  db "cannot %s the field `%s`: it is fixed", 0
s_text_fixed:   db "text cannot be changed in place", 10, "help: build a new string instead", 0
s_temporary:    db "cannot %s this: it is a temporary value, not a variable", 0
s_is_method_of: db "`%s` is a method of `%s`, not a field", 10, "help: call it with `(...)`", 0
s_no_field:     db "`%s` has no field named `%s`%s", 0
s_declared_here: db "`%s` is declared here", 0
s_opt_field:    db "this `%s` may be `none`, so `.%s` cannot be used on it yet", 10, "help: test it against `none` first, as in `if (x != none) { ... }`", 0
s_iface_field:  db "an interface has methods only; `%s` has no field `%s`", 0
s_other_field:  db "a `%s` has no field named `%s`%s", 0
s_mod_nothing:  db "the module `%s` has nothing named `%s`%s", 0
s_mod_private:  db "`%s` is private to the module `%s`", 0
s_is_type:      db "`%s.%s` is a type, not a value", 0
s_tuple_pick:   db "`.%llu` picks a part of a tuple, but this is `%s`", 0
s_tuple_range:  db "this tuple has %d parts, so there is no `.%llu`", 0
s_py_key:       db "a `%s` cannot be handed to Python as a key", 0
s_an_index:     db "an index", 0
s_the_key:      db "the key", 0
s_idx_opt:      db "this `%s` may be `none`, so it cannot be indexed yet", 10, "help: test it against `none` first, as in `if (x != none) { ... }`", 0
s_idx_set:      db "a set has no positions, so it cannot be indexed", 10, "help: use `x in s` to test whether a value is in it", 0
s_idx_tuple:    db "a tuple is not indexed with `[...]`", 10, "help: use `.0`, `.1`, ... to pick a part of a tuple", 0
s_idx_else:     db "a `%s` cannot be indexed", 0
section .text

; bool require_writable(FnCtx *ctx, CExpr *p, Loc loc, const char *what, bool direct)
;   rdi = ctx, rsi = p, rdx:ecx = loc, r8 = what, r9b = direct.
;   May the place p be changed ("assign to", "change", ...: `what`)? Says why not if it
;   may not, and notes that the variable it belongs to is changed if it may.
;   rbx = ctx, r12 = p (then v), r13 = what, r14:r15d = loc;  [rsp] = direct, [rsp+8] = bt
require_writable:
    PROLOGUE 5, 16
    mov rbx, rdi
    mov r12, rsi
    mov r14, rdx
    mov r15d, ecx
    mov r13, r8
    movzx eax, r9b
    mov [rsp], eax
    mov eax, [r12+CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .index
    JE_ANY eax, .inner, CE_MAP_GET, CE_TUPLE_GET, CE_OPT_GET
    mov rax, [r12+CExpr.type]          ; anything else is a temporary value
    cmp dword [rax+Type.kind], TY_ERROR
    je .false
    lea rdx, [s_temporary]
    mov rcx, r13
    jmp .say
.var:
    mov r12, [r12+CExpr.var]           ; v
    mov rax, [r12+CVar.type]
    test rax, rax
    jz .typed
    cmp dword [rax+Type.kind], TY_ERROR
    je .false
.typed:
    cmp byte [r12+CVar.is_this], 0
    je .not_this
    cmp byte [r12+CVar.is_ref], 0
    jne .this_ref
    lea rdx, [s_cant_this]
    mov rcx, r13
    jmp .say
.this_ref:
    mov rcx, [rbx+FnCtx.fn]
    cmp [r12+CVar.fn], rcx
    je .this_fn
    lea rdx, [s_lambda_this]
    jmp .say
.this_fn:
    cmp byte [r12+CVar.is_fixed], 0
    je .this_ok
    lea rdx, [s_cant_this_here]
    mov rcx, r13
    jmp .say
.this_ok:
    mov byte [rcx+Func.mutates_this], 1
    mov byte [r12+CVar.mutated], 1
    jmp .true
.not_this:
    mov rax, [rbx+FnCtx.fn]
    cmp [r12+CVar.fn], rax
    je .scope_ok
    cmp byte [r12+CVar.is_global], 0
    jne .scope_ok
    lea rdx, [s_from_here]
    mov rcx, r13
    mov r8, [r12+CVar.name]
    jmp .say
.scope_ok:
    xor ecx, ecx                       ; a copy made for a lambda or task cannot be changed
.caps:
    cmp ecx, [rbx+FnCtx.cap_inner+Vec_len]
    jge .locked
    mov rax, [rbx+FnCtx.cap_inner+Vec_data]
    cmp [rax+rcx*8], r12
    jne .cap_next
    cmp byte [r12+CVar.is_ref], 0
    jne .cap_next
    mov rcx, r13
    mov r8, [r12+CVar.name]
    cmp byte [rbx+FnCtx.is_task], 0
    je .in_lambda
    lea rdx, [s_task_cap]
    jmp .say
.in_lambda:
    lea rdx, [s_lambda_cap]
    jmp .say
.cap_next:
    inc ecx
    jmp .caps
.locked:
    cmp byte [r12+CVar.locked], 0
    je .param
    lea rdx, [s_locked]
    mov rcx, r13
    mov r8, [r12+CVar.name]
    jmp .say
.param:
    cmp byte [r12+CVar.is_param], 0
    je .fixed
    cmp byte [r12+CVar.is_ref], 0
    jne .fixed
    lea rdx, [s_param_fixed]
    mov rcx, r13
    mov r8, [r12+CVar.name]
    jmp .say
.fixed:
    cmp byte [r12+CVar.is_fixed], 0
    je .mutated
    cmp dword [rsp], 0                 ; a fixed variable may be given its first value
    je .fixed_err
    cmp dword [r12+CVar.da], 0
    jge .mutated
.fixed_err:
    mov rdi, r14
    mov esi, r15d
    lea rdx, [s_var_fixed]
    mov rcx, r13
    mov r8, [r12+CVar.name]
    xor eax, eax
    call error_at
    LOC_DI r12+CVar.loc                ; note_at(v->loc, "`%s` is declared here, and keeps ...", v->name)
    lea rdx, [s_var_fixed_decl]
    mov rcx, [r12+CVar.name]
    xor eax, eax
    call note_at
    jmp .false
.mutated:
    cmp dword [rsp], 0                 ; if (!(direct && v->da >= 0)) v->mutated = true;
    je .set_mutated                    ; else if (v->has_init) v->mutated = true;
    cmp dword [r12+CVar.da], 0
    jl .set_mutated
    cmp byte [r12+CVar.has_init], 0
    je .true
.set_mutated:
    mov byte [r12+CVar.mutated], 1
.true:
    mov eax, 1
    EPILOGUE
.field:
    mov rax, [r12+CExpr.a]
    mov rax, [rax+CExpr.type]          ; bt
    mov ecx, [rax+Type.kind]
    cmp ecx, TY_STRUCT
    je .field_ok
    cmp ecx, TY_CLASS
    jne .false
.field_ok:
    mov [rsp+8], rax
    mov rdi, rax
    call type_info
    movsxd rcx, dword [r12+CExpr.index]    ; f = &type_info(bt)->fields[p->index]
    imul rcx, rcx, Field_size
    add rcx, [rax+TypeInfo.fields]
    mov rax, [rsp+8]
    cmp dword [rax+Type.kind], TY_CLASS
    jne .struct_field
    cmp byte [rcx+Field.is_fixed], 0       ; an object's fixed field: only its own constructor sets it
    je .true
    cmp byte [rbx+FnCtx.in_ctor], 0
    je .field_err
    cmp dword [rsp], 0
    je .field_err
    mov rax, [r12+CExpr.a]
    cmp dword [rax+CExpr.kind], CE_VAR
    jne .field_err
    mov rax, [rax+CExpr.var]
    cmp rax, [rbx+FnCtx.this_var]
    je .true
.field_err:
    mov r8, [rcx+Field.name]
    lea rdx, [s_field_fixed]
    mov rcx, r13
    jmp .say
.struct_field:
    cmp byte [rcx+Field.is_fixed], 0
    jne .field_err
.inner:                                ; the place is a part of p->a
    mov rdi, rbx
    mov rsi, [r12+CExpr.a]
    mov rdx, r14
    mov ecx, r15d
    mov r8, r13
    xor r9d, r9d
    call require_writable
    EPILOGUE
.index:
    mov rax, [r12+CExpr.a]
    mov rax, [rax+CExpr.type]
    cmp rax, [t_string]
    jne .inner
    lea rdx, [s_text_fixed]
.say:                                  ; error_at(loc, rdx, rcx, r8); return false
    mov rdi, r14
    mov esi, r15d
    xor eax, eax
    call error_at
.false:
    xor eax, eax
    EPILOGUE

; CExpr *field_access(FnCtx *ctx, CExpr *base, const char *name, Loc loc)
;   rdi = ctx, rsi = base, rdx = name, rcx:r8d = loc.   base.name
;   rbx = ctx, r12 = base, r13 = name, r14:r15d = loc;  [rsp] = idx (int), [rsp+8] = bt / f
field_access:
    PROLOGUE 5, 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15d, r8d
    mov rax, [r12+CExpr.type]
    mov [rsp+8], rax                   ; bt
    mov ecx, [rax+Type.kind]
    cmp ecx, TY_ERROR
    je .error
    cmp ecx, TY_PY
    je .py
    cmp ecx, TY_STRUCT
    je .nominal
    cmp ecx, TY_CLASS
    je .nominal
    cmp ecx, TY_OPT
    jne .other
    mov rdx, [rax+Type.elem]
    mov edx, [rdx+Type.kind]
    cmp edx, TY_STRUCT
    je .opt
    cmp edx, TY_CLASS
    jne .other
.opt:                                  ; a T? with fields: must be tested first
    mov rdi, rax
    call type_str
    lea rdx, [s_opt_field]
    mov rcx, rax
    mov r8, r13
    jmp .say
.other:
    cmp dword [rax+Type.kind], TY_INTERFACE
    jne .other_help
    mov rdi, rax
    call type_str
    lea rdx, [s_iface_field]
    mov rcx, rax
    mov r8, r13
    jmp .say
.other_help:                           ; a `%s` has no field named `%s`, and what was meant
    mov rdi, r13
    call near_start
    mov rdi, [rsp+8]                   ; member_help(bt, name), kept in [rsp]
    mov rsi, r13
    call member_help
    mov [rsp], rax
    mov rdi, [rsp+8]
    call type_str
    lea rdx, [s_other_field]
    mov rcx, rax
    mov r8, r13
    mov r9, [rsp]
    jmp .say
.nominal:
    mov rdi, rax                       ; f = find_field(bt, name, &idx)
    mov rsi, r13
    mov rdx, rsp
    call find_field
    test rax, rax
    jz .method
    cmp byte [rax+Field.is_private], 0
    je .read
    mov [rsp+8], rax                   ; f
    mov rdi, rbx
    mov rsi, [rax+Field.owner]
    call inside_type
    test eax, eax
    jnz .read_f
    mov rax, [rsp+8]
    mov rdi, [rax+Field.owner]
    call type_str
    lea rdx, [s_priv_field]
    mov rcx, r13
    mov r8, rax
    jmp .say
.read_f:
    mov rax, [rsp+8]
.read:
    mov rdi, r12                       ; field_read(base, idx, f->type, loc)
    mov esi, [rsp]
    mov rdx, [rax+Field.type]
    mov rcx, r14
    mov r8d, r15d
    call field_read
    EPILOGUE
.method:
    mov rdi, [rsp+8]
    mov rsi, r13
    call find_method
    test rax, rax
    jz .nofield
    mov rdi, [rsp+8]
    call type_str
    lea rdx, [s_is_method_of]
    mov rcx, r13
    mov r8, rax
    jmp .say
.nofield:
    mov rdi, r13                       ; the closest field or method of bt
    call near_start
    mov rdi, [rsp+8]
    mov esi, 3
    call near_members
    call near_help
    mov [rsp], rax                     ; (idx is not needed any more)
    mov rdi, [rsp+8]
    call type_str
    mov rdi, r14
    mov esi, r15d
    lea rdx, [s_no_field]
    mov rcx, rax
    mov r8, r13
    mov r9, [rsp]
    xor eax, eax
    call error_at
    mov rdi, [rsp+8]                   ; note_at(bt->decl->loc, "`%s` is declared here", type_str(bt))
    call type_str
    mov rcx, rax
    mov rax, [rsp+8]
    mov rax, [rax+Type.decl]
    LOC_DI rax+TypeDecl.loc
    lea rdx, [s_declared_here]
    xor eax, eax
    call note_at
    jmp .error
.say:
    mov rdi, r14
    mov esi, r15d
    xor eax, eax
    call error_at
.error:
    mov rdi, r14
    mov esi, r15d
    call ce_error
    EPILOGUE
.py:
    mov rdi, r12
    mov rsi, r13
    mov rdx, r14
    mov ecx, r15d
    call py_attr
    EPILOGUE

; static bool neg_literal(Expr *e, int64_t *k)    rdi = e, rsi = k
;   Is e a minus sign in front of a plain integer literal 1 .. INT64_MAX?  Sets *k.
neg_literal:
    cmp dword [rdi+Expr.kind], E_UNARY
    jne .no
    cmp dword [rdi+Expr.op], T_MINUS
    jne .no
    mov rax, [rdi+Expr.a]
    cmp dword [rax+Expr.kind], E_INT
    jne .no
    mov rax, [rax+Expr.ival]
    test rax, rax
    jle .no                            ; 0, or beyond INT64_MAX (as a signed number)
    mov [rsi], rax
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool is_module_name(FnCtx *ctx, Expr *e)    rdi = ctx, rsi = e
;   Is e a bare name that means a module (and nothing nearer)?
;   rbx = ctx, r12 = e, r13 = c
is_module_name:
    cmp dword [rsi+Expr.kind], E_IDENT
    je .ident
    xor eax, eax
    ret
.ident:
    PROLOGUE 3, 0
    mov rbx, rdi
    mov r12, rsi
    mov rsi, [r12+Expr.name]           ; a local variable of that name wins
    xor edx, edx
    call lookup_local
    test rax, rax
    jnz .no
    mov r13, rbx                       ; so does a field of `this`
.walk:
    test r13, r13
    jz .module
    cmp qword [r13+FnCtx.this_type], 0
    je .next
    mov rdi, [r13+FnCtx.this_type]
    mov rsi, [r12+Expr.name]
    xor edx, edx
    call find_field
    test rax, rax
    jnz .no
.next:
    mov r13, [r13+FnCtx.outer]
    jmp .walk
.module:
    mov rdi, [rbx+FnCtx.mod]
    mov rsi, [r12+Expr.name]
    call mod_lookup
    test rax, rax
    jz .no
    cmp dword [rax+Sym.kind], SYM_MODULE
    jne .no
    mov eax, 1
    EPILOGUE
.no:
    xor eax, eax
    EPILOGUE

; CExpr *place_expr(FnCtx *ctx, Expr *e, bool final)    rdi = ctx, rsi = e, dl = final
;   Checks an expression that may be a place (a variable, field, element, ...): the
;   part before a `.` or `[` is read, the last part (`final`) is what an assignment
;   would change.
;   rbx = ctx, r12 = e, r13d = final, r14 = base / v, r15 = f / bt;
;   [rsp] = outgoing stack argument, [rsp+8] = owner, [rsp+16] = k, [rsp+24] = temp,
;   [rsp+32] = element type
place_expr:
    PROLOGUE 5, 48
    mov rbx, rdi
    mov r12, rsi
    movzx r13d, dl
    mov eax, [r12+Expr.kind]
    cmp eax, E_IDENT
    je .ident
    cmp eax, E_FIELD
    je .field
    cmp eax, E_TUPLE_FIELD
    je .tfield
    cmp eax, E_INDEX
    je .index
    mov rdi, rbx                       ; anything else is an ordinary expression
    mov rsi, r12
    xor edx, edx
    call check_expr
    EPILOGUE

    ; ---- a name
.ident:
    test r13d, r13d
    jz .ident_plain
    mov qword [rsp+8], 0
    mov rdi, rbx                       ; v = lookup_local(ctx, e->name, &owner)
    mov rsi, [r12+Expr.name]
    lea rdx, [rsp+8]
    call lookup_local
    mov r14, rax
    test r14, r14
    jz .ident_plain
    cmp [rsp+8], rbx
    jne .outer_var
    cmp byte [rbx+FnCtx.in_contract], 0    ; (`result` in a contract is not a variable)
    je .own_var
    cmp qword [rbx+FnCtx.result_var], 0
    je .own_var
    mov rdi, [r12+Expr.name]
    lea rsi, [s_result]
    ccall strcmp
    test eax, eax
    jz .ident_plain
.own_var:
    mov byte [r14+CVar.used], 1
    mov rdi, [r14+CVar.alias]
    test rdi, rdi
    jz .own_plain
    call ce_copy
    EPILOGUE
.own_plain:
    mov rdi, r14
    LOC_SI r12+Expr.loc
    call ce_var
    EPILOGUE
.outer_var:                            ; a variable of a function around this one
    xor ecx, ecx
    xor edx, edx                       ; known = already copied in or captured here
.known:
    cmp ecx, [rbx+FnCtx.cap_outer+Vec_len]
    jge .scanned
    mov rax, [rbx+FnCtx.cap_outer+Vec_data]
    cmp [rax+rcx*8], r14
    jne .known_next
    mov edx, 1
.known_next:
    inc ecx
    jmp .known
.scanned:
    xor eax, eax                       ; in_place = known ? NULL : task_capture(...)
    test edx, edx
    jnz .have_place
    mov rdi, rbx
    mov rsi, r14
    mov rdx, [rsp+8]
    LOC_CX r12+Expr.loc
    call task_capture
.have_place:
    test rax, rax
    jz .by_handle
    mov byte [r14+CVar.used], 1        ; a task giving an outer variable its value
    mov rdi, rax
    LOC_SI r12+Expr.loc
    call ce_var
    EPILOGUE
.by_handle:
    xor ecx, ecx
.handle:
    cmp ecx, [rbx+FnCtx.cap_outer+Vec_len]
    jge .ident_plain
    mov rax, [rbx+FnCtx.cap_outer+Vec_data]
    cmp [rax+rcx*8], r14
    jne .handle_next
    mov rax, [rbx+FnCtx.cap_inner+Vec_data]
    mov rdi, [rax+rcx*8]
    cmp byte [rdi+CVar.is_ref], 0
    je .handle_next
    LOC_SI r12+Expr.loc
    call ce_var
    EPILOGUE
.handle_next:
    inc ecx
    jmp .handle
.ident_plain:                          ; return check_ident(ctx, e, !final)
    mov rdi, rbx
    mov rsi, r12
    xor edx, edx
    test r13d, r13d
    sete dl
    call check_ident
    EPILOGUE

    ; ---- a.b
.field:
    xor r14d, r14d                     ; py_name: m.T, np.ndarray: Python names may be capitalized
    cmp dword [r12+Expr.op], 1
    jne .py_known
    cmp byte [program_uses_python], 0
    je .py_known
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    call py_starts_in
    movzx r14d, al
.py_known:
    test r14d, r14d
    jnz .field_base
    cmp dword [r12+Expr.op], 1
    je .qualified
    mov rax, [r12+Expr.a]
    cmp dword [rax+Expr.kind], E_TYPENAME
    je .qualified
    mov rdi, rbx
    mov rsi, rax
    call is_module_name
    test eax, eax
    jz .field_base
.qualified:                            ; Enum.Case, module.name
    mov rax, [r12+Expr.a]
    cmp dword [rax+Expr.kind], E_IDENT
    jne .typename
    cmp dword [r12+Expr.op], 1
    je .typename
    mov rdi, rbx
    mov rsi, rax
    call is_module_name
    test eax, eax
    jz .typename
    mov rax, [r12+Expr.a]              ; ms = mod_lookup(ctx->mod, e->a->name)
    mov rdi, [rbx+FnCtx.mod]
    mov rsi, [rax+Expr.name]
    call mod_lookup
    mov rdi, [rax+Sym.module]          ; s = mod_lookup_own(ms->module, e->name)
    mov [rsp+24], rdi                  ; (ms->module, for .nothing)
    mov rsi, [r12+Expr.name]
    call mod_lookup_own
    mov r14, rax
    test r14, r14
    jz .nothing
    cmp byte [r14+Sym.imported], 0
    jne .nothing
    cmp dword [r14+Sym.kind], SYM_MODULE
    je .nothing
    cmp byte [r14+Sym.is_private], 0
    jne .private
    mov eax, [r14+Sym.kind]
    cmp eax, SYM_GLOBAL
    jne .mod_func
    mov rdi, rbx
    mov rsi, [r14+Sym.global]
    xor edx, edx
    LOC_CX r12+Expr.loc
    call read_var
    EPILOGUE
.mod_func:
    cmp eax, SYM_FUNC
    jne .mod_type
    mov rax, [r14+Sym.func]
    cmp dword [rax+FuncDecl.ntparams], 0
    je .mod_instance
    lea rdx, [s_generic_val]
    mov rcx, [r12+Expr.name]
    jmp .say
.mod_instance:
    mov rdi, rax
    xor esi, esi
    xor edx, edx
    call func_instance
    mov r14, rax
    mov edi, CE_FUNCREF
    mov rsi, [r14+Func.ftype]
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rax+CExpr.fn], r14
    EPILOGUE
.mod_type:
    lea rdx, [s_is_type]
    mov rax, [r12+Expr.a]
    mov rcx, [rax+Expr.name]
    mov r8, [r12+Expr.name]
    jmp .say
.nothing:
    mov rdi, [r12+Expr.name]           ; the closest of the names the module offers
    call near_start
    mov rdi, [rsp+24]                  ; near_syms(ms->module, 15, true)
    mov esi, 15
    mov edx, 1
    call near_syms
    call near_help
    mov r9, rax
    lea rdx, [s_mod_nothing]
    mov rax, [r12+Expr.a]
    mov rcx, [rax+Expr.name]
    mov r8, [r12+Expr.name]
    jmp .say
.private:
    lea rdx, [s_mod_private]
    mov rcx, [r12+Expr.name]
    mov rax, [r12+Expr.a]
    mov r8, [rax+Expr.name]
    jmp .say
.typename:
    mov rdi, rbx
    mov rsi, r12
    xor edx, edx
    call check_typename
    EPILOGUE
.field_base:
    mov rax, [r12+Expr.a]
    cmp dword [rax+Expr.kind], E_THIS
    jne .base_place
    mov qword [rsp+40], 0              ; `this.field` needs no more than `this` itself
    mov rdi, rbx
    LOC_SI rax+Expr.loc
    lea rcx, [rsp+40]
    call resolve_this
    test rax, rax
    jz .base_place
    mov r14, rax
    cmp [rsp+40], rbx                  ; (unless a lambda takes the object along)
    je .have_base
    mov rdi, rbx
    LOC_SI r12+Expr.loc
    call ctor_this_used
    jmp .have_base
.base_place:
    mov rdi, rbx                       ; base = place_expr(ctx, e->a, false)
    mov rsi, [r12+Expr.a]
    xor edx, edx
    call place_expr
    mov r14, rax
.have_base:
    mov rax, [r14+CExpr.type]
    cmp dword [rax+Type.kind], TY_ERROR
    je .ret_base
    mov rdi, rbx                       ; f = field_access(ctx, base, e->name, loc)
    mov rsi, r14
    mov rdx, [r12+Expr.name]
    LOC_CX r12+Expr.loc
    call field_access
    mov r15, rax
    test r13d, r13d                    ; inside a constructor, a field of `this` must have a
    jnz .ret_f                         ; value before it is read
    cmp dword [r15+CExpr.kind], CE_FIELD
    jne .ret_f
    cmp byte [rbx+FnCtx.in_ctor], 0
    je .ret_f
    mov rax, [rbx+FnCtx.field_proxy]
    test rax, rax
    jz .ret_f
    cmp dword [r14+CExpr.kind], CE_VAR
    jne .ret_f
    mov rcx, [r14+CExpr.var]
    cmp rcx, [rbx+FnCtx.this_var]
    jne .ret_f
    mov ecx, [r15+CExpr.index]
    cmp ecx, [rbx+FnCtx.nfield_proxy]
    jge .ret_f
    mov rax, [rax+rcx*8]               ; p = ctx->field_proxy[f->index]
    mov esi, [rax+CVar.da]
    test esi, esi
    js .ret_f
    cmp byte [rbx+FnCtx.flow+Flow.dead], 0
    jne .ret_f
    mov rdi, rbx
    call da_is_assigned
    test eax, eax
    jnz .ret_f
    LOC_DI r12+Expr.loc
    lea rdx, [s_ctor_field]
    mov rcx, [r12+Expr.name]
    xor eax, eax
    call error_at
    mov ecx, [r15+CExpr.index]
    mov rax, [rbx+FnCtx.field_proxy]
    mov rax, [rax+rcx*8]
    mov esi, [rax+CVar.da]
    mov rdi, rbx
    call da_set_assigned
.ret_f:
    mov rax, r15
    EPILOGUE
.ret_base:
    mov rax, r14
    EPILOGUE

    ; ---- t.0
.tfield:
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    xor edx, edx
    call place_expr
    mov r14, rax
    mov r15, [r14+CExpr.type]
    cmp dword [r15+Type.kind], TY_ERROR
    je .ret_base
    cmp dword [r15+Type.kind], TY_TUPLE
    je .is_tuple
    mov rdi, r15
    call type_str
    mov r8, rax
    lea rdx, [s_tuple_pick]
    mov rcx, [r12+Expr.ival]
    jmp .say
.is_tuple:
    mov rax, [r12+Expr.ival]
    movsxd rcx, dword [r15+Type.nargs]
    cmp rax, rcx
    jb .tuple_ok
    lea rdx, [s_tuple_range]
    mov ecx, [r15+Type.nargs]
    mov r8, rax
    jmp .say
.tuple_ok:
    mov rcx, [r15+Type.args]
    mov rsi, [rcx+rax*8]
    mov edi, CE_TUPLE_GET
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rax+CExpr.a], r14
    mov rcx, [r12+Expr.ival]
    mov [rax+CExpr.index], ecx
    EPILOGUE

    ; ---- a[i]
.index:
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    xor edx, edx
    call place_expr
    mov r14, rax                       ; base
    mov r15, [r14+CExpr.type]          ; bt
    mov eax, [r15+Type.kind]
    cmp eax, TY_ERROR
    jne .ix_py
    mov rdi, rbx                       ; the index is still checked
    mov rsi, [r12+Expr.b]
    xor edx, edx
    call check_expr
    jmp .ret_base
.ix_py:
    cmp eax, TY_PY
    jne .ix_seq
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    xor edx, edx
    call check_expr
    mov [rsp+24], rax                  ; k
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .have_pk
    mov rdi, rbx                       ; pk = py_from(ctx, k, e->b->loc)
    mov rsi, rax
    mov rax, [r12+Expr.b]
    LOC_DX rax+Expr.loc
    call py_from
.have_pk:
    test rax, rax
    jnz .pk_ok
    mov rax, [rsp+24]
    mov rdi, [rax+CExpr.type]
    call type_str
    mov rcx, rax
    lea rdx, [s_py_key]
    mov rax, [r12+Expr.b]
    LOC_DI rax+Expr.loc
    xor eax, eax
    call error_at
    LOC_DI r12+Expr.loc
    call ce_error
    EPILOGUE
.pk_ok:
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret_rax
    mov [rsp], rax                     ; ce_intr(I_PY_GETITEM, t_py, loc, 2, base, pk)
    mov edi, I_PY_GETITEM
    mov rsi, [t_py]
    LOC_DX r12+Expr.loc
    mov r8d, 2
    mov r9, r14
    xor eax, eax
    call ce_intr
.ret_rax:
    EPILOGUE
.ix_seq:
    cmp eax, TY_LIST
    je .ix_list
    cmp eax, TY_STRING
    jne .ix_map
.ix_list:
    mov rax, [t_byte]                  ; et = list ? bt->elem : byte
    cmp dword [r15+Type.kind], TY_LIST
    jne .have_et
    mov rax, [r15+Type.elem]
.have_et:
    mov [rsp+32], rax
    mov rdi, [r12+Expr.b]              ; `a[-1]`: counted from the end
    lea rsi, [rsp+16]
    call neg_literal
    test al, al
    jz .plain_index
    mov rdi, [rsp+16]
    mov rsi, [t_int]
    LOC_DX r12+Expr.loc
    call ce_int
    mov rdi, r14
    mov rsi, rax
    mov rdx, [rsp+32]
    mov ecx, 1
    LOC_R8 r12+Expr.loc
    call ce_index
    mov dword [rax+CExpr.index2], 1    ; counted from the end
    EPILOGUE
.plain_index:
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    mov rdx, [t_int]
    lea rcx, [s_an_index]
    call check_expr_to
    mov rdi, r14
    mov rsi, rax
    mov rdx, [rsp+32]
    mov ecx, 1
    LOC_R8 r12+Expr.loc
    call ce_index
    EPILOGUE
.ix_map:
    cmp eax, TY_MAP
    jne .ix_other
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    mov rdx, [r15+Type.elem]
    lea rcx, [s_the_key]
    call check_expr_to
    mov [rsp+24], rax
    mov edi, CE_MAP_GET
    mov rsi, [r15+Type.val]
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rax+CExpr.a], r14
    mov rcx, [rsp+24]
    mov [rax+CExpr.b], rcx
    mov byte [rax+CExpr.checked], 1
    EPILOGUE
.ix_other:
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    xor edx, edx
    call check_expr
    mov eax, [r15+Type.kind]
    cmp eax, TY_OPT
    jne .o_set
    mov rdi, r15
    call type_str
    mov rcx, rax
    lea rdx, [s_idx_opt]
    jmp .say
.o_set:
    cmp eax, TY_SET
    jne .o_tuple
    lea rdx, [s_idx_set]
    jmp .say
.o_tuple:
    cmp eax, TY_TUPLE
    jne .o_else
    lea rdx, [s_idx_tuple]
    jmp .say
.o_else:
    mov rdi, r15
    call type_str
    mov rcx, rax
    lea rdx, [s_idx_else]
.say:                                  ; error_at(e->loc, rdx, rcx, r8) and an error expression
    LOC_DI r12+Expr.loc
    xor eax, eax
    call error_at
    LOC_DI r12+Expr.loc
    call ce_error
    EPILOGUE

; CExpr *check_place(FnCtx *ctx, Expr *e, bool for_write, const char *what)
;   rdi = ctx, rsi = e, dl = for_write, rcx = what.   rbx = ctx, r12 = e, r13 = what, r14d = for_write
;   The place an assignment (or a ref argument) changes, with the checks that it may.
check_place:
    PROLOGUE 4, 0
    mov rbx, rdi
    mov r12, rsi
    movzx r14d, dl
    mov r13, rcx
    call place_expr                    ; (ctx, e, for_write in place)
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .out
    test r14d, r14d
    jz .out
    cmp dword [rax+CExpr.kind], CE_INTR    ; assigning to a `weak` field: the cell is what is stored
    jne .check
    cmp dword [rax+CExpr.op], I_WEAK_GET
    jne .check
    mov rcx, [rax+CExpr.args]
    mov rax, [rcx]
.check:
    mov r14, rax
    mov rdi, rbx
    mov rsi, rax
    LOC_DX r12+Expr.loc
    mov r8, r13
    mov r9d, 1
    call require_writable
    test al, al
    mov rax, r14
    jnz .out
    LOC_DI r12+Expr.loc
    call ce_error
.out:
    EPILOGUE

; ===========================================================================
; Operators
; ===========================================================================

section .rodata
s_cmp_with:     db "cannot compare `%s` with `%s`", 10, "note: only two values of the same type can be compared", 0
s_no_order:     db "`%s` cannot be used on `%s`: it has no order", 0
s_compare_sig:  db "to compare `%s` values, its `compare` method must be `int compare(%s other)`", 0
s_compare:      db "compare", 0
s_before_in:    db "the value before `in`", 0
s_in_needs:     db "`in` needs a list, set, map, string or range on its right, but this is `%s`", 0
s_plus_string:  db "`+` joins two strings, but the other side is `%s`", 10, "help: put the value in the text, as in `", 34, "total: {value}", 34, "`, or convert it with `string(value)`", 0
s_cannot_join:  db "cannot join a `%s` and a `%s`", 0
s_repeat_count: db "the repeat count", 0
s_shift_whole:  db "`%s` works on whole numbers, not `%s` and `%s`", 0
s_op_cannot:    db "`%s` cannot be used on `%s` and `%s`", 10, "note: it works on two numbers of the same kind", 0
s_op_none:      db "`%s` cannot be used on a value that may be `none`", 10, "note: the %s side is `%s`: a number, or `none`", 10, "help: test it against `none` first, or give a fallback, as in `(x ?? 0)`", 0
s_left:         db "left", 0
s_right:        db "right", 0
s_same_kind:    db "`%s` needs both sides to be the same kind of number, but they are `%s` and `%s`", 10, "help: convert one, as in `%s(...)`", 0
s_whole_only:   db "`%s` works on whole numbers only", 0
s_unexpected_op: db "unexpected operator", 0
s_int_overflow: db "this calculation overflows `int`", 0
s_div_zero:     db "division by zero", 0
section .text

; static bool fold_int(int op, int64_t a, int64_t b, int64_t *out, bool *err)
;   edi = op, rsi = a, rdx = b, rcx = out, r8 = err.
;   Adds, subtracts or multiplies two literals: *out is the wrapped result, *err says
;   whether it overflowed. False for any other operator.
fold_int:
    mov byte [r8], 0
    mov rax, rsi
    cmp edi, OP_ADD
    je .add
    cmp edi, OP_SUB
    je .sub
    cmp edi, OP_MUL
    je .mul
    xor eax, eax
    ret
.add:
    add rax, rdx
    jmp .done
.sub:
    sub rax, rdx
    jmp .done
.mul:
    imul rax, rdx
.done:
    mov [rcx], rax
    seto al
    mov [r8], al
    mov eax, 1
    ret

; static CExpr *adapt_literal(FnCtx *ctx, CExpr *e, Type *other)    rdi = ctx, rsi = e, rdx = other
;   A literal that is not yet of the other operand's type takes that type if it can.
;   rbx = ctx, r12 = e, r13 = other
adapt_literal:
    PROLOGUE 3, 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp dword [r12+CExpr.kind], CE_INT
    jne .float
    mov rdi, [r12+CExpr.type]
    call type_is_int
    test al, al
    jz .float
    mov rdi, r13
    call type_is_number
    test al, al
    jz .float
    cmp [r12+CExpr.type], r13
    je .float
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call try_coerce
    test rax, rax
    jnz .out
.float:
    cmp dword [r12+CExpr.kind], CE_FLOAT
    jne .same
    mov rdi, r13
    call type_is_float
    test al, al
    jz .same
    cmp [r12+CExpr.type], r13
    je .same
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call try_coerce
    test rax, rax
    jnz .out
.same:
    mov rax, r12
.out:
    EPILOGUE

; static const char *op_text(int tok)      edi = tok
op_text:
    jmp tok_name

; CExpr *show_expr(FnCtx *ctx, CExpr *e, Loc loc)    rdi = ctx, rsi = e, rdx:ecx = loc
;   The text form of a value: a one-part string builder around it.   rbx = e, r12 = s
show_expr:
    mov rax, [rsi+CExpr.type]
    cmp rax, [t_string]
    je .same
    cmp dword [rax+Type.kind], TY_ERROR
    je .same
    PROLOGUE 2, 0
    mov rbx, rsi
    mov rsi, [t_string]
    mov edi, CE_STRBUILD
    call ce_new
    mov r12, rax
    mov dword [r12+CExpr.nargs], 1
    mov edi, 8
    call xalloc
    mov [r12+CExpr.args], rax
    mov [rax], rbx
    mov edi, 8
    call xalloc
    mov [r12+CExpr.fmts], rax
    mov rax, r12
    EPILOGUE
.same:
    mov rax, rsi
    ret

; static CExpr *equality(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc)
;   edi.. : rdi = ctx, esi = tok, rdx = l, rcx = r, r8:r9d = loc.   `==` and `!=`.
;   rbx = ctx, r12 = l, r13 = r, r14:r15d = loc;  [rsp] = ne, [rsp+8] = x / value,
;   [rsp+16] = sv (a StmtVec: data, len, cap)
equality:
    PROLOGUE 5, 48
    mov rbx, rdi
    xor eax, eax
    cmp esi, T_NE
    sete al
    mov [rsp], eax
    mov r12, rdx
    mov r13, rcx
    mov r14, r8
    mov r15d, r9d
    cmp dword [r12+CExpr.kind], CE_NONE    ; comparisons with none
    je .with_none
    cmp dword [r13+CExpr.kind], CE_NONE
    jne .plain
.with_none:
    mov rax, r13                       ; x = the side that is not `none`
    cmp dword [r12+CExpr.kind], CE_NONE
    jne .have_x
    mov rax, r13
    jmp .x_set
.have_x:
    mov rax, r12
.x_set:
    mov [rsp+8], rax
    cmp dword [rax+CExpr.kind], CE_NONE    ; none == none
    jne .x_real
    mov edi, [rsp]
    xor edi, 1
    mov rsi, r14
    mov edx, r15d
    call ce_bool
    EPILOGUE
.x_real:
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_OPT
    je .opt_has
    mov rdi, rax                       ; a plain T is never none
    call is_pure
    test eax, eax
    jz .impure
    mov edi, [rsp]
    mov rsi, r14
    mov edx, r15d
    call ce_bool
    EPILOGUE
.impure:                               ; ... but x is still evaluated for its effects
    mov rdi, [rsp+8]
    call cs_expr
    mov qword [rsp+16], 0
    mov qword [rsp+24], 0
    lea rdi, [rsp+16]
    mov rsi, rax
    call vec_push_ptr
    mov edi, [rsp]
    mov rsi, r14
    mov edx, r15d
    call ce_bool
    mov rdx, rax
    mov rdi, [rsp+16]
    mov rsi, [rsp+24]
    mov rcx, [t_bool]
    mov r8, r14
    mov r9d, r15d
    call ce_block
    EPILOGUE
.opt_has:
    mov edi, CE_OPT_HAS
    mov rsi, [t_bool]
    mov rdx, r14
    mov ecx, r15d
    call ce_new
    mov rcx, [rsp+8]
    mov [rax+CExpr.a], rcx
    cmp dword [rsp], 0
    jne .out
    mov rdi, rax
    call ce_not
.out:
    EPILOGUE
.plain:
    mov rdi, rbx                       ; l = adapt_literal(ctx, l, r->type); r = adapt_literal(ctx, r, l->type)
    mov rsi, r12
    mov rdx, [r13+CExpr.type]
    call adapt_literal
    mov r12, rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [r12+CExpr.type]
    call adapt_literal
    mov r13, rax
    mov rdi, [r12+CExpr.type]
    mov rsi, [r13+CExpr.type]
    call unify_types
    mov [rsp+8], rax                   ; u
    test rax, rax
    jnz .unified
    mov rdi, [r12+CExpr.type]
    call type_str
    mov [rsp+16], rax
    mov rdi, [r13+CExpr.type]
    call type_str
    mov rcx, [rsp+16]
    mov r8, rax
    mov rdi, r14
    mov esi, r15d
    lea rdx, [s_cmp_with]
    xor eax, eax
    call error_at
    xor edi, edi
    mov rsi, r14
    mov edx, r15d
    call ce_bool
    EPILOGUE
.unified:
    mov eax, [rax+Type.kind]
    cmp eax, TY_EMPTY_LIST
    je .always
    cmp eax, TY_EMPTY_BRACES
    jne .both
.always:                               ; two empty literals are equal
    mov edi, [rsp]
    xor edi, 1
    mov rsi, r14
    mov edx, r15d
    call ce_bool
    EPILOGUE
.both:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [rsp+8]
    mov rcx, r14
    mov r8d, r15d
    xor r9d, r9d
    call coerce
    mov r12, rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [rsp+8]
    mov rcx, r14
    mov r8d, r15d
    xor r9d, r9d
    call coerce
    mov rdx, rax
    mov edi, OP_EQ
    cmp dword [rsp], 0
    je .eq
    mov edi, OP_NE
.eq:
    mov rsi, r12
    mov rcx, r14
    mov r8d, r15d
    call ce_cmp
    EPILOGUE

; static CExpr *ordering(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc)
;   rdi = ctx, esi = tok, rdx = l, rcx = r, r8:r9d = loc.   `<`, `<=`, `>`, `>=`.
;   rbx = ctx, r12 = l, r13 = r, r14:r15d = loc;  [rsp] = tok, [rsp+8] = u, [rsp+16] = c
ordering:
    PROLOGUE 5, 32
    mov rbx, rdi
    mov [rsp], esi
    mov r12, rdx
    mov r13, rcx
    mov r14, r8
    mov r15d, r9d
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+CExpr.type]
    call adapt_literal
    mov r12, rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [r12+CExpr.type]
    call adapt_literal
    mov r13, rax
    mov rdi, [r12+CExpr.type]
    mov rsi, [r13+CExpr.type]
    call unify_types
    mov [rsp+8], rax
    test rax, rax
    jz .bad
    mov rdi, rax
    call type_is_ordered
    test al, al
    jz .bad
    mov rax, [rsp+8]
    cmp dword [rax+Type.kind], TY_PARAM
    jne .good
.bad:
    mov rax, [r12+CExpr.type]          ; a message, unless an operand was already an error
    cmp dword [rax+Type.kind], TY_ERROR
    je .false
    mov rax, [r13+CExpr.type]
    cmp dword [rax+Type.kind], TY_ERROR
    je .false
    cmp qword [rsp+8], 0
    je .no_common
    mov edi, [rsp]
    call op_text
    mov [rsp+16], rax
    mov rdi, [rsp+8]
    call type_str
    mov rcx, [rsp+16]
    mov r8, rax
    lea rdx, [s_no_order]
    jmp .say
.no_common:
    mov rdi, [r12+CExpr.type]
    call type_str
    mov [rsp+16], rax
    mov rdi, [r13+CExpr.type]
    call type_str
    mov rcx, [rsp+16]
    mov r8, rax
    lea rdx, [s_cmp_with]
.say:
    mov rdi, r14
    mov esi, r15d
    xor eax, eax
    call error_at
.false:
    xor edi, edi
    mov rsi, r14
    mov edx, r15d
    call ce_bool
    EPILOGUE
.good:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [rsp+8]
    mov rcx, r14
    mov r8d, r15d
    xor r9d, r9d
    call coerce
    mov r12, rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [rsp+8]
    mov rcx, r14
    mov r8d, r15d
    xor r9d, r9d
    call coerce
    mov r13, rax
    mov eax, [rsp]                     ; op = the comparison for this token
    mov edi, OP_GE
    cmp eax, T_LT
    jne .not_lt
    mov edi, OP_LT
    jmp .have_op
.not_lt:
    cmp eax, T_LE
    jne .not_le
    mov edi, OP_LE
    jmp .have_op
.not_le:
    cmp eax, T_GT
    jne .have_op
    mov edi, OP_GT
.have_op:
    mov rsi, r12
    mov rdx, r13
    mov rcx, r14
    mov r8d, r15d
    call ce_cmp
    mov [rsp+16], rax
    mov rcx, [rsp+8]
    mov eax, [rcx+Type.kind]
    cmp eax, TY_STRUCT
    je .compare
    cmp eax, TY_CLASS
    jne .done
.compare:                              ; a struct or class is ordered by its `compare` method
    lea rdi, [s_compare]
    call intern
    mov rdi, [rsp+8]
    mov rsi, rax
    call find_method
    mov rcx, [rax+Method.impl]
    test rcx, rcx
    jnz .have_impl
    mov rdi, [rsp+8]                   ; f = method_instance(u, m->decl, NULL, 0)
    mov rsi, [rax+Method.decl]
    xor edx, edx
    xor ecx, ecx
    call method_instance
    mov rcx, rax
.have_impl:
    mov r13, rcx                       ; f
    mov rax, [rsp+8]
    mov rdx, [r13+Func.ret]
    cmp rdx, [t_int]
    jne .bad_compare
    mov rdx, [r13+Func.params]
    mov rdx, [rdx]
    cmp [rdx+CVar.type], rax
    je .compare_ok
.bad_compare:
    mov rdi, [rsp+8]
    call type_str
    mov rcx, rax
    mov r8, rax
    lea rdx, [s_compare_sig]
    jmp .say
.compare_ok:
    mov rax, [rsp+16]
    mov [rax+CExpr.fn], r13
.done:
    mov rax, [rsp+16]
    EPILOGUE

; static CExpr *membership(FnCtx *ctx, CExpr *l, CExpr *r, Loc loc)
;   rdi = ctx, rsi = l, rdx = r, rcx:r8d = loc.   `l in r`.
;   rbx = ctx, r12 = l, r13 = r, r14:r15d = loc;  [rsp] = outgoing argument, [rsp+8] = op,
;   [rsp+16] = type that l must have
membership:
    PROLOGUE 5, 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15d, r8d
    mov rcx, [r13+CExpr.type]
    mov eax, [rcx+Type.kind]
    cmp eax, TY_LIST
    jne .not_list
    mov dword [rsp+8], I_LIST_CONTAINS
    mov rax, [rcx+Type.elem]
    jmp .contains
.not_list:
    cmp eax, TY_SET
    je .set
    cmp eax, TY_MAP
    jne .not_set
.set:
    mov dword [rsp+8], I_MAP_HAS
    mov rax, [rcx+Type.elem]
    jmp .contains
.not_set:
    cmp eax, TY_STRING
    jne .not_string
    mov rax, [r12+CExpr.type]
    cmp rax, [t_char]
    jne .string_in
    mov rsi, [t_string]                ; a char is searched for as a one-letter string
    mov edi, I_STR_FROM_CHAR
    mov rdx, r14
    mov ecx, r15d
    mov r8d, 1
    mov r9, r12
    xor eax, eax
    call ce_intr
    mov r12, rax
.string_in:
    mov dword [rsp+8], I_STR_CONTAINS
    mov rax, [t_string]
    jmp .contains
.not_string:
    cmp eax, TY_RANGE
    jne .not_range
    mov dword [rsp+8], I_RANGE_HAS
    mov rax, [t_int]
    jmp .contains
.not_range:
    JE_ANY eax, .false, TY_EMPTY_LIST, TY_EMPTY_BRACES, TY_ERROR
    mov rdi, rcx
    call type_str
    mov rcx, rax
    mov rdi, r14
    mov esi, r15d
    lea rdx, [s_in_needs]
    xor eax, eax
    call error_at
.false:
    xor edi, edi
    mov rsi, r14
    mov edx, r15d
    call ce_bool
    EPILOGUE
.contains:                             ; ce_intr(op, bool, loc, 2, r, coerce(ctx, l, wanted, loc, ...))
    mov rdx, rax
    mov rdi, rbx
    mov rsi, r12
    mov rcx, r14
    mov r8d, r15d
    lea r9, [s_before_in]
    call coerce
    mov [rsp], rax
    mov edi, [rsp+8]
    mov rsi, [t_bool]
    mov rdx, r14
    mov ecx, r15d
    mov r8d, 2
    mov r9, r13
    xor eax, eax
    call ce_intr
    EPILOGUE

; CExpr *binary_values(FnCtx *ctx, int tok, CExpr *l, CExpr *r, Loc loc)
;   rdi = ctx, esi = tok, rdx = l, rcx = r, r8:r9d = loc.
;   The core expression for `l tok r`, both sides already checked.
;   rbx = ctx, r12 = l, r13 = r, r14:r15d = loc;  [rsp] = outgoing stack argument,
;   [rsp+8] = tok, [rsp+16] = lt, [rsp+24] = rt, [rsp+32] = u, [rsp+40] = op,
;   [rsp+44] = wrapping, [rsp+45] = bitop, [rsp+48] .. [rsp+72] = scratch (the format for
;   .three at [rsp+64])
binary_values:
    PROLOGUE 5, 80
    mov rbx, rdi
    mov [rsp+8], esi
    mov r12, rdx
    mov r13, rcx
    mov r14, r8
    mov r15d, r9d
    mov rax, [r12+CExpr.type]
    mov rcx, [r13+CExpr.type]
    cmp dword [rax+Type.kind], TY_ERROR
    je .error
    cmp dword [rcx+Type.kind], TY_ERROR
    je .error
    cmp dword [rax+Type.kind], TY_PY
    je .py
    cmp dword [rcx+Type.kind], TY_PY
    je .py
    mov [rsp+16], rax                  ; lt, rt
    mov [rsp+24], rcx
    mov esi, [rsp+8]
    cmp esi, T_EQ
    je .eq
    cmp esi, T_NE
    je .eq
    JE_ANY esi, .ord, T_LT, T_LE, T_GT, T_GE
    cmp esi, K_IN
    jne .arith
    mov rdi, rbx                       ; membership(ctx, l, r, loc)
    mov rsi, r12
    mov rdx, r13
    mov rcx, r14
    mov r8d, r15d
    call membership
    EPILOGUE
.eq:
    mov rdi, rbx
    mov rdx, r12
    mov rcx, r13
    mov r8, r14
    mov r9d, r15d
    call equality
    EPILOGUE
.ord:
    mov rdi, rbx
    mov rdx, r12
    mov rcx, r13
    mov r8, r14
    mov r9d, r15d
    call ordering
    EPILOGUE
.py:
    mov rdi, rbx
    mov esi, [rsp+8]
    mov rdx, r12
    mov rcx, r13
    mov r8, r14
    mov r9d, r15d
    call py_binary
    EPILOGUE
.error:
    mov rdi, r14
    mov esi, r15d
    call ce_error
    EPILOGUE

.arith:
    mov rax, [rsp+16]                  ; lt
    mov rcx, [rsp+24]                  ; rt
    cmp esi, T_PLUS
    jne .repeat
    mov rdx, [t_string]
    cmp rax, rdx
    jne .lt_not_string
    cmp rcx, rdx
    jne .other_is_rt
    mov rsi, [t_string]                ; string + string
    mov edi, I_STR_CONCAT
    jmp .intr2
.lt_not_string:
    cmp rcx, rdx
    jne .lists
    mov rdi, rax                       ; the other side is the left one
    jmp .join_msg
.other_is_rt:
    mov rdi, rcx
.join_msg:                             ; `+` joins two strings
    call type_str
    mov rcx, rax
    lea rdx, [s_plus_string]
    jmp .say
.lists:
    mov rax, [rsp+16]
    mov rcx, [rsp+24]
    mov edx, [rax+Type.kind]
    cmp edx, TY_LIST
    je .l_ok
    cmp edx, TY_EMPTY_LIST
    jne .repeat
.l_ok:
    mov edx, [rcx+Type.kind]
    cmp edx, TY_LIST
    je .r_ok
    cmp edx, TY_EMPTY_LIST
    jne .repeat
.r_ok:
    mov rdi, rax                       ; u = unify_types(lt, rt)
    mov rsi, rcx
    call unify_types
    mov [rsp+32], rax
    test rax, rax
    jnz .joined
    mov rdi, [rsp+16]
    call type_str
    mov [rsp+48], rax
    mov rdi, [rsp+24]
    call type_str
    mov rcx, [rsp+48]
    mov r8, rax
    lea rdx, [s_cannot_join]
    jmp .say
.joined:
    cmp dword [rax+Type.kind], TY_EMPTY_LIST
    jne .concat
    mov rax, r12
    EPILOGUE
.concat:
    mov rdi, rbx                       ; ce_intr(I_LIST_CONCAT, u, loc, 2, coerce(l), coerce(r))
    mov rsi, r12
    mov rdx, rax
    mov rcx, r14
    mov r8d, r15d
    xor r9d, r9d
    call coerce
    mov [rsp+48], rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [rsp+32]
    mov rcx, r14
    mov r8d, r15d
    xor r9d, r9d
    call coerce
    mov [rsp], rax
    mov edi, I_LIST_CONCAT
    mov rsi, [rsp+32]
    mov rdx, r14
    mov ecx, r15d
    mov r8d, 2
    mov r9, [rsp+48]
    xor eax, eax
    call ce_intr
    EPILOGUE
.repeat:                               ; list * count
    cmp dword [rsp+8], T_STAR
    jne .shifts
    mov rax, [rsp+16]
    cmp dword [rax+Type.kind], TY_LIST
    jne .shifts
    mov rdi, [rsp+24]
    call type_is_int
    test al, al
    jz .shifts
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [t_int]
    mov rcx, r14
    mov r8d, r15d
    lea r9, [s_repeat_count]
    call coerce
    mov [rsp], rax
    mov edi, I_LIST_REPEAT
    mov rsi, [rsp+16]
    mov rdx, r14
    mov ecx, r15d
    mov r8d, 2
    mov r9, r12
    xor eax, eax
    call ce_intr
    EPILOGUE
.shifts:
    mov eax, [rsp+8]
    cmp eax, T_SHL
    je .shift
    cmp eax, T_SHR
    jne .numeric
.shift:
    mov rdi, [rsp+16]
    call type_is_int
    test al, al
    jz .shift_bad
    mov rdi, [rsp+24]
    call type_is_int
    test al, al
    jnz .shift_ok
.shift_bad:
    lea rax, [s_shift_whole]
    mov [rsp+64], rax
    jmp .three
.shift_ok:
    mov rdi, rbx                       ; amt = try_coerce(ctx, r, t_int) or a conversion
    mov rsi, r13
    mov rdx, [t_int]
    call try_coerce
    test rax, rax
    jnz .have_amt
    mov edi, CE_CONV
    mov rsi, [t_int]
    mov rdx, r14
    mov ecx, r15d
    call ce_new
    mov [rax+CExpr.a], r13
.have_amt:
    mov rdx, rax
    mov edi, OP_SHR
    cmp dword [rsp+8], T_SHL
    jne .shift_op
    mov edi, OP_SHL
.shift_op:
    mov rsi, r12
    mov rcx, [rsp+16]
    mov r8, r14
    mov r9d, r15d
    call ce_bin
    EPILOGUE

.numeric:
    mov word [rsp+44], 0
    mov ecx, [rsp+8]
    JE_ANY ecx, .is_wrapping, T_PLUSW, T_MINUSW, T_STARW
    JE_ANY ecx, .is_bitop, T_AMP, T_PIPE, T_CARET
    jmp .flags_done
.is_wrapping:
    mov byte [rsp+44], 1
    jmp .flags_done
.is_bitop:
    mov byte [rsp+45], 1
.flags_done:
    mov rdi, [rsp+16]
    call type_is_number
    test al, al
    jz .not_numbers
    mov rdi, [rsp+24]
    call type_is_number
    test al, al
    jnz .numbers
.not_numbers:
    mov rax, [rsp+16]                  ; opt = the side that is a number or `none`, the left one first
    mov [rsp+56], rax
    cmp dword [rax+Type.kind], TY_OPT
    jne .opt_right
    mov rdi, [rax+Type.elem]
    call type_is_number
    test al, al
    jnz .opt_side
.opt_right:
    mov rax, [rsp+24]
    mov [rsp+56], rax
    cmp dword [rax+Type.kind], TY_OPT
    jne .no_opt
    mov rdi, [rax+Type.elem]
    call type_is_number
    test al, al
    jnz .opt_side
.no_opt:
    lea rax, [s_op_cannot]
    mov [rsp+64], rax
    jmp .three
.opt_side:                             ; [rsp+56] = opt
    mov edi, [rsp+8]
    call op_text
    mov [rsp+48], rax
    mov rdi, [rsp+56]
    call type_str
    mov r9, rax
    lea r8, [s_left]                   ; opt == lt ? "left" : "right"
    lea rax, [s_right]
    mov rcx, [rsp+56]
    cmp rcx, [rsp+16]
    cmovne r8, rax
    mov rcx, [rsp+48]
    lea rdx, [s_op_none]
    jmp .say
.numbers:
    mov rdi, rbx                       ; l = adapt_literal(l, rt); r = adapt_literal(r, l->type)
    mov rsi, r12
    mov rdx, [rsp+24]
    call adapt_literal
    mov r12, rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [r12+CExpr.type]
    call adapt_literal
    mov r13, rax
    mov rdi, [r12+CExpr.type]
    mov rsi, [r13+CExpr.type]
    call unify_types
    mov [rsp+32], rax
    test rax, rax
    jnz .have_u
    lea rax, [s_same_kind]             ; the two sides are different kinds of number
    mov [rsp+64], rax
    jmp .three
.have_u:
    cmp byte [rsp+44], 0
    jne .need_int
    cmp byte [rsp+45], 0
    je .coerced
.need_int:
    mov rdi, rax
    call type_is_int
    test al, al
    jnz .coerced
    mov edi, [rsp+8]
    call op_text
    mov rcx, rax
    lea rdx, [s_whole_only]
    jmp .say
.coerced:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [rsp+32]
    mov rcx, r14
    mov r8d, r15d
    xor r9d, r9d
    call coerce
    mov r12, rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [rsp+32]
    mov rcx, r14
    mov r8d, r15d
    xor r9d, r9d
    call coerce
    mov r13, rax
    mov eax, [rsp+8]                   ; op for the token
    cmp eax, T_PLUS
    je .op_add
    cmp eax, T_PLUSW
    je .op_add
    cmp eax, T_MINUS
    je .op_sub
    cmp eax, T_MINUSW
    je .op_sub
    cmp eax, T_STAR
    je .op_mul
    cmp eax, T_STARW
    je .op_mul
    mov ecx, OP_DIV
    cmp eax, T_SLASH
    je .op_set
    mov ecx, OP_MOD
    cmp eax, T_PERCENT
    je .op_set
    mov ecx, OP_BAND
    cmp eax, T_AMP
    je .op_set
    mov ecx, OP_BOR
    cmp eax, T_PIPE
    je .op_set
    mov ecx, OP_BXOR
    cmp eax, T_CARET
    je .op_set
    lea rdx, [s_unexpected_op]
    jmp .say
.op_add:
    mov ecx, OP_ADD
    jmp .op_set
.op_sub:
    mov ecx, OP_SUB
    jmp .op_set
.op_mul:
    mov ecx, OP_MUL
.op_set:
    mov [rsp+40], ecx
    ; --- two int literals: work it out now
    cmp dword [r12+CExpr.kind], CE_INT
    jne .float_fold
    cmp dword [r13+CExpr.kind], CE_INT
    jne .float_fold
    mov rax, [rsp+32]
    cmp rax, [t_int]
    jne .float_fold
    cmp byte [rsp+44], 0
    jne .float_fold
    mov edi, [rsp+40]
    mov rsi, [r12+CExpr.ival]
    mov rdx, [r13+CExpr.ival]
    lea rcx, [rsp+48]
    lea r8, [rsp+56]
    call fold_int
    test al, al
    jz .not_folded
    cmp byte [rsp+56], 0
    je .folded
    lea rdx, [s_int_overflow]
    jmp .say
.folded:
    mov rdi, [rsp+48]
    mov rsi, [rsp+32]
    mov rdx, r14
    mov ecx, r15d
    call ce_int
    EPILOGUE
.not_folded:
    mov eax, [rsp+40]
    cmp eax, OP_DIV
    je .divmod
    cmp eax, OP_MOD
    jne .build
.divmod:
    mov rcx, [r13+CExpr.ival]
    test rcx, rcx
    jnz .nonzero
    lea rdx, [s_div_zero]
    jmp .say
.nonzero:
    mov rax, [r12+CExpr.ival]
    mov rdx, 0x8000000000000000
    cmp rax, rdx                       ; INT64_MIN / -1 is left to run time
    jne .divide
    cmp rcx, -1
    je .build
.divide:
    cqo
    idiv rcx
    cmp dword [rsp+40], OP_DIV
    je .have_q
    mov rax, rdx
.have_q:
    mov rdi, rax
    mov rsi, [rsp+32]
    mov rdx, r14
    mov ecx, r15d
    call ce_int
    EPILOGUE
.float_fold:                           ; two float literals
    cmp dword [r12+CExpr.kind], CE_FLOAT
    jne .build
    cmp dword [r13+CExpr.kind], CE_FLOAT
    jne .build
    mov rax, [rsp+32]
    cmp rax, [t_float]
    jne .build
    mov eax, [rsp+40]
    cmp eax, OP_DIV
    jg .build
    movsd xmm0, [r12+CExpr.fval]
    movsd xmm1, [r13+CExpr.fval]
    cmp eax, OP_ADD
    jne .f_sub
    addsd xmm0, xmm1
    jmp .f_done
.f_sub:
    cmp eax, OP_SUB
    jne .f_mul
    subsd xmm0, xmm1
    jmp .f_done
.f_mul:
    cmp eax, OP_MUL
    jne .f_div
    mulsd xmm0, xmm1
    jmp .f_done
.f_div:
    divsd xmm0, xmm1
.f_done:
    movsd [rsp+48], xmm0
    mov edi, CE_FLOAT
    mov rsi, [rsp+32]
    mov rdx, r14
    mov ecx, r15d
    call ce_new
    mov rcx, [rsp+48]
    mov [rax+CExpr.fval], rcx
    EPILOGUE
.build:
    mov edi, [rsp+40]
    mov rsi, r12
    mov rdx, r13
    mov rcx, [rsp+32]
    mov r8, r14
    mov r9d, r15d
    call ce_bin
    mov cl, [rsp+44]
    mov [rax+CExpr.wrapping], cl
    or cl, [rsp+45]
    jz .built
    mov byte [rax+CExpr.checked], 0
.built:
    EPILOGUE

.intr2:                                ; ce_intr(edi, rsi, loc, 2, l, r)
    mov rdx, r14
    mov ecx, r15d
    mov r8d, 2
    mov r9, r12
    mov [rsp], r13
    xor eax, eax
    call ce_intr
    EPILOGUE
.three:                               ; error with the format at [rsp+64] and op_text(tok), type_str(lt),
    mov edi, [rsp+8]                   ; type_str(rt) (and type_str(lt) again, for the 7th argument)
    call op_text
    mov [rsp+48], rax
    mov rdi, [rsp+16]
    call type_str
    mov [rsp+56], rax
    mov rdi, [rsp+24]
    call type_str
    mov r9, rax
    mov r8, [rsp+56]
    mov [rsp], r8
    mov rcx, [rsp+48]
    mov rdx, [rsp+64]
.say:                                  ; error_at(loc, ...) and an error expression
    mov rdi, r14
    mov esi, r15d
    xor eax, eax
    call error_at
    mov rdi, r14
    mov esi, r15d
    call ce_error
    EPILOGUE

; ===========================================================================
; Binary, unary and chained comparison expressions
; ===========================================================================

section .rodata
s_left_and:     db "the left side of `&&`", 0
s_left_or:      db "the left side of `||`", 0
s_right_and:    db "the right side of `&&`", 0
s_right_or:     db "the right side of `||`", 0
s_qq_plain:     db "`??` gives a fallback for a value that may be `none`, but the left side is a plain `%s`", 10, "help: a plain value is never `none`, so the fallback can be removed", 0
s_fallback:     db "the fallback after `??`", 0
s_too_small:    db "this number is too small for `int`", 0
s_bang_operand: db "the operand of `!`", 0
s_minus_num:    db "`-` needs a number, but this is `%s`", 0
s_minus_unsigned: db "`-` cannot be used on `%s`, which has no negative values", 0
s_tilde_whole:  db "`~` needs a whole number, but this is `%s`", 0
section .text

; static CExpr *check_binary(FnCtx *ctx, Expr *e, Type *expected)
;   rdi = ctx, rsi = e, rdx = expected.   `&&`, `||`, `??`, and the operators that are
;   checked on two finished values (binary_values).
;   rbx = ctx, r12 = e, r13 = expected / l, r14 = r, r15 = c / mark;
;   [rsp] = sv (StmtVec: data, len|cap), [rsp+16] = save (the saved ctx->out), [rsp+24] = t,
;   [rsp+32] = T
check_binary:
    PROLOGUE 5, 48
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [r12+Expr.op]
    cmp eax, T_ANDAND
    je .logic
    cmp eax, T_OROR
    je .logic
    cmp eax, T_QQ
    je .qq
    ; ---- the ordinary kind: both sides are checked, then combined
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    xor edx, edx
    call check_expr
    mov r13, rax                       ; l
    xor edx, edx                       ; want = NULL ...
    cmp dword [r12+Expr.op], K_IN
    je .have_want
    mov rax, [r13+CExpr.type]
    mov ecx, [rax+Type.kind]           ; ... unless l is a collection, optional, struct, ...
    JE_ANY ecx, .typed, TY_OPT, TY_LIST, TY_ENUM, TY_STRUCT, TY_MAP, TY_SET, TY_TUPLE, TY_CLASS
    jmp .have_want
.typed:
    cmp dword [r12+Expr.op], T_STAR    ; (a list times a count has a different right side)
    je .have_want
    mov rdx, rax
.have_want:
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    call check_expr
    mov r14, rax                       ; r
    mov eax, [r12+Expr.op]
    cmp eax, T_EQ
    je .eq_side
    cmp eax, T_NE
    jne .combine
.eq_side:                              ; let an empty literal on the left take its type from the right
    mov rax, [r13+CExpr.type]
    mov ecx, [rax+Type.kind]
    cmp ecx, TY_EMPTY_LIST
    je .empty_left
    cmp ecx, TY_EMPTY_BRACES
    jne .combine
.empty_left:
    mov rdx, [r14+CExpr.type]
    cmp dword [rdx+Type.kind], TY_ERROR
    je .combine
    mov rdi, rbx
    mov rsi, r13
    call try_coerce
    test rax, rax
    jz .combine
    mov r13, rax
.combine:
    mov rdi, rbx
    mov esi, [r12+Expr.op]
    mov rdx, r13
    mov rcx, r14
    LOC_R8 r12+Expr.loc
    call binary_values
    EPILOGUE

.logic:                                ; a && b, a || b: b is checked knowing what a said
    cmp dword [r12+Expr.op], T_ANDAND
    lea rdx, [s_left_or]
    jne .left_what
    lea rdx, [s_left_and]
.left_what:
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    call check_cond
    mov r13, rax                       ; l
    mov r15d, [rbx+FnCtx.narrows+Vec_len]     ; mark
    xor edx, edx
    cmp dword [r12+Expr.op], T_ANDAND
    sete dl
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    call narrow_from_cond
    cmp dword [r12+Expr.op], T_ANDAND
    lea rdx, [s_right_or]
    jne .right_what
    lea rdx, [s_right_and]
.right_what:
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    call check_cond
    mov r14, rax                       ; r
    mov rdi, rbx
    mov esi, r15d
    call pop_narrows
    mov esi, CE_OR
    cmp dword [r12+Expr.op], T_ANDAND
    jne .logic_node
    mov esi, CE_AND
.logic_node:
    mov edi, esi
    mov rsi, [t_bool]
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rax+CExpr.a], r13
    mov [rax+CExpr.b], r14
    EPILOGUE

.qq:                                   ; a ?? b
    mov rdx, r13                       ; the left side is expected to be T? when T is expected
    test rdx, rdx
    jz .qq_left
    cmp dword [rdx+Type.kind], TY_OPT
    je .qq_left
    mov rdi, rdx
    call type_opt
    mov rdx, rax
.qq_left:
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    call check_expr
    mov r14, rax                       ; l
    mov rcx, [r14+CExpr.type]
    mov eax, [rcx+Type.kind]
    cmp eax, TY_ERROR
    jne .qq_none
    mov rdi, rbx                       ; the error stands, the fallback is still checked
    mov rsi, [r12+Expr.b]
    xor edx, edx
    call check_expr
    mov rax, r14
    EPILOGUE
.qq_none:
    cmp eax, TY_NONE
    jne .qq_opt
    mov rdi, rbx                       ; none ?? b is b
    mov rsi, [r12+Expr.b]
    mov rdx, r13
    call check_expr
    EPILOGUE
.qq_opt:
    cmp eax, TY_OPT
    je .qq_ok
    mov rdi, rcx
    call type_str
    mov rcx, rax
    LOC_DI r12+Expr.loc
    lea rdx, [s_qq_plain]
    xor eax, eax
    call error_at
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    xor edx, edx
    call check_expr
    LOC_DI r12+Expr.loc
    call ce_error
    EPILOGUE
.qq_ok:
    mov rcx, [r14+CExpr.type]
    mov rax, [rcx+Type.elem]
    mov [rsp+32], rax                  ; T
    mov qword [rsp], 0                 ; sv = {0}; the temporary for l is worked out first
    mov qword [rsp+8], 0
    mov rax, [rbx+FnCtx.out]
    mov [rsp+16], rax
    mov [rbx+FnCtx.out], rsp
    mov rdi, rbx
    mov rsi, r14
    call to_tmp
    mov [rsp+24], rax                  ; t
    mov rax, [rsp+16]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx                       ; r = check_expr(ctx, e->b, T)
    mov rsi, [r12+Expr.b]
    mov rdx, [rsp+32]
    call check_expr
    mov r13, rax                       ; r
    mov edi, CE_OPT_HAS
    mov rsi, [t_bool]
    LOC_DX r12+Expr.loc
    call ce_new
    mov rcx, [rsp+24]
    mov [rax+CExpr.a], rcx
    mov r15, rax                       ; has
    mov edi, CE_COND
    xor esi, esi
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rax+CExpr.a], r15
    mov r15, rax                       ; c
    mov rcx, [r13+CExpr.type]
    mov rdx, [r14+CExpr.type]          ; l->type
    cmp rcx, rdx
    je .qq_same
    cmp dword [rcx+Type.kind], TY_NONE
    jne .qq_inner
.qq_same:                              ; the fallback may itself be none: the result may be none too
    mov rdi, [rsp+24]
    call ce_copy
    mov [r15+CExpr.b], rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [r14+CExpr.type]
    mov rax, [r12+Expr.b]
    LOC_CX rax+Expr.loc
    lea r9, [s_fallback]
    call coerce
    mov [r15+CExpr.c], rax
    mov rax, [r14+CExpr.type]
    mov [r15+CExpr.type], rax
    jmp .qq_block
.qq_inner:
    mov rdi, [rsp+24]
    call ce_copy
    mov r14, rax
    mov edi, CE_OPT_GET
    mov rsi, [rsp+32]
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rax+CExpr.a], r14
    mov [r15+CExpr.b], rax
    mov rdi, rbx
    mov rsi, r13
    mov rdx, [rsp+32]
    mov rax, [r12+Expr.b]
    LOC_CX rax+Expr.loc
    lea r9, [s_fallback]
    call coerce
    mov [r15+CExpr.c], rax
    mov rax, [rsp+32]
    mov [r15+CExpr.type], rax
.qq_block:
    mov rdi, [rsp]
    mov rsi, [rsp+8]
    mov rdx, r15
    mov rcx, [r15+CExpr.type]
    LOC_R8 r12+Expr.loc
    call ce_block
    EPILOGUE

; static CExpr *check_unary(FnCtx *ctx, Expr *e, Type *expected)
;   rdi = ctx, rsi = e, rdx = expected.   `-x`, `!x`, `~x`.   rbx = ctx, r12 = e, r13 = a
check_unary:
    PROLOGUE 3, 0
    mov rbx, rdi
    mov r12, rsi
    mov rax, [r12+Expr.a]
    cmp dword [r12+Expr.op], T_MINUS
    jne .not_neg_lit
    cmp dword [rax+Expr.kind], E_INT
    jne .not_neg_lit
    mov rdx, [rax+Expr.ival]           ; -literal: the magnitude may be 2^63
    mov rcx, 0x8000000000000000
    cmp rdx, rcx
    jbe .lit_ok
    LOC_DI r12+Expr.loc
    lea rdx, [s_too_small]
    xor eax, eax
    call error_at
    LOC_DI r12+Expr.loc
    call ce_error
    EPILOGUE
.lit_ok:
    neg rdx
    mov rdi, rdx
    mov rsi, [t_int]
    LOC_DX r12+Expr.loc
    call ce_int
    EPILOGUE
.not_neg_lit:
    cmp dword [r12+Expr.op], T_BANG
    jne .operand
    mov rdi, rbx
    mov rsi, rax
    lea rdx, [s_bang_operand]
    call check_cond
    mov rdi, rax
    call ce_not
    EPILOGUE
.operand:
    mov r13, rdx                       ; expected, if it is a number
    xor edx, edx
    test r13, r13
    jz .check_a
    mov rdi, r13
    call type_is_number
    xor edx, edx
    test al, al
    jz .check_a
    mov rdx, r13
.check_a:
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    call check_expr
    mov r13, rax                       ; a
    mov rcx, [r13+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret_a
    cmp dword [r12+Expr.op], T_MINUS
    jne .tilde
    mov rdi, rcx
    call type_is_number
    test al, al
    jnz .is_number
    mov rdi, [r13+CExpr.type]
    call type_str
    mov rcx, rax
    lea rdx, [s_minus_num]
    jmp .say
.is_number:
    cmp dword [r13+CExpr.kind], CE_FLOAT
    jne .not_float
    mov edi, CE_FLOAT                  ; -(float literal): the sign bit is flipped
    mov rsi, [r13+CExpr.type]
    LOC_DX r12+Expr.loc
    call ce_new
    mov rcx, [r13+CExpr.fval]
    btc rcx, 63
    mov [rax+CExpr.fval], rcx
    EPILOGUE
.not_float:
    mov rdi, [r13+CExpr.type]
    call type_is_int
    test al, al
    jz .make_neg
    mov rdi, [r13+CExpr.type]
    call type_is_signed
    test al, al
    jnz .make_neg
    mov rdi, [r13+CExpr.type]
    call type_str
    mov rcx, rax
    lea rdx, [s_minus_unsigned]
    jmp .say
.make_neg:
    mov edi, CE_UNOP
    mov rsi, [r13+CExpr.type]
    LOC_DX r12+Expr.loc
    call ce_new
    mov dword [rax+CExpr.op], OP_NEG
    mov [rax+CExpr.a], r13
    mov r12, rax
    mov rdi, [r13+CExpr.type]
    call type_is_int
    mov [r12+CExpr.checked], al
    mov rax, r12
    EPILOGUE
.tilde:
    mov rdi, rcx
    call type_is_int
    test al, al
    jnz .make_not
    mov rdi, [r13+CExpr.type]
    call type_str
    mov rcx, rax
    lea rdx, [s_tilde_whole]
    jmp .say
.make_not:
    mov edi, CE_UNOP
    mov rsi, [r13+CExpr.type]
    LOC_DX r12+Expr.loc
    call ce_new
    mov dword [rax+CExpr.op], OP_BITNOT
    mov [rax+CExpr.a], r13
    EPILOGUE
.say:
    LOC_DI r12+Expr.loc
    xor eax, eax
    call error_at
    LOC_DI r12+Expr.loc
    call ce_error
    EPILOGUE
.ret_a:
    mov rax, r13
    EPILOGUE

; static CExpr *check_chain(FnCtx *ctx, Expr *e)      rdi = ctx, rsi = e
;   a < b < c: each operand is worked out once, and later ones only if needed.
;   rbx = ctx, r12 = e, r13d = n, r14 = result, r15d = i;
;   [rsp] = outer (StmtVec), [rsp+16] = save, [rsp+24] = prev, [rsp+32] = cmps,
;   [rsp+40] = blocks, [rsp+48] = cur
check_chain:
    PROLOGUE 5, 64
    mov rbx, rdi
    mov r12, rsi
    mov r13d, [r12+Expr.nitems]
    xor r14d, r14d
    mov qword [rsp], 0
    mov qword [rsp+8], 0
    mov rax, [rbx+FnCtx.out]
    mov [rsp+16], rax
    mov [rbx+FnCtx.out], rsp
    mov rax, [r12+Expr.items]
    mov rdi, rbx                       ; prev = to_tmp(ctx, check_expr(ctx, e->items[0], NULL))
    mov rsi, [rax]
    xor edx, edx
    call check_expr
    mov rdi, rbx
    mov rsi, rax
    call to_tmp
    mov [rsp+24], rax
    mov rax, [rsp+16]
    mov [rbx+FnCtx.out], rax
    movsxd rdi, r13d                   ; cmps = xalloc(8 n); blocks = xalloc(sizeof(StmtVec) n)
    shl rdi, 3
    call xalloc
    mov [rsp+32], rax
    movsxd rdi, r13d
    shl rdi, 4
    call xalloc
    mov [rsp+40], rax
    mov r15d, 1
.operand:                              ; built from the inside out
    cmp r15d, r13d
    jge .join
    mov rax, r15
    shl rax, 4
    add rax, [rsp+40]
    mov [rbx+FnCtx.out], rax           ; this operand's own statements go to blocks[i]
    mov rax, [r12+Expr.items]
    mov rdi, rbx
    mov rsi, [rax+r15*8]
    xor edx, edx
    call check_expr
    mov [rsp+48], rax
    lea eax, [r15+1]
    cmp eax, r13d
    jge .no_tmp
    mov rdi, rbx
    mov rsi, [rsp+48]
    call to_tmp
    mov [rsp+48], rax
.no_tmp:
    mov rax, [rsp+16]
    mov [rbx+FnCtx.out], rax
    mov rdi, [rsp+24]                  ; binary_values(ctx, e->ops[i-1], ce_copy(prev), cur, loc)
    call ce_copy
    mov rdx, rax
    mov rax, [r12+Expr.ops]
    mov esi, [rax+r15*4-4]
    mov rdi, rbx
    mov rcx, [rsp+48]
    LOC_R8 r12+Expr.loc
    call binary_values
    mov rcx, [rsp+32]
    mov [rcx+r15*8], rax
    mov rax, [rsp+48]
    mov [rsp+24], rax                  ; prev = cur
    inc r15d
    jmp .operand
.join:
    lea r15d, [r13-1]                  ; for (i = n - 1; i >= 1; i--)
.fold:
    cmp r15d, 1
    jl .outer
    mov rax, [rsp+32]
    mov rdi, [rax+r15*8]
    test r14, r14
    jz .have_c
    mov rsi, r14
    call ce_and
    mov rdi, rax
.have_c:
    mov rax, r15
    shl rax, 4
    add rax, [rsp+40]                  ; &blocks[i]
    cmp dword [rax+Vec_len], 0
    je .set_result
    mov rdx, rdi                       ; ce_block(blocks[i], c, t_bool, loc)
    mov rdi, [rax]
    mov rsi, [rax+8]
    mov rcx, [t_bool]
    LOC_R8 r12+Expr.loc
    call ce_block
    mov rdi, rax
.set_result:
    mov r14, rdi
    dec r15d
    jmp .fold
.outer:
    cmp dword [rsp+8], 0
    je .done
    mov rdi, [rsp]
    mov rsi, [rsp+8]
    mov rdx, r14
    mov rcx, [t_bool]
    LOC_R8 r12+Expr.loc
    call ce_block
    mov r14, rax
.done:
    mov rax, r14
    EPILOGUE

; ===========================================================================
; Literals: text, lists, sets and maps
; ===========================================================================

section .rodata
s_fmt_digits:   db "the format `%s` needs digits after `.`", 0
s_fmt_bad:      db "`%s` is not a format", 10, "help: use a width like `8`, decimal places like `.2`, or `x` for hexadecimal", 0
s_fmt_prec:     db "the format `%s` sets decimal places, which needs a number, but this is `%s`", 0
s_fmt_hex:      db "the format `x` needs a whole number, but this is `%s`", 0
s_text_void:    db "this gives no value, so there is nothing to put in the text", 0
s_elem_void:    db "this gives no value, so it cannot be a list element", 0
s_elem_mixed:   db "this element is `%s`, but the ones before it are `%s`", 10, "note: a list holds values of one type", 0
s_list_unknown: db "cannot work out what this list holds", 10, "help: write the variable's type, as in `int[] xs = [];`", 0
s_a_list_elem:  db "a list element", 0
s_item_mixed:   db "this %s is `%s`, but the ones before it are `%s`", 0
s_value_mixed:  db "this value is `%s`, but the ones before it are `%s`", 0
s_brace_unknown: db "cannot work out what this %s holds", 10, "help: write the variable's type", 0
s_not_hashable: db "`%s` cannot be a %s", 0
s_word_key:     db "key", 0
s_word_element: db "element", 0
s_word_map:     db "map", 0
s_word_set:     db "set", 0
s_word_map_key: db "map key", 0
s_word_set_elem: db "set element", 0
s_a_key:        db "a key", 0
s_a_set_elem:   db "a set element", 0
s_a_map_value:  db "a map value", 0
section .text

; static bool fmt_ok(const char *f, Type *t, Loc loc)    rdi = f, rsi = t, rdx:ecx = loc
;   Is f a valid format for a value of type t in a text literal: a width, decimal places
;   (numbers only) and `x` (whole numbers only), in that order?
;   rbx = f, r12 = t, r13:r14d = loc, r15 = p;  [rsp] = has_prec, [rsp+1] = has_x
fmt_ok:
    PROLOGUE 5, 16
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov r15, rdi
    mov word [rsp], 0
.width:
    movzx eax, byte [r15]
    sub eax, '0'
    cmp eax, 9
    ja .dot
    inc r15
    jmp .width
.dot:
    cmp byte [r15], '.'
    jne .hex
    inc r15
    movzx eax, byte [r15]
    sub eax, '0'
    cmp eax, 9
    jbe .places
    lea rdx, [s_fmt_digits]
    mov rcx, rbx
    jmp .say
.places:
    movzx eax, byte [r15]
    sub eax, '0'
    cmp eax, 9
    ja .places_done
    inc r15
    jmp .places
.places_done:
    mov byte [rsp], 1
.hex:
    cmp byte [r15], 'x'
    jne .end
    inc r15
    mov byte [rsp+1], 1
.end:
    cmp byte [r15], 0
    je .types
    lea rdx, [s_fmt_bad]
    mov rcx, rbx
    jmp .say
.types:
    cmp byte [rsp], 0
    je .check_hex
    mov rdi, r12
    call type_is_number
    test al, al
    jnz .check_hex
    mov rdi, r12
    call type_str
    mov r8, rax
    lea rdx, [s_fmt_prec]
    mov rcx, rbx
    jmp .say
.check_hex:
    cmp byte [rsp+1], 0
    je .yes
    mov rdi, r12
    call type_is_int
    test al, al
    jnz .yes
    mov rdi, r12
    call type_str
    mov rcx, rax
    lea rdx, [s_fmt_hex]
.say:
    mov rdi, r13
    mov esi, r14d
    xor eax, eax
    call error_at
    xor eax, eax
    EPILOGUE
.yes:
    mov eax, 1
    EPILOGUE

; static CExpr *check_string(FnCtx *ctx, Expr *e)      rdi = ctx, rsi = e
;   A text literal: plain text, or a string builder over its text and `{value}` parts.
;   rbx = ctx, r12 = e, r13 = s, r14d = i, r15 = p (the StrPart);  [rsp] = v
check_string:
    PROLOGUE 5, 16
    mov rbx, rdi
    mov r12, rsi
    cmp dword [r12+Expr.nparts], 1
    jne .build
    mov rax, [r12+Expr.parts]
    cmp byte [rax+StrPart.is_expr], 0
    jne .build
    mov rdi, [rax+StrPart.text]        ; plain text
    mov esi, [rax+StrPart.len]
    LOC_DX r12+Expr.loc
    call ce_str
    EPILOGUE
.build:
    mov edi, CE_STRBUILD
    mov rsi, [t_string]
    LOC_DX r12+Expr.loc
    call ce_new
    mov r13, rax
    mov eax, [r12+Expr.nparts]
    mov [r13+CExpr.nargs], eax
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov [r13+CExpr.args], rax
    movsxd rdi, dword [r12+Expr.nparts]
    shl rdi, 3
    call xalloc
    mov [r13+CExpr.fmts], rax
    xor r14d, r14d
.part:
    cmp r14d, [r12+Expr.nparts]
    jge .done
    imul rax, r14, StrPart_size
    add rax, [r12+Expr.parts]
    mov r15, rax
    cmp byte [r15+StrPart.is_expr], 0
    jne .value
    mov rdi, [r15+StrPart.text]        ; a piece of plain text
    mov esi, [r15+StrPart.len]
    LOC_DX r12+Expr.loc
    call ce_str
    mov rcx, [r13+CExpr.args]
    mov [rcx+r14*8], rax
    inc r14d
    jmp .part
.value:
    mov rdi, rbx
    mov rsi, [r15+StrPart.e]
    xor edx, edx
    call check_expr
    mov [rsp], rax
    mov rcx, [rax+CExpr.type]
    cmp rcx, [t_void]
    jne .not_void
    mov rax, [r15+StrPart.e]
    LOC_DI rax+Expr.loc
    lea rdx, [s_text_void]
    xor eax, eax
    call error_at
    mov rax, [r15+StrPart.e]
    LOC_DI rax+Expr.loc
    call ce_error
    mov [rsp], rax
.not_void:
    mov rax, [rsp]                     ; `[]`, `{}` and `none` default to a list, set or optional of int
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_EMPTY_LIST
    jne .not_list
    mov rdi, [t_int]
    call type_list
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rsp]
    mov rax, [r15+StrPart.e]
    LOC_CX rax+Expr.loc
    xor r9d, r9d
    call coerce
    mov [rsp], rax
.not_list:
    mov rax, [rsp]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_EMPTY_BRACES
    jne .not_braces
    mov rdi, [t_int]
    call type_set
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rsp]
    mov rax, [r15+StrPart.e]
    LOC_CX rax+Expr.loc
    xor r9d, r9d
    call coerce
    mov [rsp], rax
.not_braces:
    mov rax, [rsp]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_NONE
    jne .not_none
    mov rdi, [t_int]
    call type_opt
    mov rdx, rax
    mov rdi, rbx
    mov rsi, [rsp]
    mov rax, [r15+StrPart.e]
    LOC_CX rax+Expr.loc
    xor r9d, r9d
    call coerce
    mov [rsp], rax
.not_none:
    mov rax, [r15+StrPart.fmt]         ; a format: only for a value that is not an error, and valid
    test rax, rax
    jz .store
    cmp byte [rax], 0
    je .store
    mov rcx, [rsp]
    mov rsi, [rcx+CExpr.type]
    cmp dword [rsi+Type.kind], TY_ERROR
    je .store
    mov rdi, rax
    mov rax, [r15+StrPart.e]
    LOC_DX rax+Expr.loc
    call fmt_ok
    test al, al
    jz .store
    mov rax, [r13+CExpr.fmts]
    mov rcx, [r15+StrPart.fmt]
    mov [rax+r14*8], rcx
.store:
    mov rax, [r13+CExpr.args]
    mov rcx, [rsp]
    mov [rax+r14*8], rcx
    inc r14d
    jmp .part
.done:
    mov rax, r13
    EPILOGUE

; static CExpr *check_list_lit(FnCtx *ctx, Expr *e, Type *expected)
;   rdi = ctx, rsi = e, rdx = expected.   `[a, b, c]`: the element type comes from what is
;   expected, or is the one type all elements unify to.
;   rbx = ctx, r12 = e, r13 = want (the expected element type), r14 = l, r15 = u;
;   [rsp] = i, [rsp+8] = expected (the list type), [rsp+16] = tmp
check_list_lit:
    PROLOGUE 5, 32
    mov rbx, rdi
    mov r12, rsi
    test rdx, rdx
    jz .have_expected
    cmp dword [rdx+Type.kind], TY_OPT
    jne .have_expected
    mov rdx, [rdx+Type.elem]
.have_expected:
    mov [rsp+8], rdx
    xor r13d, r13d                     ; want = expected is a list ? its element type : NULL
    test rdx, rdx
    jz .want_set
    cmp dword [rdx+Type.kind], TY_LIST
    jne .want_set
    mov r13, [rdx+Type.elem]
.want_set:
    cmp dword [r12+Expr.nitems], 0
    jne .items
    mov rsi, [rsp+8]                   ; [] : of the expected type, or of no type yet
    test r13, r13
    jnz .empty_new
    mov rsi, [t_empty_list]
.empty_new:
    mov edi, CE_LIST
    LOC_DX r12+Expr.loc
    call ce_new
    EPILOGUE
.items:
    mov edi, CE_LIST
    xor esi, esi
    LOC_DX r12+Expr.loc
    call ce_new
    mov r14, rax
    mov eax, [r12+Expr.nitems]
    mov [r14+CExpr.nargs], eax
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov [r14+CExpr.args], rax
    mov r15, r13                       ; u = want
    mov dword [rsp], 0
.elem:
    mov eax, [rsp]
    cmp eax, [r12+Expr.nitems]
    jge .typed
    mov rdx, r13                       ; what each element is expected to be
    test rdx, rdx
    jnz .check
    mov rdx, r15
    test rdx, rdx
    jz .check
    cmp dword [rdx+Type.kind], TY_NONE
    jne .check
    xor edx, edx
.check:
    mov rcx, [r12+Expr.items]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    call check_expr
    mov ecx, [rsp]
    mov rdx, [r14+CExpr.args]
    mov [rdx+rcx*8], rax
    mov rsi, [rax+CExpr.type]
    cmp rsi, [t_void]
    jne .not_void
    mov rax, [r12+Expr.items]
    mov rax, [rax+rcx*8]
    LOC_DI rax+Expr.loc
    lea rdx, [s_elem_void]
    xor eax, eax
    call error_at
    LOC_DI r12+Expr.loc
    call ce_error
    mov ecx, [rsp]
    mov rdx, [r14+CExpr.args]
    mov [rdx+rcx*8], rax
.not_void:
    test r13, r13                      ; without an expected type: unify with the ones before
    jnz .next
    mov ecx, [rsp]
    mov rdx, [r14+CExpr.args]
    mov rax, [rdx+rcx*8]
    mov rsi, [rax+CExpr.type]
    test ecx, ecx
    jnz .unify
    mov rax, rsi
    jmp .got_n
.unify:
    mov rdi, r15
    call unify_types
.got_n:
    test rax, rax
    jnz .set_u
    mov ecx, [rsp]                     ; this element does not fit with the ones before it
    mov rdx, [r14+CExpr.args]
    mov rax, [rdx+rcx*8]
    mov rdi, [rax+CExpr.type]
    call type_str
    mov [rsp+16], rax
    mov rdi, r15
    call type_str
    mov r8, rax
    mov rcx, [rsp+16]
    mov eax, [rsp]
    mov rdx, [r12+Expr.items]
    mov rdx, [rdx+rax*8]
    LOC_DI rdx+Expr.loc
    lea rdx, [s_elem_mixed]
    xor eax, eax
    call error_at
    jmp .error_type
.set_u:
    mov r15, rax
.next:
    inc dword [rsp]
    jmp .elem
.typed:
    test r15, r15
    jz .unknown
    mov eax, [r15+Type.kind]
    JE_ANY eax, .unknown, TY_NONE, TY_EMPTY_LIST, TY_EMPTY_BRACES
    cmp eax, TY_ERROR
    je .error_type
    mov dword [rsp], 0                 ; every element converted to the list's element type
.convert:
    mov eax, [rsp]
    cmp eax, [r12+Expr.nitems]
    jge .done
    mov rcx, [r14+CExpr.args]
    mov rsi, [rcx+rax*8]
    mov rdx, [r12+Expr.items]
    mov rdx, [rdx+rax*8]
    LOC_CX rdx+Expr.loc
    mov rdi, rbx
    mov rdx, r15
    lea r9, [s_a_list_elem]
    call coerce
    mov ecx, [rsp]
    mov rdx, [r14+CExpr.args]
    mov [rdx+rcx*8], rax
    inc dword [rsp]
    jmp .convert
.done:
    mov rdi, r15
    call type_list
    mov [r14+CExpr.type], rax
    mov rax, r14
    EPILOGUE
.unknown:
    LOC_DI r12+Expr.loc
    lea rdx, [s_list_unknown]
    xor eax, eax
    call error_at
.error_type:
    mov rax, [t_error]
    mov [r14+CExpr.type], rax
    mov rax, r14
    EPILOGUE

; static CExpr *check_braces(FnCtx *ctx, Expr *e, Type *expected)
;   rdi = ctx, rsi = e, rdx = expected.   `{...}`: a map `{k: v, ...}` or a set `{a, b}`
;   (or the empty `{}`), typed like check_list_lit.
;   rbx = ctx, r12 = e, r13 = expected, r14 = m, r15 = uk;
;   [rsp] = i, [rsp+4] = is_map, [rsp+8] = wk, [rsp+16] = wv, [rsp+24] = per, [rsp+32] = tmp,
;   [rsp+40] = uv, [rsp+48] = tmp2
check_braces:
    PROLOGUE 5, 64
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    test r13, r13
    jz .unwrapped
    cmp dword [r13+Type.kind], TY_OPT
    jne .unwrapped
    mov r13, [r13+Type.elem]
.unwrapped:
    cmp dword [r12+Expr.nitems], 0
    jne .items
    test r13, r13                      ; {} : a map or set of the expected type, or neither yet
    jz .empty_unknown
    mov edi, CE_MAP
    cmp dword [r13+Type.kind], TY_MAP
    je .empty_new
    mov edi, CE_SET
    cmp dword [r13+Type.kind], TY_SET
    je .empty_new
.empty_unknown:
    mov edi, CE_MAP
    mov rsi, [t_empty_braces]
    jmp .empty_make
.empty_new:
    mov rsi, r13
.empty_make:
    LOC_DX r12+Expr.loc
    call ce_new
    EPILOGUE
.items:
    xor eax, eax
    cmp dword [r12+Expr.brace_kind], 1
    sete al
    mov [rsp+4], eax                   ; is_map
    mov qword [rsp+8], 0               ; wk, wv
    mov qword [rsp+16], 0
    test r13, r13
    jz .begin
    mov eax, [r13+Type.kind]
    cmp dword [rsp+4], 0
    je .for_set
    cmp eax, TY_MAP
    jne .begin
    mov rax, [r13+Type.elem]
    mov [rsp+8], rax
    mov rax, [r13+Type.val]
    mov [rsp+16], rax
    jmp .begin
.for_set:
    cmp eax, TY_SET
    jne .begin
    mov rax, [r13+Type.elem]
    mov [rsp+8], rax
.begin:
    mov edi, CE_SET                    ; m = ce_new(is_map ? CE_MAP : CE_SET, NULL, loc)
    cmp dword [rsp+4], 0
    je .make_m
    mov edi, CE_MAP
.make_m:
    xor esi, esi
    LOC_DX r12+Expr.loc
    call ce_new
    mov r14, rax
    mov eax, 1                         ; per = is_map ? 2 : 1
    cmp dword [rsp+4], 0
    je .have_per
    mov eax, 2
.have_per:
    mov [rsp+24], eax
    imul eax, [r12+Expr.nitems]
    mov [r14+CExpr.nargs], eax
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov [r14+CExpr.args], rax
    mov r15, [rsp+8]                   ; uk = wk, uv = wv
    mov rax, [rsp+16]
    mov [rsp+40], rax
    mov dword [rsp], 0
.item:
    mov eax, [rsp]
    cmp eax, [r12+Expr.nitems]
    jge .typed
    mov rdx, [rsp+8]                   ; k = check_expr(ctx, items[i], wk ? wk : uk)
    test rdx, rdx
    jnz .check_key
    mov rdx, r15
.check_key:
    mov rcx, [r12+Expr.items]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    call check_expr
    mov ecx, [rsp]
    imul ecx, [rsp+24]
    mov rdx, [r14+CExpr.args]
    mov [rdx+rcx*8], rax               ; m->args[i * per] = k
    cmp qword [rsp+8], 0
    jne .value
    mov rsi, [rax+CExpr.type]          ; no expected key type: unify with the earlier keys
    cmp dword [rsp], 0
    jne .unify_key
    mov rax, rsi
    jmp .key_n
.unify_key:
    mov rdi, r15
    call unify_types
.key_n:
    test rax, rax
    jnz .key_ok
    mov ecx, [rsp]                     ; "this key/element is `%s`, but the ones before it are `%s`"
    imul ecx, [rsp+24]
    mov rdx, [r14+CExpr.args]
    mov rax, [rdx+rcx*8]
    mov rdi, [rax+CExpr.type]
    call type_str
    mov [rsp+32], rax
    mov rdi, r15
    call type_str
    mov r9, rax
    mov r8, [rsp+32]
    lea rcx, [s_word_element]
    cmp dword [rsp+4], 0
    je .key_word
    lea rcx, [s_word_key]
.key_word:
    mov eax, [rsp]
    mov rdx, [r12+Expr.items]
    mov rdx, [rdx+rax*8]
    LOC_DI rdx+Expr.loc
    lea rdx, [s_item_mixed]
    xor eax, eax
    call error_at
    jmp .error_type
.key_ok:
    mov r15, rax
.value:
    cmp dword [rsp+4], 0
    je .item_next
    mov eax, [rsp]                     ; v = check_expr(ctx, vals[i], wv ? wv : uv)
    mov rdx, [rsp+16]
    test rdx, rdx
    jnz .check_val
    mov rdx, [rsp+40]
.check_val:
    mov rcx, [r12+Expr.vals]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    call check_expr
    mov ecx, [rsp]
    lea ecx, [rcx*2+1]
    mov rdx, [r14+CExpr.args]
    mov [rdx+rcx*8], rax               ; m->args[i * 2 + 1] = v
    cmp qword [rsp+16], 0
    jne .item_next
    mov rsi, [rax+CExpr.type]
    cmp dword [rsp], 0
    jne .unify_val
    mov rax, rsi
    jmp .val_n
.unify_val:
    mov rdi, [rsp+40]
    call unify_types
.val_n:
    test rax, rax
    jnz .val_ok
    mov ecx, [rsp]
    lea ecx, [rcx*2+1]
    mov rdx, [r14+CExpr.args]
    mov rax, [rdx+rcx*8]
    mov rdi, [rax+CExpr.type]
    call type_str
    mov [rsp+32], rax
    mov rdi, [rsp+40]
    call type_str
    mov r8, rax
    mov rcx, [rsp+32]
    mov eax, [rsp]
    mov rdx, [r12+Expr.vals]
    mov rdx, [rdx+rax*8]
    LOC_DI rdx+Expr.loc
    lea rdx, [s_value_mixed]
    xor eax, eax
    call error_at
    jmp .error_type
.val_ok:
    mov [rsp+40], rax
.item_next:
    inc dword [rsp]
    jmp .item
.typed:
    mov eax, [r15+Type.kind]
    cmp eax, TY_ERROR
    je .error_type
    cmp dword [rsp+4], 0
    je .check_unknown
    mov rax, [rsp+40]
    cmp dword [rax+Type.kind], TY_ERROR
    je .error_type
.check_unknown:
    mov eax, [r15+Type.kind]
    JE_ANY eax, .unknown, TY_NONE, TY_EMPTY_LIST, TY_EMPTY_BRACES
    cmp r15, [t_void]
    je .unknown
    cmp dword [rsp+4], 0
    je .hashable
    mov rax, [rsp+40]
    mov ecx, [rax+Type.kind]
    JE_ANY ecx, .unknown, TY_NONE, TY_EMPTY_LIST, TY_EMPTY_BRACES
    cmp rax, [t_void]
    je .unknown
.hashable:
    mov rdi, r15
    call type_is_hashable
    test al, al
    jnz .convert_start
    mov rdi, r15
    call type_str
    mov rcx, rax
    lea r8, [s_word_set_elem]
    cmp dword [rsp+4], 0
    je .not_hash_say
    lea r8, [s_word_map_key]
.not_hash_say:
    LOC_DI r12+Expr.loc
    lea rdx, [s_not_hashable]
    xor eax, eax
    call error_at
    jmp .error_type
.unknown:
    lea rcx, [s_word_set]
    cmp dword [rsp+4], 0
    je .unknown_say
    lea rcx, [s_word_map]
.unknown_say:
    LOC_DI r12+Expr.loc
    lea rdx, [s_brace_unknown]
    xor eax, eax
    call error_at
.error_type:
    mov rax, [t_error]
    mov [r14+CExpr.type], rax
    mov rax, r14
    EPILOGUE
.convert_start:
    mov dword [rsp], 0
.convert:
    mov eax, [rsp]
    cmp eax, [r12+Expr.nitems]
    jge .finish
    mov ecx, eax                       ; args[i * per] = coerce(ctx, args[i * per], uk, items[i]->loc, ...)
    imul ecx, [rsp+24]
    mov rdx, [r14+CExpr.args]
    mov rsi, [rdx+rcx*8]
    mov rdx, [r12+Expr.items]
    mov rdx, [rdx+rax*8]
    LOC_CX rdx+Expr.loc
    mov rdi, rbx
    mov rdx, r15
    lea r9, [s_a_set_elem]
    cmp dword [rsp+4], 0
    je .coerce_key
    lea r9, [s_a_key]
.coerce_key:
    call coerce
    mov ecx, [rsp]
    imul ecx, [rsp+24]
    mov rdx, [r14+CExpr.args]
    mov [rdx+rcx*8], rax
    cmp dword [rsp+4], 0
    je .convert_next
    mov eax, [rsp]
    lea ecx, [rax*2+1]
    mov rdx, [r14+CExpr.args]
    mov rsi, [rdx+rcx*8]
    mov rdx, [r12+Expr.vals]
    mov rdx, [rdx+rax*8]
    LOC_CX rdx+Expr.loc
    mov rdi, rbx
    mov rdx, [rsp+40]
    lea r9, [s_a_map_value]
    call coerce
    mov ecx, [rsp]
    lea ecx, [rcx*2+1]
    mov rdx, [r14+CExpr.args]
    mov [rdx+rcx*8], rax
.convert_next:
    inc dword [rsp]
    jmp .convert
.finish:
    mov rdi, r15
    cmp dword [rsp+4], 0
    je .make_set
    mov rsi, [rsp+40]
    call type_map
    jmp .set_type
.make_set:
    call type_set
.set_type:
    mov [r14+CExpr.type], rax
    mov rax, r14
    EPILOGUE

; ===========================================================================
; Quantifiers
; ===========================================================================

section .rodata
s_forall:       db "forall", 0
s_exists:       db "exists", 0
s_quant_where:  db "`%s` can only be used in a contract, an `assert` or a `check`", 0
s_quant_range:  db "`%s` goes through a range, as in `%s (i in 0..n) ...`, but this is `%s`", 0
s_cond_forall:  db "the condition of `forall`", 0
s_cond_exists:  db "the condition of `exists`", 0
section .text

; static CExpr *check_quant(FnCtx *ctx, Expr *e)      rdi = ctx, rsi = e
;   forall (i in a..b) c   and   exists (i in a..b) c
;   Lowered to a loop that stops at the first i that settles it; the parts are kept on the
;   block so the prover can reason about it without running the loop.
;   rbx = ctx, r12 = e, r13d = all, r14 = kw / loop, r15 = scratch;
;   [rsp] = outgoing stack argument, [rsp+8] = sv (StmtVec: data, len|cap), [rsp+24] = save,
;   [rsp+32] = lo, [rsp+40] = hi, [rsp+48] = ok, [rsp+56] = hv, [rsp+64] = i, [rsp+72] = loop,
;   [rsp+80] = body (StmtVec), [rsp+96] = c, [rsp+104] = found, [rsp+112] = rng
check_quant:
    PROLOGUE 5, 128
    mov rbx, rdi
    mov r12, rsi
    xor r13d, r13d
    cmp dword [r12+Expr.op], K_FORALL
    sete r13b                          ; all
    lea r14, [s_exists]
    test r13d, r13d
    jz .have_kw
    lea r14, [s_forall]
.have_kw:
    cmp byte [rbx+FnCtx.allow_quant], 0
    jne .allowed
    lea rdx, [s_quant_where]
    mov rcx, r14
    jmp .say
.allowed:
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    xor edx, edx
    call check_expr
    mov [rsp+112], rax                 ; rng
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret_rax
    cmp dword [rcx+Type.kind], TY_RANGE
    je .is_range
    mov rdi, rcx
    call type_str
    mov r9, rax
    lea rdx, [s_quant_range]
    mov rcx, r14
    mov r8, r14
    mov rax, [r12+Expr.a]
    LOC_DI rax+Expr.loc
    xor eax, eax
    call error_at
    jmp .error_expr
.is_range:
    mov qword [rsp+8], 0               ; sv = {0}
    mov qword [rsp+16], 0
    mov rax, [rbx+FnCtx.out]
    mov [rsp+24], rax
    lea rax, [rsp+8]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx
    call push_scope
    mov rax, [rsp+112]
    cmp dword [rax+CExpr.kind], CE_RANGE
    jne .range_value
    mov rcx, [rax+CExpr.a]
    mov [rsp+32], rcx                  ; lo, hi are the ends of the literal range
    mov rcx, [rax+CExpr.b]
    mov [rsp+40], rcx
    jmp .vars
.range_value:                          ; any other range is kept in a temporary first
    mov rdi, rbx
    mov rsi, [rax+CExpr.type]
    call new_tmp
    mov r15, rax
    mov rdi, r15
    mov rsi, [rsp+112]
    LOC_DX r12+Expr.loc
    call cs_let
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov edi, CE_TUPLE_GET              ; lo = r.0
    mov rsi, [t_int]
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rsp+32], rax
    mov rdi, r15
    LOC_SI r12+Expr.loc
    call ce_var
    mov rcx, [rsp+32]
    mov [rcx+CExpr.a], rax
    mov dword [rcx+CExpr.index], 0
    mov edi, CE_TUPLE_GET              ; hi = r.1
    mov rsi, [t_int]
    LOC_DX r12+Expr.loc
    call ce_new
    mov [rsp+40], rax
    mov rdi, r15
    LOC_SI r12+Expr.loc
    call ce_var
    mov rcx, [rsp+40]
    mov [rcx+CExpr.a], rax
    mov dword [rcx+CExpr.index], 1
.vars:
    mov rdi, rbx                       ; ok = new_tmp(bool), hv = new_tmp(int)
    mov rsi, [t_bool]
    call new_tmp
    mov [rsp+48], rax
    mov rdi, rbx
    mov rsi, [t_int]
    call new_tmp
    mov [rsp+56], rax
    mov edi, r13d                      ; emit(ctx, cs_let(ok, ce_bool(all, loc), loc))
    LOC_SI r12+Expr.loc
    call ce_bool
    mov rdi, [rsp+48]
    mov rsi, rax
    LOC_DX r12+Expr.loc
    call cs_let
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, [rsp+56]                  ; emit(ctx, cs_let(hv, hi, loc))
    mov rsi, [rsp+40]
    LOC_DX r12+Expr.loc
    call cs_let
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov rdi, rbx                       ; i = declare_local(ctx, e->name, t_int, loc, true, true)
    mov rsi, [r12+Expr.name]
    mov rdx, [t_int]
    LOC_CX r12+Expr.loc
    mov r9d, 1
    mov qword [rsp], 1
    call declare_local
    mov [rsp+64], rax
    mov byte [rax+CVar.used], 1
    mov rdi, rax                       ; emit(ctx, cs_let(i, lo, loc))
    mov rsi, [rsp+32]
    LOC_DX r12+Expr.loc
    call cs_let
    mov rdi, rbx
    mov rsi, rax
    call emit
    mov edi, CS_LOOP                   ; loop = cs_new(CS_LOOP, loc)
    LOC_SI r12+Expr.loc
    call cs_new
    mov [rsp+72], rax
    mov rdi, [rsp+64]                  ; loop->e = ce_cmp(OP_LT, ce_var(i), ce_var(hv), loc)
    LOC_SI r12+Expr.loc
    call ce_var
    mov r15, rax
    mov rdi, [rsp+56]
    LOC_SI r12+Expr.loc
    call ce_var
    mov edi, OP_LT
    mov rsi, r15
    mov rdx, rax
    LOC_CX r12+Expr.loc
    call ce_cmp
    mov rcx, [rsp+72]
    mov [rcx+CStmt.e], rax
    mov qword [rsp+80], 0              ; body = {0}; the condition's own statements go in it
    mov qword [rsp+88], 0
    lea rax, [rsp+80]
    mov [rbx+FnCtx.out], rax
    mov rdi, rbx                       ; c = check_cond(ctx, e->b, "the condition of ...")
    mov rsi, [r12+Expr.b]
    lea rdx, [s_cond_exists]
    test r13d, r13d
    jz .cond_what
    lea rdx, [s_cond_forall]
.cond_what:
    call check_cond
    mov [rsp+96], rax
    mov edi, CS_IF                     ; found = cs_new(CS_IF, loc)
    LOC_SI r12+Expr.loc
    call cs_new
    mov [rsp+104], rax
    mov rdi, [rsp+96]                  ; found->e = all ? ce_not(c) : c
    test r13d, r13d
    jz .found_e
    call ce_not
    mov rdi, rax
.found_e:
    mov rcx, [rsp+104]
    mov [rcx+CStmt.e], rdi
    mov edi, 16                        ; found->body = xalloc(sizeof(CStmt *) * 2)
    call xalloc
    mov rcx, [rsp+104]
    mov [rcx+CStmt.body], rax
    mov dword [rcx+CStmt.nbody], 2
    mov rdi, [rsp+48]                  ; body[0] = ok = !all
    LOC_SI r12+Expr.loc
    call ce_var
    mov r15, rax
    mov edi, r13d
    xor edi, 1
    LOC_SI r12+Expr.loc
    call ce_bool
    mov rdi, r15
    mov rsi, rax
    LOC_DX r12+Expr.loc
    call cs_assign
    mov rcx, [rsp+104]
    mov rcx, [rcx+CStmt.body]
    mov [rcx], rax
    mov edi, CS_BREAK                  ; body[1] = break
    LOC_SI r12+Expr.loc
    call cs_new
    mov rcx, [rsp+104]
    mov rcx, [rcx+CStmt.body]
    mov [rcx+8], rax
    mov rdi, rbx                       ; emit(ctx, found)   (into body)
    mov rsi, [rsp+104]
    call emit
    lea rax, [rsp+8]
    mov [rbx+FnCtx.out], rax           ; ctx->out = &sv
    mov rcx, [rsp+72]                  ; loop->body = body.data; loop->nbody = body.len
    mov rax, [rsp+80]
    mov [rcx+CStmt.body], rax
    mov eax, [rsp+88]
    mov [rcx+CStmt.nbody], eax
    mov rdi, [rsp+64]                  ; next = i + 1, unchecked
    LOC_SI r12+Expr.loc
    call ce_var
    mov r15, rax
    mov edi, 1
    mov rsi, [t_int]
    LOC_DX r12+Expr.loc
    call ce_int
    mov rdx, rax
    mov edi, OP_ADD
    mov rsi, r15
    mov rcx, [t_int]
    LOC_R8 r12+Expr.loc
    call ce_bin
    mov byte [rax+CExpr.checked], 0
    mov [rsp+112], rax                 ; (rng is no longer needed: next)
    mov edi, 8                         ; loop->step = xalloc(sizeof(CStmt *))
    call xalloc
    mov rcx, [rsp+72]
    mov [rcx+CStmt.step], rax
    mov dword [rcx+CStmt.nstep], 1
    mov rdi, [rsp+64]                  ; step[0] = i = next
    LOC_SI r12+Expr.loc
    call ce_var
    mov rdi, rax
    mov rsi, [rsp+112]
    LOC_DX r12+Expr.loc
    call cs_assign
    mov rcx, [rsp+72]
    mov rcx, [rcx+CStmt.step]
    mov [rcx], rax
    mov rdi, rbx                       ; emit(ctx, loop); pop_scope(ctx); ctx->out = save
    mov rsi, [rsp+72]
    call emit
    mov rdi, rbx
    call pop_scope
    mov rax, [rsp+24]
    mov [rbx+FnCtx.out], rax
    mov rcx, [rsp+96]                  ; a condition that failed to check makes the whole thing fail
    mov rcx, [rcx+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .error_expr
    mov rdi, [rsp+48]                  ; blk = ce_block(sv, ce_var(ok, loc), t_bool, loc)
    LOC_SI r12+Expr.loc
    call ce_var
    mov rdx, rax
    mov rdi, [rsp+8]
    mov rsi, [rsp+16]
    mov rcx, [t_bool]
    LOC_R8 r12+Expr.loc
    call ce_block
    mov r15, rax
    mov ecx, QUANT_ANY
    test r13d, r13d
    jz .set_index
    mov ecx, QUANT_ALL
.set_index:
    mov [r15+CExpr.index], ecx
    mov rax, [rsp+64]
    mov [r15+CExpr.var], rax
    mov dword [r15+CExpr.nargs], 3
    mov edi, 24
    call xalloc
    mov [r15+CExpr.args], rax
    mov rcx, [rsp+32]
    mov [rax], rcx
    mov rcx, [rsp+40]
    mov [rax+8], rcx
    mov rcx, [rsp+96]
    mov [rax+16], rcx
    mov rax, r15
.ret_rax:
    EPILOGUE
.say:                                  ; error_at(e->loc, rdx, rcx), then an error expression
    LOC_DI r12+Expr.loc
    xor eax, eax
    call error_at
.error_expr:
    LOC_DI r12+Expr.loc
    call ce_error
    EPILOGUE

; ===========================================================================
; The main dispatch
; ===========================================================================

section .rodata
s_too_large:    db "this number is too large for `int`", 0
s_this_outside: db "`this` can only be used inside a method", 0
s_super_use:    db "`super` can only be used as `super.method(...)`, or `super(...)` at the start of a constructor", 0
s_cond_before:  db "the condition before `?`", 0
s_cond_types:   db "the two results of `? :` must have the same type, but they are `%s` and `%s`", 0
s_cond_void:    db "`? :` chooses between two values, but these give none", 0
s_slice_what:   db "only a list or a string can be sliced, but this is `%s`", 0
s_slice_start:  db "the start of the slice", 0
s_slice_end:    db "the end of the slice", 0
s_tuple_part:   db "this part of the tuple", 0
s_tuple_max:    db "a tuple can have at most 64 parts", 0
s_tuple_unknown: db "cannot work out the type of this part of the tuple; write the variable's type", 0
s_range_end:    db "a range needs an end: `a..b`", 0
s_range_start:  db "the start of the range", 0
s_range_stop:   db "the end of the range", 0
s_not_understood: db "this expression is not understood", 0
section .text

; CExpr *check_expr(FnCtx *ctx, Expr *e, Type *expected)    rdi = ctx, rsi = e, rdx = expected
;   Checks an expression and gives its core form. `expected`, when not NULL, is the type
;   the context wants; it steers literals and the like but is not enforced here.
;   rbx = ctx, r12 = e, r13 = expected, r14 / r15 = scratch;
;   parts[64] at [rsp+0 .. 512) for tuples; [rsp+512] c, [rsp+520] a, [rsp+528] b,
;   [rsp+536] u, [rsp+544] mark
check_expr:
    PROLOGUE 5, 560
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [r12+Expr.kind]
    cmp eax, E_INT
    je .int
    cmp eax, E_FLOAT
    je .float
    cmp eax, E_BOOL
    je .bool
    cmp eax, E_CHAR
    je .char
    cmp eax, E_STR
    je .str
    cmp eax, E_NONE
    je .none
    cmp eax, E_THIS
    je .this
    cmp eax, E_SUPER
    je .super
    cmp eax, E_IDENT
    je .ident
    cmp eax, E_TYPENAME
    je .typename
    cmp eax, E_UNARY
    je .unary
    cmp eax, E_BINARY
    je .binary
    cmp eax, E_CMPCHAIN
    je .chain
    cmp eax, E_COND
    je .cond
    cmp eax, E_CALL
    je .call
    JE_ANY eax, .place, E_FIELD, E_TUPLE_FIELD, E_INDEX
    cmp eax, E_SLICE
    je .slice
    cmp eax, E_LIST
    je .list
    cmp eax, E_BRACES
    je .braces
    cmp eax, E_TUPLE
    je .tuple
    cmp eax, E_STRUCT_LIT
    je .struct_lit
    cmp eax, E_LAMBDA
    je .lambda
    cmp eax, E_COMP
    je .comp
    cmp eax, E_CORE
    je .core
    cmp eax, E_QUANT
    je .quant
    cmp eax, E_RANGE
    je .range
    cmp eax, E_TRY
    je .try
    cmp eax, E_CONVCALL
    je .conv
    lea rdx, [s_not_understood]        ; (none of the kinds)
.say:                                  ; error_at(e->loc, rdx, rcx), then an error expression
    LOC_DI r12+Expr.loc
    xor eax, eax
    call error_at
.error_expr:
    LOC_DI r12+Expr.loc
    call ce_error
    EPILOGUE

    ; ---- literals
.int:
    test r13, r13                      ; an optional's literal is typed by what is inside
    jz .int_expected
    cmp dword [r13+Type.kind], TY_OPT
    jne .int_expected
    mov r13, [r13+Type.elem]
.int_expected:
    cmp r13, [t_u64]
    jne .int_range
    mov rdi, [r12+Expr.ival]
    mov rsi, [t_u64]
    LOC_DX r12+Expr.loc
    call ce_int
    EPILOGUE
.int_range:
    mov rdi, [r12+Expr.ival]
    test rdi, rdi
    jns .int_ok
    lea rdx, [s_too_large]
    jmp .say
.int_ok:
    mov rsi, [t_int]
    LOC_DX r12+Expr.loc
    call ce_int
    test r13, r13
    jz .out
    cmp r13, [t_int]
    je .out
    mov r14, rax
    mov rdi, r13
    call type_is_number
    test al, al
    mov rax, r14
    jz .out
    mov rdi, rbx                       ; a literal takes the wanted number type if it fits
    mov rsi, r14
    mov rdx, r13
    call try_coerce
    test rax, rax
    jnz .out
    mov rax, r14
.out:
    EPILOGUE
.float:
    test r13, r13
    jz .float_type
    cmp dword [r13+Type.kind], TY_OPT
    jne .float_type
    mov r13, [r13+Type.elem]
.float_type:
    mov rsi, [t_float]
    cmp r13, [t_f32]
    jne .float_new
    mov rsi, [t_f32]
.float_new:
    mov edi, CE_FLOAT
    LOC_DX r12+Expr.loc
    call ce_new
    mov rcx, [r12+Expr.fval]
    mov [rax+CExpr.fval], rcx
    EPILOGUE
.bool:
    xor edi, edi
    cmp qword [r12+Expr.ival], 0
    setne dil
    LOC_SI r12+Expr.loc
    call ce_bool
    EPILOGUE
.char:
    test r13, r13
    jz .char_type
    cmp dword [r13+Type.kind], TY_OPT
    jne .char_type
    mov r13, [r13+Type.elem]
.char_type:
    mov rsi, [t_char]
    cmp r13, [t_byte]
    jne .char_new
    cmp qword [r12+Expr.ival], 128     ; an ASCII character may be a byte
    jae .char_new
    mov rsi, [t_byte]
.char_new:
    mov rdi, [r12+Expr.ival]
    LOC_DX r12+Expr.loc
    call ce_int
    EPILOGUE
.str:
    mov rdi, rbx
    mov rsi, r12
    call check_string
    EPILOGUE
.none:
    mov rsi, [t_none]
    test r13, r13
    jz .none_new
    cmp dword [r13+Type.kind], TY_OPT
    jne .none_new
    mov rsi, r13
.none_new:
    mov edi, CE_NONE
    LOC_DX r12+Expr.loc
    call ce_new
    EPILOGUE
.this:
    mov rdi, rbx
    LOC_SI r12+Expr.loc
    xor ecx, ecx
    call resolve_this
    test rax, rax
    jz .this_outside
    mov r14, rax
    mov rdi, rbx
    LOC_SI r12+Expr.loc
    call ctor_this_used
    mov rax, r14
    jmp .out
.this_outside:
    lea rdx, [s_this_outside]
    jmp .say
.super:
    lea rdx, [s_super_use]
    jmp .say

    ; ---- names and operators
.ident:
    mov rdi, rbx
    mov rsi, r12
    mov edx, 1
    call check_ident
    EPILOGUE
.typename:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call check_typename
    EPILOGUE
.unary:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call check_unary
    EPILOGUE
.binary:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call check_binary
    EPILOGUE
.chain:
    mov rdi, rbx
    mov rsi, r12
    call check_chain
    EPILOGUE
.call:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call check_call
    EPILOGUE
.place:
    mov rdi, rbx
    mov rsi, r12
    xor edx, edx
    call place_expr
    EPILOGUE

    ; ---- c ? a : b
.cond:
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    lea rdx, [s_cond_before]
    call check_cond
    mov [rsp+512], rax
    mov eax, [rbx+FnCtx.narrows+Vec_len]
    mov [rsp+544], eax                 ; mark
    mov rdi, rbx                       ; the first result is checked knowing the condition holds ...
    mov rsi, [r12+Expr.a]
    mov edx, 1
    call narrow_from_cond
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    mov rdx, r13
    call check_expr
    mov [rsp+520], rax
    mov rdi, rbx
    mov esi, [rsp+544]
    call pop_narrows
    mov rdi, rbx                       ; ... the second knowing that it does not
    mov rsi, [r12+Expr.a]
    xor edx, edx
    call narrow_from_cond
    mov rdx, r13
    test rdx, rdx
    jnz .cond_second
    mov rax, [rsp+520]
    mov rdx, [rax+CExpr.type]
.cond_second:
    mov rdi, rbx
    mov rsi, [r12+Expr.c]
    call check_expr
    mov [rsp+528], rax
    mov rdi, rbx
    mov esi, [rsp+544]
    call pop_narrows
    mov rax, [rsp+520]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_ERROR
    je .error_expr
    mov rax, [rsp+528]
    mov rax, [rax+CExpr.type]
    cmp dword [rax+Type.kind], TY_ERROR
    je .error_expr
    mov rdi, rbx                       ; a = adapt_literal(a, b->type); b = adapt_literal(b, a->type)
    mov rsi, [rsp+520]
    mov rdx, [rsp+528]
    mov rdx, [rdx+CExpr.type]
    call adapt_literal
    mov [rsp+520], rax
    mov rdi, rbx
    mov rsi, [rsp+528]
    mov rdx, [rax+CExpr.type]
    call adapt_literal
    mov [rsp+528], rax
    mov r14, r13                       ; u = the expected type if both results convert to it
    test r13, r13
    jz .cond_unify
    mov rdi, rbx
    mov rsi, [rsp+520]
    mov rdx, r13
    call try_coerce
    test rax, rax
    jz .cond_unify
    mov rdi, rbx
    mov rsi, [rsp+528]
    mov rdx, r13
    call try_coerce
    test rax, rax
    jnz .cond_have_u
.cond_unify:                           ; ... otherwise the type they unify to
    mov rax, [rsp+520]
    mov rdi, [rax+CExpr.type]
    mov rax, [rsp+528]
    mov rsi, [rax+CExpr.type]
    call unify_types
    mov r14, rax
.cond_have_u:
    test r14, r14
    jnz .cond_typed
    mov rax, [rsp+520]
    mov rdi, [rax+CExpr.type]
    call type_str
    mov [rsp+536], rax
    mov rax, [rsp+528]
    mov rdi, [rax+CExpr.type]
    call type_str
    mov r8, rax
    mov rcx, [rsp+536]
    lea rdx, [s_cond_types]
    jmp .say
.cond_typed:
    cmp r14, [t_void]
    jne .cond_build
    lea rdx, [s_cond_void]
    jmp .say
.cond_build:
    mov edi, CE_COND
    mov rsi, r14
    LOC_DX r12+Expr.loc
    call ce_new
    mov r15, rax
    mov rcx, [rsp+512]
    mov [r15+CExpr.a], rcx
    mov rdi, rbx
    mov rsi, [rsp+520]
    mov rdx, r14
    mov rax, [r12+Expr.b]
    LOC_CX rax+Expr.loc
    xor r9d, r9d
    call coerce
    mov [r15+CExpr.b], rax
    mov rdi, rbx
    mov rsi, [rsp+528]
    mov rdx, r14
    mov rax, [r12+Expr.c]
    LOC_CX rax+Expr.loc
    xor r9d, r9d
    call coerce
    mov [r15+CExpr.c], rax
    mov rax, r15
    EPILOGUE

    ; ---- a[i:j]
.slice:
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    xor edx, edx
    call check_expr
    mov r14, rax                       ; base
    mov rcx, [r14+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret_r14
    cmp dword [rcx+Type.kind], TY_LIST
    je .sliceable
    cmp rcx, [t_string]
    je .sliceable
    mov rdi, rcx
    call type_str
    mov rcx, rax
    lea rdx, [s_slice_what]
    jmp .say
.sliceable:
    mov edi, CE_SLICE
    mov rsi, rcx
    LOC_DX r12+Expr.loc
    call ce_new
    mov r15, rax
    mov [r15+CExpr.a], r14
    cmp qword [r12+Expr.b], 0          ; the start, when given
    je .slice_end
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    mov rdx, [t_int]
    lea rcx, [s_slice_start]
    call check_expr_to
    mov [r15+CExpr.b], rax
.slice_end:
    cmp qword [r12+Expr.c], 0          ; the end, when given
    je .slice_done
    mov rdi, rbx
    mov rsi, [r12+Expr.c]
    mov rdx, [t_int]
    lea rcx, [s_slice_end]
    call check_expr_to
    mov [r15+CExpr.c], rax
.slice_done:
    mov byte [r15+CExpr.checked], 1
    mov rax, r15
    EPILOGUE
.ret_r14:
    mov rax, r14
    EPILOGUE

    ; ---- collections and tuples
.list:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call check_list_lit
    EPILOGUE
.braces:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call check_braces
    EPILOGUE
.tuple:
    test r13, r13
    jz .tuple_want
    cmp dword [r13+Type.kind], TY_OPT
    jne .tuple_want
    mov r13, [r13+Type.elem]
.tuple_want:
    xor r14d, r14d                     ; want = expected is a tuple of this many parts ? expected : NULL
    test r13, r13
    jz .tuple_node
    cmp dword [r13+Type.kind], TY_TUPLE
    jne .tuple_node
    mov eax, [r13+Type.nargs]
    cmp eax, [r12+Expr.nitems]
    jne .tuple_node
    mov r14, r13
.tuple_node:
    mov edi, CE_TUPLE
    xor esi, esi
    LOC_DX r12+Expr.loc
    call ce_new
    mov r15, rax                       ; t
    mov eax, [r12+Expr.nitems]
    mov [r15+CExpr.nargs], eax
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov [r15+CExpr.args], rax
    cmp dword [r12+Expr.nitems], 64
    jle .tuple_parts
    lea rdx, [s_tuple_max]
    jmp .say
.tuple_parts:
    mov dword [rsp+536], 0             ; i
.tuple_part:
    mov eax, [rsp+536]
    cmp eax, [r12+Expr.nitems]
    jge .tuple_type
    xor edx, edx                       ; t->args[i] = check_expr(ctx, items[i], want ? want->args[i] : NULL)
    test r14, r14
    jz .tuple_check
    mov rcx, [r14+Type.args]
    mov rdx, [rcx+rax*8]
.tuple_check:
    mov rcx, [r12+Expr.items]
    mov rsi, [rcx+rax*8]
    mov rdi, rbx
    call check_expr
    mov ecx, [rsp+536]
    mov rdx, [r15+CExpr.args]
    mov [rdx+rcx*8], rax
    test r14, r14
    jz .tuple_part_type
    mov rsi, rax                       ; with an expected tuple, each part is converted to its type
    mov rdx, [r14+Type.args]
    mov rdx, [rdx+rcx*8]
    mov rax, [r12+Expr.items]
    mov rax, [rax+rcx*8]
    LOC_CX rax+Expr.loc
    mov rdi, rbx
    lea r9, [s_tuple_part]
    call coerce
    mov ecx, [rsp+536]
    mov rdx, [r15+CExpr.args]
    mov [rdx+rcx*8], rax
.tuple_part_type:
    mov rax, [rdx+rcx*8]
    mov rax, [rax+CExpr.type]
    mov [rsp+rcx*8], rax               ; parts[i]
    cmp dword [rax+Type.kind], TY_ERROR
    je .error_expr
    cmp rax, [t_void]
    je .tuple_unknown
    mov edx, [rax+Type.kind]
    JE_ANY edx, .tuple_unknown, TY_NONE, TY_EMPTY_LIST, TY_EMPTY_BRACES
    inc dword [rsp+536]
    jmp .tuple_part
.tuple_unknown:
    mov eax, [rsp+536]
    mov rcx, [r12+Expr.items]
    mov rcx, [rcx+rax*8]
    LOC_DI rcx+Expr.loc
    lea rdx, [s_tuple_unknown]
    xor eax, eax
    call error_at
    jmp .error_expr
.tuple_type:
    mov rdi, rsp
    mov esi, [r12+Expr.nitems]
    call type_tuple
    mov [r15+CExpr.type], rax
    mov rax, r15
    EPILOGUE

    ; ---- the constructs checked elsewhere
.struct_lit:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call check_struct_lit
    EPILOGUE
.lambda:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call check_lambda
    EPILOGUE
.comp:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    cmp byte [r12+Expr.is_parallel], 0
    jne .comp_par
    call check_comp
    EPILOGUE
.comp_par:
    call check_parallel_comp
    EPILOGUE
.core:
    mov rax, [r12+Expr.core]
    EPILOGUE
.quant:
    mov rdi, rbx
    mov rsi, r12
    call check_quant
    EPILOGUE
.range:
    cmp qword [r12+Expr.b], 0
    jne .range_ok
    lea rdx, [s_range_end]
    jmp .say
.range_ok:
    mov edi, CE_RANGE
    mov rsi, [t_range]
    LOC_DX r12+Expr.loc
    call ce_new
    mov r15, rax
    mov rdi, rbx
    mov rsi, [r12+Expr.a]
    mov rdx, [t_int]
    lea rcx, [s_range_start]
    call check_expr_to
    mov [r15+CExpr.a], rax
    mov rdi, rbx
    mov rsi, [r12+Expr.b]
    mov rdx, [t_int]
    lea rcx, [s_range_stop]
    call check_expr_to
    mov [r15+CExpr.b], rax
    mov rax, r15
    EPILOGUE
.try:
    mov rdi, rbx
    mov rsi, r12
    call check_try
    EPILOGUE
.conv:
    mov rdi, rbx
    mov rsi, r12
    call check_conv
    EPILOGUE

; ===========================================================================
; END (new code is added above this line)
; ===========================================================================


section .note.GNU-stack noexec
