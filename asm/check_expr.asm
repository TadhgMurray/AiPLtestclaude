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

extern xalloc, xgrow, xfmt, error_at, intern, strcmp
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
extern check_parallel_comp, check_try, check_conv, tok_name

global ce_new, ce_var, ce_int, ce_bool, ce_str, ce_intr, ce_bin, ce_cmp, ce_not, ce_and
global field_read, ce_field, ce_index, ce_block, ce_copy, is_pure, to_tmp, stabilize_place
global place_root, place_through_object, expr_mentions, unify_types, try_coerce, coerce
global check_expr_to, check_cond

%ifdef SCRATCH
extern capture_by_ref, read_var, resolve_this, require_writable, field_access, place_expr
extern check_place, show_expr, binary_values, check_expr
extern task_capture, inside_type, field_of_this, check_ident, neg_literal, is_module_name, fold_int
extern adapt_literal, op_text, equality, ordering, membership, check_binary, check_unary, check_chain
extern fmt_ok, check_string, check_list_lit, check_braces, check_quant
global ce_error, int_fits, int_widens, coerce_parts
%endif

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
s_hint_conv:    db "; convert it with `%s(...)`", 0
s_hint_opt:     db "; it may be `none`, so test it first or give a fallback with `??`", 0
s_hint_none:    db "; only a `%s?` can be `none`", 0
s_hint_string:  db "; convert it with `string(...)`", 0
s_fmt_needs:    db "%s needs `%s`, but this is `%s`%s", 0
s_fmt_expected: db "expected `%s`, but this is `%s`%s", 0
s_cond_num:     db "%s must be a `bool`, but this is `%s`; a number is not a truth value, so compare it, as in `x != 0`", 0
s_cond_opt:     db "%s must be a `bool`, but this is `%s`; compare it with `none`", 0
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
    mov rdi, r12                       ; hint = xfmt("; convert it with `%s(...)`", type_str(to))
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
    jne .string_hint
    mov rdi, r12                       ; hint = xfmt("; only a `%s?` can be `none`", type_str(to))
    call type_str
    lea rdi, [s_hint_none]
    mov rsi, rax
    xor eax, eax
    call xfmt
    mov [rsp], rax
    jmp .report
.string_hint:
    cmp r12, [t_string]
    jne .report
    lea rax, [s_hint_string]
    mov [rsp], rax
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
; END (new code is added above this line)
; ===========================================================================


section .note.GNU-stack noexec
