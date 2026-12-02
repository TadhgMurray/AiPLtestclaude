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
global check_expr_to, check_cond, capture_by_ref, read_var, resolve_this, require_writable
global field_access, place_expr, check_place, show_expr, binary_values, check_expr

%ifdef SCRATCH
extern int_fits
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
; END (new code is added above this line)
; ===========================================================================

%ifdef SCRATCH
global ce_error
%endif

section .note.GNU-stack noexec
