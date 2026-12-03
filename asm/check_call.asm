; check_call.asm: the checker's part for calls, values of declared types, lambdas,
; comprehensions, `try` and conversions (replaces src/check_call.c; declarations in
; src/check.h).
;
; Conventions of this file (see check_call_macros.inc):
;   - Every function follows the System V calling convention, the file-local ones too, and
;     keeps its arguments and temporaries in named stack slots (FRAME / LOCAL / V(name)).
;     Registers hold only values that are used at once, never across a call.
;   - Arguments that C passes on the stack (call_function, infer_generic, ...) are read
;     in place from the caller's frame (ARGSTK). A `Loc` takes two registers, or two
;     stack slots when fewer than two registers are left. A `bool` result is in al only.
;   - A `Loc` kept in a slot occupies 16 bytes (12 used); LOC_xxx macros load it.
;   - Where the C code evaluates an array of `tab[]` entries (built-in functions), the
;     same calls are made in the same order, because the types they intern are observable.

%include "layouts.inc"
%include "macros.inc"
%include "check_call_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xfmt, intern, error_at, note_at, strcmp
extern near_start, near_help
extern near_syms, near_members, near_builtin_methods, near_locals, member_help
extern ce_new, ce_int, ce_str, ce_var, ce_intr, ce_cmp, ce_block
extern check_expr, check_expr_to, coerce, check_place, check_cond, read_var, place_root
extern is_pure, show_expr, try_coerce, require_writable, place_expr, field_access
extern resolve_this, expr_mentions, unify_types
extern mod_lookup, mod_lookup_own, resolve_type, type_tbinds, func_instance, method_instance
extern new_lambda_func, ensure_checked, find_method, find_field, prelude_func, find_case
extern nominal_template, func_template, type_is_hashable, check_constraint, next_id
extern wrap_decreases, ctx_init, push_scope, pop_scope, check_name_free, new_tmp
extern lookup_local, emit, cs_new, cs_let, cs_expr, check_stmt, narrow_from_cond, pop_narrows
extern lower_forin, ctor_after_super, ctor_this_used
extern py_call, py_attr, py_coerce, py_attempt
extern type_info, type_list, type_set, type_map, type_opt, type_mutex, type_atomic
extern type_func, type_nominal, type_foreign
extern type_str, type_is_int, type_is_float, type_is_number, type_has_param, type_subst
extern sb_puts, sb_str
extern t_error, t_void, t_bool, t_int, t_float, t_char, t_string, t_byte, t_py
extern prelude, all_funcs, program_uses_threads, error_count

global check_call, check_typename, check_struct_lit, check_lambda, check_comp
global check_try, check_conv, comp_body

section .rodata
s_empty:        db 0
s_s:            db "s", 0
s_was:          db "was", 0
s_were:         db "were", 0

section .bss
align 8
filling:        resq 2              ; TypeVec: the types whose default field values are being worked out
refused_calls:  resd 1              ; int: how many refused calls are having their arguments checked

section .text

; ---------------------------------------------------------------------------
; static CExpr *ce_error(Loc loc)        rdi = loc.file | loc.line << 32, esi = loc.col
;   An expression of the error type, the stand-in for a call that went wrong.
; ---------------------------------------------------------------------------
ce_error:
    mov rdx, rdi
    mov ecx, esi
    mov edi, CE_INT
    mov rsi, [t_error]
    jmp ce_new

; ---------------------------------------------------------------------------
; static void vec_push8(VEC *v, void *x)       rdi = v, rsi = x
;   vec_push for a vector of pointers: grows to 8 elements first, then doubles.
;   rbx = v, r12 = x
; ---------------------------------------------------------------------------
vec_push8:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    sub rsp, 16
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx+VEC_len]
    cmp eax, [rbx+VEC_cap]
    jne .room
    mov eax, [rbx+VEC_cap]            ; ncap = cap ? cap * 2 : 8
    mov esi, eax
    add eax, eax
    jnz .grow
    mov eax, 8
.grow:
    mov [rsp], rax                    ; ncap
    mov rdi, [rbx+VEC_data]
    shl rsi, 3                        ; sizeof(void *) * cap
    mov rdx, rax
    shl rdx, 3                        ; sizeof(void *) * ncap
    call xgrow
    mov [rbx+VEC_data], rax
    mov eax, [rsp]
    mov [rbx+VEC_cap], eax
.room:
    movsxd rcx, dword [rbx+VEC_len]
    mov rax, [rbx+VEC_data]
    mov [rax+rcx*8], r12
    inc dword [rbx+VEC_len]
    add rsp, 16
    pop r12
    pop rbx
    pop rbp
    ret

; ---------------------------------------------------------------------------
; static bool inside_type(FnCtx *ctx, Type *owner)       rdi = ctx, rsi = owner
;   Is the code being checked inside a declaration of the type `owner` (the type of
;   `this` of the context or of an enclosing one has the same declaration)?
; ---------------------------------------------------------------------------
inside_type:
    mov rdx, [rsi+Type.decl]
.loop:
    test rdi, rdi
    jz .no
    mov rax, [rdi+FnCtx.this_type]
    test rax, rax
    jz .next
    cmp [rax+Type.decl], rdx
    je .yes
.next:
    mov rdi, [rdi+FnCtx.outer]
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; ---------------------------------------------------------------------------
; static bool needs_context(Expr *e)                      rdi = e
;   Expressions whose type can only be worked out from where they are used: a lambda,
;   `none`, `[]`, `{}` and a bare type name.
; ---------------------------------------------------------------------------
needs_context:
    mov eax, [rdi+Expr.kind]
    cmp eax, E_LAMBDA
    je .yes
    cmp eax, E_NONE
    je .yes
    cmp eax, E_TYPENAME
    je .yes
    cmp eax, E_LIST
    je .empty
    cmp eax, E_BRACES
    je .empty
    xor eax, eax
    ret
.empty:
    cmp dword [rdi+Expr.nitems], 0
    sete al
    movzx eax, al
    ret
.yes:
    mov eax, 1
    ret

; ---------------------------------------------------------------------------
; static bool unify(Type *t, Type *a, Type **tps, Type **bound, int n)
;   rdi = t (a parameter type that may mention placeholders), rsi = a (the type of the
;   argument), rdx = tps (the n placeholders), rcx = bound (what each is bound to so
;   far, or NULL). Binds the placeholders that occur in t to the matching parts of a;
;   false when a placeholder would have to be two different types.
;   Slots: i = placeholder index / argument index
; ---------------------------------------------------------------------------
FRAME unify
LOCAL t
LOCAL a
LOCAL tps
LOCAL bound
LOCAL n
LOCAL i
unify:
    ENTER
    mov V(t), rdi
    mov V(a), rsi
    mov V(tps), rdx
    mov V(bound), rcx
    mov V(n), r8
    test rdi, rdi                     ; if (!t || !a) return true
    jz .true
    test rsi, rsi
    jz .true
    cmp dword [rdi+Type.kind], TY_PARAM
    jne .not_param
    xor ecx, ecx                      ; the placeholder: look for it in tps
.find:
    cmp ecx, V(n)
    jge .true
    mov rdx, V(tps)
    cmp [rdx+rcx*8], rdi
    je .found
    inc ecx
    jmp .find
.found:
    mov V(i), rcx
    mov eax, [rsi+Type.kind]          ; a type that says nothing yet binds nothing
    cmp eax, TY_NONE
    je .true
    cmp eax, TY_EMPTY_LIST
    je .true
    cmp eax, TY_EMPTY_BRACES
    je .true
    cmp eax, TY_ERROR
    je .true
    cmp rsi, [t_void]
    je .true
    mov rdx, V(bound)
    mov rax, [rdx+rcx*8]
    test rax, rax
    jnz .bound_already
    mov [rdx+rcx*8], rsi              ; bound[i] = a
    jmp .true
.bound_already:
    cmp rax, rsi
    je .true
    mov rdi, rax                      ; u = unify_types(bound[i], a)
    call unify_types
    test rax, rax
    jz .false
    mov rdx, V(bound)
    mov ecx, V(i)
    mov [rdx+rcx*8], rax
    jmp .true

.not_param:
    call type_has_param               ; rdi = t
    test al, al
    jz .true
    mov rdi, V(t)
    mov rsi, V(a)
    mov eax, [rdi+Type.kind]
    cmp eax, TY_OPT                   ; a T? parameter meets a plain T argument
    jne .same_kind
    cmp dword [rsi+Type.kind], TY_OPT
    je .same_kind
    mov rdi, [rdi+Type.elem]
    jmp .recurse
.same_kind:
    cmp eax, [rsi+Type.kind]
    jne .true
    cmp eax, TY_LIST
    je .elem
    cmp eax, TY_SET
    je .elem
    cmp eax, TY_OPT
    je .elem
    cmp eax, TY_STREAM
    je .elem
    cmp eax, TY_MUTEX
    je .elem
    cmp eax, TY_ATOMIC
    je .elem
    cmp eax, TY_MAP
    je .map
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_FUNC
    je .tuple
%if TY_INTERFACE - TY_STRUCT != 3
%error "unify: struct, class, enum and interface must be consecutive"
%endif
    lea ecx, [rax-TY_STRUCT]
    cmp ecx, 3
    jbe .nominal
    jmp .true

.elem:                                ; unify(t->elem, a->elem)
    mov rdi, [rdi+Type.elem]
    mov rsi, [rsi+Type.elem]
.recurse:                             ; return unify(rdi, rsi, tps, bound, n)
    mov rdx, V(tps)
    mov rcx, V(bound)
    mov r8d, V(n)
    call unify
    jmp .ret
.map:                                 ; the key, then the value
    mov rdi, [rdi+Type.elem]
    mov rsi, [rsi+Type.elem]
    mov rdx, V(tps)
    mov rcx, V(bound)
    mov r8d, V(n)
    call unify
    test al, al
    jz .false
    mov rdi, V(t)
    mov rdi, [rdi+Type.val]
    mov rsi, V(a)
    mov rsi, [rsi+Type.val]
    jmp .recurse
.tuple:                               ; the same number of parts, then each pair
    mov eax, [rdi+Type.nargs]
    cmp eax, [rsi+Type.nargs]
    jne .true
    jmp .parts
.nominal:                             ; the same declaration, then each type argument
    mov rax, [rdi+Type.decl]
    cmp rax, [rsi+Type.decl]
    jne .true
.parts:
    mov dword V(i), 0
.part:
    mov ecx, V(i)
    mov rdi, V(t)
    cmp ecx, [rdi+Type.nargs]
    jge .parts_done
    mov rax, [rdi+Type.args]
    mov rdi, [rax+rcx*8]
    mov rsi, V(a)
    mov rax, [rsi+Type.args]
    mov rsi, [rax+rcx*8]
    mov rdx, V(tps)
    mov rcx, V(bound)
    mov r8d, V(n)
    call unify
    test al, al
    jz .false
    inc dword V(i)
    jmp .part
.parts_done:
    mov rdi, V(t)
    cmp dword [rdi+Type.kind], TY_FUNC     ; a function type also has a result
    jne .true
    mov rsi, V(a)
    mov rdi, [rdi+Type.ret]
    mov rsi, [rsi+Type.ret]
    jmp .recurse
.true:
    mov eax, 1
    jmp .ret
.false:
    xor eax, eax
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; static bool infer_generic(FnCtx *ctx, Type **tps, TParam *tdecls, int ntps, Module *dmod,
;                           Type **ptypes, bool *prefs, Expr **items, CExpr **pre, int nparams,
;                           TypeExpr **explicit_targs, int nexplicit,
;                           Type *ret_templ, Type *expected, Type **bound, Loc loc,
;                           const char *name)
;   rdi = ctx, rsi = tps, rdx = tdecls, ecx = ntps, r8 = dmod, r9 = ptypes; the rest on the
;   stack in the order written (loc takes two slots).
;   Works out what each of the ntps type placeholders stands for, from the written type
;   arguments, or from the arguments of the call (checking those that are not checked yet and
;   leaving them in pre), or from the type expected of the result; leaves the answer in bound.
;   Slots: it = the argument expression being looked at, pt = parameter type with what is
;   known substituted, cur = the argument just checked, ex = expected result type,
;   saved = bound[] before the result type is looked at
; ---------------------------------------------------------------------------
FRAME infer_generic
LOCAL ctx
LOCAL tps
LOCAL tdecls
LOCAL ntps
LOCAL dmod
LOCAL ptypes
ARGSTK prefs, 0
ARGSTK items, 1
ARGSTK pre, 2
ARGSTK nparams, 3
ARGSTK targs, 4
ARGSTK nexplicit, 5
ARGSTK ret_templ, 6
ARGSTK expected, 7
ARGSTK bound, 8
ARGSTK loc, 9
ARGSTK name, 11
LOCAL i
LOCAL ok
LOCAL it
LOCAL pt
LOCAL cur
LOCAL ex
LOCAL saved, 256
infer_generic:
    ENTER 16
    mov V(ctx), rdi
    mov V(tps), rsi
    mov V(tdecls), rdx
    mov V(ntps), rcx
    mov V(dmod), r8
    mov V(ptypes), r9
    mov rdx, V(bound)                 ; for (i = 0; i < ntps; i++) bound[i] = NULL
    xor eax, eax
.clear:
    cmp eax, V(ntps)
    jge .cleared
    mov qword [rdx+rax*8], 0
    inc eax
    jmp .clear
.cleared:
    cmp dword V(nexplicit), 0
    je .infer

    ; ---- the type arguments are written out
    mov eax, V(nexplicit)
    cmp eax, V(ntps)
    je .explicit_count_ok
    mov r10d, eax                     ; "`%s` takes %d type argument%s, but %d %s given"
    mov eax, V(ntps)
    SEL_S r9, eax, r11
    SEL_WAS r11, r10d, rdx
    mov [rsp], r10
    mov [rsp+8], r11
    mov rcx, V(name)
    mov r8d, V(ntps)
    ERR_AT VA(loc), "`%s` takes %d type argument%s, but %d %s given"
    jmp .false
.explicit_count_ok:
    mov dword V(i), 0
.explicit:
    mov eax, V(i)
    cmp eax, V(ntps)
    jge .constraints
    mov rcx, V(ctx)                   ; bound[i] = resolve_type(ctx->mod, ctx->tbinds, targs[i])
    mov rdi, [rcx+FnCtx.mod]
    mov rsi, [rcx+FnCtx.tbinds]
    mov rdx, V(targs)
    mov rdx, [rdx+rax*8]
    call resolve_type
    mov rdx, V(bound)
    mov ecx, V(i)
    mov [rdx+rcx*8], rax
    cmp dword [rax+Type.kind], TY_ERROR
    je .false
    inc dword V(i)
    jmp .explicit

    ; ---- work the types out from the arguments
.infer:
    mov dword V(ok), 1
    mov dword V(i), 0                 ; pass 1: unify the arguments that are already checked
.p1:
    mov eax, V(i)
    cmp eax, V(nparams)
    jge .p1_done
    mov rdx, V(pre)
    mov rsi, [rdx+rax*8]
    test rsi, rsi
    jz .p1_next
    mov rcx, V(ptypes)
    mov rdi, [rcx+rax*8]
    mov rsi, [rsi+CExpr.type]
    mov rdx, V(tps)
    mov rcx, V(bound)
    mov r8d, V(ntps)
    call unify
    test al, al
    jnz .p1_next
    mov dword V(ok), 0
.p1_next:
    inc dword V(i)
    jmp .p1
.p1_done:

    mov dword V(i), 0                 ; pass 2: check the arguments that say what they are
.p2:
    mov eax, V(i)
    cmp eax, V(nparams)
    jge .p2_done
    mov rdx, V(pre)
    cmp qword [rdx+rax*8], 0
    jne .p2_next
    mov rdx, V(items)
    mov rdi, [rdx+rax*8]
    test rdi, rdi
    jz .p2_next
    mov V(it), rdi
    call needs_context
    test al, al
    jnz .p2_next
    call .subst                       ; pt = type_subst(ptypes[i], ...)
    mov rdi, V(pt)
    call type_has_param
    test al, al
    jz .p2_next
    mov rcx, V(prefs)                 ; a `ref` argument is a place, not a value
    test rcx, rcx
    jz .p2_value
    mov eax, V(i)
    cmp byte [rcx+rax], 0
    je .p2_value
    mov rdi, V(ctx)
    mov rsi, V(it)
    mov edx, 1
    LSTR rcx, "pass with `ref`"
    call check_place
    jmp .p2_checked
.p2_value:
    mov rdi, V(ctx)
    mov rsi, V(it)
    xor edx, edx
    call check_expr
.p2_checked:
    mov V(cur), rax
    mov ecx, V(i)
    mov rdx, V(pre)
    mov [rdx+rcx*8], rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .false
    call .unify_cur
    test al, al
    jnz .p2_next
    mov rax, V(cur)                   ; "this argument is `%s`, which does not fit with ..."
    mov rdi, [rax+CExpr.type]
    call type_str
    mov rcx, rax
    mov r8, V(name)
    mov rax, V(it)
    ERR_AT rax+Expr.loc, "this argument is `%s`, which does not fit with the other arguments of `%s`"
    jmp .false
.p2_next:
    inc dword V(i)
    jmp .p2
.p2_done:

    mov dword V(i), 0                 ; pass 3: the arguments that need the others first
.p3:
    mov eax, V(i)
    cmp eax, V(nparams)
    jge .p3_done
    mov rdx, V(pre)
    cmp qword [rdx+rax*8], 0
    jne .p3_next
    mov rdx, V(items)
    mov rdi, [rdx+rax*8]
    test rdi, rdi
    jz .p3_next
    mov V(it), rdi
    call needs_context
    test al, al
    jz .p3_next
    call .subst
    mov rdi, V(pt)
    call type_has_param
    test al, al
    jz .p3_next
    mov rcx, V(it)
    cmp dword [rcx+Expr.kind], E_LAMBDA
    jne .p3_value
    mov rdi, V(ctx)                   ; a lambda is checked against the parameter type
    mov rsi, rcx
    mov rdx, V(pt)
    call check_lambda
    jmp .p3_checked
.p3_value:
    mov rdi, V(ctx)
    mov rsi, rcx
    xor edx, edx
    call check_expr
.p3_checked:
    mov V(cur), rax
    mov ecx, V(i)
    mov rdx, V(pre)
    mov [rdx+rcx*8], rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .false
    call .unify_cur
    test al, al
    jnz .p3_next
    mov dword V(ok), 0
.p3_next:
    inc dword V(i)
    jmp .p3
.p3_done:

    cmp qword V(expected), 0          ; what the result is expected to be fills in the rest
    je .no_expected
    cmp qword V(ret_templ), 0
    je .no_expected
    mov rax, V(expected)
    mov V(ex), rax
    cmp dword [rax+Type.kind], TY_OPT ; a T? expected of a plain T result
    jne .ex_ready
    mov rcx, V(ret_templ)
    cmp dword [rcx+Type.kind], TY_OPT
    je .ex_ready
    mov rax, [rax+Type.elem]
    mov V(ex), rax
.ex_ready:
    xor ecx, ecx                      ; saved[i] = bound[i]  (for the first 32 only)
    mov rdx, V(bound)
.save:
    cmp ecx, V(ntps)
    jge .saved
    cmp ecx, 32
    jge .saved
    mov rax, [rdx+rcx*8]
    mov [VA(saved)+rcx*8], rax
    inc ecx
    jmp .save
.saved:
    mov rdi, V(ret_templ)             ; unify(ret_templ, ex, ...): the result is not looked at
    mov rsi, V(ex)
    mov rdx, V(tps)
    mov rcx, V(bound)
    mov r8d, V(ntps)
    call unify
    xor ecx, ecx                      ; what the arguments said wins over the result type
    mov rdx, V(bound)
.restore:
    cmp ecx, V(ntps)
    jge .no_expected
    cmp ecx, 32
    jge .no_expected
    mov rax, [VA(saved)+rcx*8]
    test rax, rax
    jz .restore_next
    mov [rdx+rcx*8], rax
.restore_next:
    inc ecx
    jmp .restore
.no_expected:
    cmp dword V(ok), 0
    jne .constraints
    mov rcx, V(name)
    ERR_AT VA(loc), "the arguments of `%s` do not agree on what type to use"
    jmp .false

    ; ---- every placeholder must now stand for something that meets its constraint
.constraints:
    mov dword V(i), 0
.fin:
    mov eax, V(i)
    cmp eax, V(ntps)
    jge .true
    mov rdx, V(bound)
    cmp qword [rdx+rax*8], 0
    jne .have
    mov rdx, V(tdecls)
    shl rax, 5                        ; sizeof(TParam)
%if TParam_size != 32
%error "TParam is expected to be 32 bytes"
%endif
    mov rcx, [rdx+rax+TParam.name]
    mov r8, V(name)
    mov r9, r8
    ERR_AT VA(loc), "cannot work out the type for `%s` in `%s` from this use", 10, "help: write it out, as in `%s<...>(...)`"
    jmp .false
.have:
    mov rdx, V(tdecls)                ; what = xfmt("the type used for `%s`", tdecls[i].name)
    shl rax, 5
    mov rsi, [rdx+rax+TParam.name]
    LSTR rdi, "the type used for `%s`"
    xor eax, eax
    call xfmt
    mov r9, rax
    mov eax, V(i)
    mov rdx, V(bound)
    mov rdi, [rdx+rax*8]
    mov rdx, V(tdecls)
    shl rax, 5
    mov rsi, [rdx+rax+TParam.constraint]
    mov rdx, V(dmod)
    LOC_RCX VA(loc)
    call check_constraint
    test al, al
    jz .false
    inc dword V(i)
    jmp .fin
.true:
    mov eax, 1
    jmp .ret
.false:
    xor eax, eax
.ret:
    LEAVE

; pt = type_subst(ptypes[i], tps, bound, ntps)
.subst:                              ; (these two are entered with `call`: rsp is 8 off, so make room)
    sub rsp, 8
    mov eax, V(i)
    mov rdx, V(ptypes)
    mov rdi, [rdx+rax*8]
    mov rsi, V(tps)
    mov rdx, V(bound)
    mov ecx, V(ntps)
    call type_subst
    mov V(pt), rax
    add rsp, 8
    ret
; al = unify(ptypes[i], cur->type, tps, bound, ntps)
.unify_cur:
    mov eax, V(i)
    mov rdx, V(ptypes)
    mov rdi, [rdx+rax*8]
    mov rax, V(cur)
    mov rsi, [rax+CExpr.type]
    mov rdx, V(tps)
    mov rcx, V(bound)
    mov r8d, V(ntps)
    sub rsp, 8
    call unify
    add rsp, 8
    ret

; ---------------------------------------------------------------------------
; static void check_items(FnCtx *ctx, Expr **items, int n)     rdi, rsi, edx
;   check_expr(ctx, items[i], NULL) for each item: the arguments of a call that went
;   wrong are still looked at, so that their errors are reported.
; static void check_call_items(FnCtx *ctx, Expr *call)        rdi, rsi
;   check_refused_args(ctx, call->items, call->nitems), see below
; ---------------------------------------------------------------------------
FRAME check_items
LOCAL ctx
LOCAL items
LOCAL n
LOCAL i
check_items:
    ENTER
    mov V(ctx), rdi
    mov V(items), rsi
    mov V(n), rdx
    mov dword V(i), 0
.loop:
    mov eax, V(i)
    cmp eax, V(n)
    jge .done
    mov rdx, V(items)
    mov rsi, [rdx+rax*8]
    mov rdi, V(ctx)
    xor edx, edx
    call check_expr
    inc dword V(i)
    jmp .loop
.done:
    LEAVE

; static void check_refused_args(FnCtx *ctx, Expr **items, int n)     rdi, rsi, edx
;   check_items for the arguments of a call that was refused. While they are checked,
;   refused_calls is one higher: a lambda is then not asked for the parameter types the
;   call would have given it. check_call_items (every use of it is a refused call) comes
;   here with call->items and call->nitems.
check_call_items:
    mov edx, [rsi+Expr.nitems]
    mov rsi, [rsi+Expr.items]
check_refused_args:
    sub rsp, 8
    inc dword [refused_calls]
    call check_items
    dec dword [refused_calls]
    add rsp, 8
    ret

; ---------------------------------------------------------------------------
; static void check_ref_exclusive(FnCtx *ctx, Expr *call, CExpr **args, bool *refs, int nargs,
;                                 int shift, Expr *recv_ast, CExpr *recv, bool recv_is_place)
;   rdi = ctx, rsi = call, rdx = args, rcx = refs, r8d = nargs, r9d = shift; recv_ast, recv
;   and recv_is_place on the stack.
;   A variable passed with `ref` must not be mentioned by another argument of the same
;   call or by the receiver; a global cannot be passed with `ref` at all.
;   Slots: arg = args[i], root = the variable at the root of the place, k = other argument
; ---------------------------------------------------------------------------
FRAME check_ref_exclusive
LOCAL ctx
LOCAL call
LOCAL args
LOCAL refs
LOCAL nargs
LOCAL shift
ARGSTK recv_ast, 0
ARGSTK recv, 1
ARGSTK recv_is_place, 2
LOCAL i
LOCAL k
LOCAL arg
LOCAL root
check_ref_exclusive:
    ENTER
    mov V(ctx), rdi
    mov V(call), rsi
    mov V(args), rdx
    mov V(refs), rcx
    mov V(nargs), r8
    mov V(shift), r9
    mov dword V(i), 0
.arg_loop:
    mov eax, V(i)
    cmp eax, V(nargs)
    jge .recv_part
    mov rdx, V(refs)
    cmp byte [rdx+rax], 0
    je .next_arg
    mov rdx, V(args)
    mov rcx, [rdx+rax*8]
    test rcx, rcx
    jz .next_arg
    mov V(arg), rcx
    mov rdx, [rcx+CExpr.type]
    cmp dword [rdx+Type.kind], TY_ERROR
    je .next_arg
    mov rdi, rcx
    call place_root
    test rax, rax
    jz .next_arg
    mov V(root), rax
    cmp byte [rax+CVar.is_global], 0
    je .not_global
    mov rcx, [rax+CVar.name]
    mov rax, V(arg)
    ERR_AT rax+CExpr.loc, "the global `%s` cannot be passed with `ref`", 10, "help: copy it into a local variable first"
    jmp .next_arg
.not_global:
    mov rax, V(root)
    cmp byte [rax+CVar.is_tmp], 0
    jne .next_arg
    mov rdx, [rax+CVar.name]
    cmp byte [rdx], 0
    je .next_arg
    mov dword V(k), 0                 ; the other arguments must not mention it
.scan:
    mov eax, V(k)
    mov rdx, V(call)
    cmp eax, [rdx+Expr.nitems]
    jge .scan_done
    mov ecx, eax
    add ecx, V(shift)
    cmp ecx, V(i)
    je .scan_next
    mov rdx, [rdx+Expr.items]
    mov rdi, [rdx+rax*8]
    mov rax, V(root)
    mov rsi, [rax+CVar.name]
    call expr_mentions
    test al, al
    jz .scan_next
    mov eax, V(k)
    mov rdx, V(call)
    mov rdx, [rdx+Expr.items]
    mov rax, [rdx+rax*8]
    mov rcx, V(root)
    mov rcx, [rcx+CVar.name]
    ERR_AT rax+Expr.loc, "`%s` is passed with `ref` in this call, so it cannot also be used elsewhere in the same call"
    jmp .scan_done
.scan_next:
    inc dword V(k)
    jmp .scan
.scan_done:
    cmp qword V(recv_ast), 0          ; nor may the expression the method is called on
    je .next_arg
    cmp dword V(shift), 0
    je .check_recv
    cmp dword V(i), 0
    je .next_arg
.check_recv:
    mov rdi, V(recv_ast)
    mov rax, V(root)
    mov rsi, [rax+CVar.name]
    call expr_mentions
    test al, al
    jz .next_arg
    mov rax, V(root)
    mov rcx, [rax+CVar.name]
    mov rax, V(arg)
    ERR_AT rax+CExpr.loc, "`%s` is passed with `ref` to a method called on it"
.next_arg:
    inc dword V(i)
    jmp .arg_loop

.recv_part:                           ; the receiver, if it is a place, against the `ref` arguments
    cmp qword V(recv), 0
    je .done
    cmp byte V(recv_is_place), 0
    je .done
    mov rdi, V(recv)
    call place_root
    test rax, rax
    jz .done
    mov V(root), rax
    cmp byte [rax+CVar.is_tmp], 0
    jne .done
    mov rdx, [rax+CVar.name]
    cmp byte [rdx], 0
    je .done
    mov dword V(k), 0
.rscan:
    mov eax, V(k)
    mov rdx, V(call)
    cmp eax, [rdx+Expr.nitems]
    jge .done
    mov rcx, [rdx+Expr.refs]
    test rcx, rcx
    jz .done
    cmp byte [rcx+rax], 0
    je .rnext
    mov rdx, [rdx+Expr.items]
    mov rdi, [rdx+rax*8]
    mov rax, V(root)
    mov rsi, [rax+CVar.name]
    call expr_mentions
    test al, al
    jz .rnext
    mov eax, V(k)
    mov rdx, V(call)
    mov rdx, [rdx+Expr.items]
    mov rax, [rdx+rax*8]
    mov rcx, V(root)
    mov rcx, [rcx+CVar.name]
    ERR_AT rax+Expr.loc, "`%s` is passed with `ref` to a method called on it"
.rnext:
    inc dword V(k)
    jmp .rscan
.done:
    LEAVE

; ---------------------------------------------------------------------------
; static CExpr *arg_fit(FnCtx *ctx, FuncDecl *d, int i, CExpr *v, Type *pt, Loc loc,
;                       const char *pname)
;   rdi = ctx, rsi = d, edx = i, rcx = v, r8 = pt, r9 = pname; loc on the stack.
;   Fits an argument to its parameter. When it does not fit, the message is followed by
;   where the parameter is declared.
;   Slots: nerr = error_count before, r = the fitted argument
; ---------------------------------------------------------------------------
FRAME arg_fit
LOCAL ctx
LOCAL d
LOCAL i
LOCAL v
LOCAL pt
LOCAL pname
ARGSTK loc, 0
LOCAL nerr
LOCAL r
arg_fit:
    ENTER
    mov V(ctx), rdi
    mov V(d), rsi
    mov V(i), rdx
    mov V(v), rcx
    mov V(pt), r8
    mov V(pname), r9
    mov eax, [error_count]
    mov V(nerr), rax
    mov rsi, V(pname)                 ; coerce(ctx, v, pt, loc, xfmt("the argument for `%s`", pname))
    LSTR rdi, "the argument for `%s`"
    xor eax, eax
    call xfmt
    mov r9, rax
    mov rdi, V(ctx)
    mov rsi, V(v)
    mov rdx, V(pt)
    LOC_RCX VA(loc)
    call coerce
    mov V(r), rax
    mov eax, [error_count]
    cmp eax, V(nerr)
    je .ret
    mov rax, V(d)
    test rax, rax
    jz .ret
    mov rax, [rax+FuncDecl.params]    ; note_at(d->params[i].loc, ...)
    mov edx, V(i)
    imul rdx, rdx, Param_size
    add rax, rdx
    mov rcx, V(pname)
    LOC_RDI rax+Param.loc
    LSTR rdx, "the parameter `%s` is declared here"
    xor eax, eax
    call note_at
.ret:
    mov rax, V(r)
    LEAVE

; ---------------------------------------------------------------------------
; static CExpr *finish_arg(FnCtx *ctx, FuncDecl *d, int i, Type *pt, bool isref, Expr *ast,
;                          bool given_ref, CExpr *pre, Loc loc)
;   rdi = ctx, rsi = d, edx = i, rcx = pt, r8d = isref, r9 = ast; given_ref, pre and loc on
;   the stack. The checked argument for parameter i (of type pt): the one already checked
;   (pre), or the written one (ast), or the parameter's default value; NULL if there is none.
;   Slots: pname = the parameter's name, t = scratch
; ---------------------------------------------------------------------------
FRAME finish_arg
LOCAL ctx
LOCAL d
LOCAL i
LOCAL pt
LOCAL isref
LOCAL ast
ARGSTK given_ref, 0
ARGSTK pre, 1
ARGSTK loc, 2
LOCAL pname
LOCAL t
finish_arg:
    ENTER 16
    mov V(ctx), rdi
    mov V(d), rsi
    mov V(i), rdx
    mov V(pt), rcx
    mov V(isref), r8
    mov V(ast), r9
    mov rax, V(d)                     ; pname = d ? d->params[i].name : "the parameter"
    test rax, rax
    jz .anon
    mov rcx, [rax+FuncDecl.params]
    mov edx, V(i)
    imul rdx, rdx, Param_size
    mov rax, [rcx+rdx+Param.name]
    jmp .named
.anon:
    LSTR rax, "the parameter"
.named:
    mov V(pname), rax
    cmp qword V(ast), 0
    je .no_ast_checks
    cmp byte V(isref), 0
    je .not_ref_param
    cmp byte V(given_ref), 0          ; a `ref` parameter needs `ref` at the call
    jne .no_ast_checks
    mov rcx, V(pname)
    mov rax, V(ast)
    ERR_AT rax+Expr.loc, "`%s` is a `ref` parameter", 10, "help: write `ref` before this argument, to show at the call that it may be changed"
    jmp .no_ast_checks
.not_ref_param:
    cmp byte V(given_ref), 0          ; and `ref` is only for `ref` parameters
    je .no_ast_checks
    mov rcx, V(pname)
    mov rax, V(ast)
    ERR_AT rax+Expr.loc, "`%s` is not a `ref` parameter", 10, "help: remove `ref`"
.no_ast_checks:
    cmp qword V(pre), 0
    je .no_pre
    cmp byte V(isref), 0
    je .coerce_pre
    mov rax, V(pre)                   ; a `ref` argument must have exactly the parameter's type
    mov rdx, [rax+CExpr.type]
    cmp rdx, V(pt)
    je .return_pre
    cmp dword [rdx+Type.kind], TY_ERROR
    je .return_pre
    mov rdi, V(pt)
    call type_str
    mov V(t), rax
    mov rax, V(pre)
    mov rdi, [rax+CExpr.type]
    call type_str
    mov r8, rax
    mov rcx, V(t)
    mov rax, V(pre)
    ERR_AT rax+CExpr.loc, "a `ref` argument must be exactly `%s`, but this is `%s`"
.return_pre:
    mov rax, V(pre)
    jmp .ret
.coerce_pre:
    mov rcx, V(pre)                   ; arg_fit(ctx, d, i, pre, pt, pre->loc, pname)
    COPY_LOC rsp, rcx+CExpr.loc
.fit:
    mov rdi, V(ctx)
    mov rsi, V(d)
    mov edx, V(i)
    mov r8, V(pt)
    mov r9, V(pname)
    call arg_fit
    jmp .ret

.no_pre:
    cmp qword V(ast), 0
    je .no_ast
    cmp byte V(isref), 0
    je .plain_ast
    mov rdi, V(ctx)                   ; p = check_place(ctx, ast, true, "pass with `ref`")
    mov rsi, V(ast)
    mov edx, 1
    LSTR rcx, "pass with `ref`"
    call check_place
    mov V(t), rax
    cmp dword [rax+CExpr.kind], CE_VAR   ; the call may set a variable to `none`: it is no longer narrowed
    jne .not_variable
    mov rdx, [rax+CExpr.var]
    mov qword [rdx+CVar.narrowed], 0
.not_variable:
    mov rdx, [rax+CExpr.type]
    cmp rdx, V(pt)
    je .return_t
    cmp dword [rdx+Type.kind], TY_ERROR
    je .return_t
    mov rdi, V(pt)
    call type_str
    mov V(pname), rax                 ; (the name is not needed any more)
    mov rax, V(t)
    mov rdi, [rax+CExpr.type]
    call type_str
    mov r8, rax
    mov rcx, V(pname)
    mov rax, V(ast)
    ERR_AT rax+Expr.loc, "a `ref` argument must be exactly `%s`, but this is `%s`"
.return_t:
    mov rax, V(t)
    jmp .ret
.plain_ast:
    mov rdi, V(ctx)                   ; arg_fit(ctx, d, i, check_expr(ctx, ast, pt), pt, ast->loc, pname)
    mov rsi, V(ast)
    mov rdx, V(pt)
    call check_expr
    mov rcx, rax
    mov rdx, V(ast)
    COPY_LOC rsp, rdx+Expr.loc
    jmp .fit
.no_ast:
    mov rax, V(d)                     ; the parameter's default value, checked in its own module
    test rax, rax
    jz .none
    mov rcx, [rax+FuncDecl.params]
    mov edx, V(i)
    imul rdx, rdx, Param_size
    mov rsi, [rcx+rdx+Param.def]
    test rsi, rsi
    jz .none
    mov rdi, V(ctx)
    mov rcx, [rdi+FnCtx.mod]
    mov V(t), rcx                     ; save = ctx->mod
    mov rcx, [rax+FuncDecl.module]
    mov [rdi+FnCtx.mod], rcx
    mov rdx, V(pt)
    LSTR rcx, "the default value"
    call check_expr_to
    mov rdi, V(ctx)
    mov rcx, V(t)
    mov [rdi+FnCtx.mod], rcx
    jmp .ret
.none:
    xor eax, eax
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; static CExpr *call_function(FnCtx *ctx, FuncDecl *d, Type *owner, CExpr *first,
;                             Expr *recv_ast, bool static_call, Expr *call, Type *expected,
;                             TypeExpr **targs, int ntargs)
;   rdi = ctx, rsi = d, rdx = owner, rcx = first, r8 = recv_ast, r9 = static_call; call,
;   expected, targs and ntargs on the stack.
;   Check a call of the function or method declared by d: count the arguments, work out
;   the type placeholders, instantiate the function and check every argument against it.
;     owner: the type, for a method (then `first` is the receiver)
;     first without owner: an already checked first argument (a library function used as a
;     method)
;   Slots: np = parameter count, shift = 1 when first is an argument, given = arguments
;   written + shift, required = the first np - (trailing defaults) parameters, items = the
;   argument expressions by parameter, pre = arguments checked early, prefs = which
;   parameters are `ref`, f = the function instance, c = the call being built, extra = 1
;   for the receiver, bad = some argument failed, recv/recv_place = the receiver
; ---------------------------------------------------------------------------
FRAME call_function
LOCAL ctx
LOCAL d
LOCAL owner
LOCAL first
LOCAL recv_ast
LOCAL static_call
ARGSTK call, 0
ARGSTK expected, 1
ARGSTK targs, 2
ARGSTK ntargs, 3
LOCAL loc, 16
LOCAL np
LOCAL shift
LOCAL given
LOCAL required
LOCAL items
LOCAL pre
LOCAL prefs
LOCAL f
LOCAL extra
LOCAL c
LOCAL bad
LOCAL i
LOCAL tps
LOCAL ptypes
LOCAL ret
LOCAL bound, 256
LOCAL recv
LOCAL recv_place
LOCAL a
LOCAL given_ref
call_function:
    ENTER 96
    mov V(ctx), rdi
    mov V(d), rsi
    mov V(owner), rdx
    mov V(first), rcx
    mov V(recv_ast), r8
    mov V(static_call), r9
    mov rdx, V(call)
    COPY_LOC VA(loc), rdx+Expr.loc
    mov eax, [rsi+FuncDecl.nparams]
    mov V(np), rax
    xor eax, eax                      ; shift = (first && !owner) ? 1 : 0
    cmp qword V(first), 0
    je .shift_set
    cmp qword V(owner), 0
    jne .shift_set
    mov eax, 1
.shift_set:
    mov V(shift), rax
    mov ecx, [rdx+Expr.nitems]
    add ecx, eax
    mov V(given), rcx
    mov rdi, V(ctx)                   ; a global's starting value may not call anything
    cmp byte [rdi+FnCtx.in_global_init], 0
    je .not_global_init
    cmp byte [rsi+FuncDecl.is_lib], 0
    jne .not_global_init
    mov rcx, [rsi+FuncDecl.name]
    ERR_AT VA(loc), "a global's starting value may use only literals, operators and earlier globals, not a call to `%s`"
    jmp .error
.not_global_init:
    mov rsi, V(d)
    cmp byte [rsi+FuncDecl.is_private], 0
    je .access_ok
    cmp qword V(owner), 0
    je .private_function
    mov rdi, V(ctx)                   ; a private method: only inside its type
    mov rsi, V(owner)
    call inside_type
    test al, al
    jnz .access_ok
    jmp .private_error
.private_function:                    ; a private function: only inside its module
    mov rax, [rsi+FuncDecl.module]
    mov rcx, V(ctx)
    cmp rax, [rcx+FnCtx.mod]
    je .access_ok
.private_error:
    mov rsi, V(d)
    mov rcx, [rsi+FuncDecl.name]
    ERR_AT VA(loc), "`%s` is private"
    jmp .error
.access_ok:
    mov rsi, V(d)                     ; required = index of the last parameter without a default, + 1
    mov dword V(required), 0
    xor ecx, ecx
    mov rdx, [rsi+FuncDecl.params]
.req:
    cmp ecx, V(np)
    jge .req_done
    mov eax, ecx
    imul rax, rax, Param_size
    cmp qword [rdx+rax+Param.def], 0
    jne .req_next
    lea eax, [rcx+1]
    mov V(required), rax
.req_next:
    inc ecx
    jmp .req
.req_done:
    mov eax, V(given)
    cmp eax, V(np)
    jg .count_bad
    cmp eax, V(required)
    jge .count_ok
.count_bad:
    mov rdx, V(call)
    mov eax, V(np)
    sub eax, V(shift)                 ; want
    mov r10d, [rdx+Expr.nitems]       ; have
    SEL_WAS rdx, r10d, r11
    mov [rsp], r10
    mov [rsp+8], rdx
    mov rsi, V(d)
    mov rcx, [rsi+FuncDecl.name]
    mov r11d, V(required)
    cmp r11d, V(np)
    jne .count_range
    mov r8d, eax
    SEL_S r9, eax, r11
    ERR_AT VA(loc), "`%s` takes %d argument%s, but %d %s given"
    jmp .count_checked
.count_range:
    sub r11d, V(shift)
    mov r8d, r11d
    mov r9d, eax
    ERR_AT VA(loc), "`%s` takes %d to %d arguments, but %d %s given"
.count_checked:
    mov rax, V(d)                     ; note_at(d->loc, "`%s` is declared here", d->name)
    mov rcx, [rax+FuncDecl.name]
    LOC_RDI rax+FuncDecl.loc
    LSTR rdx, "`%s` is declared here"
    xor eax, eax
    call note_at
    mov rdi, V(ctx)
    mov rsi, V(call)
    call check_call_items
    jmp .error
.count_ok:
    mov eax, V(np)                    ; items, pre, prefs: np + 1 entries each
    inc eax
    mov edi, eax
    shl rdi, 3
    call xalloc
    mov V(items), rax
    mov eax, V(np)
    inc eax
    mov edi, eax
    shl rdi, 3
    call xalloc
    mov V(pre), rax
    mov eax, V(np)
    inc eax
    mov edi, eax
    call xalloc
    mov V(prefs), rax
    mov rsi, V(d)                     ; prefs[i] = d->params[i].is_ref
    mov rdx, [rsi+FuncDecl.params]
    xor ecx, ecx
.prefs:
    cmp ecx, V(np)
    jge .prefs_done
    mov r8d, ecx
    imul r8, r8, Param_size
    mov r9b, [rdx+r8+Param.is_ref]
    mov [rax+rcx], r9b
    inc ecx
    jmp .prefs
.prefs_done:
    cmp dword V(shift), 0             ; if (shift) pre[0] = first
    je .no_first
    mov rdx, V(pre)
    mov rcx, V(first)
    mov [rdx], rcx
.no_first:
    mov rdx, V(call)                  ; items[i + shift] = call->items[i]
    mov rsi, [rdx+Expr.items]
    mov rdi, V(items)
    mov eax, V(shift)
    lea rdi, [rdi+rax*8]
    xor ecx, ecx
.copy_items:
    cmp ecx, [rdx+Expr.nitems]
    jge .copied
    mov rax, [rsi+rcx*8]
    mov [rdi+rcx*8], rax
    inc ecx
    jmp .copy_items
.copied:

    ; ---- instantiate the function
    mov rsi, V(d)
    cmp dword [rsi+FuncDecl.ntparams], 0
    jne .generic
    cmp dword V(ntargs), 0
    je .instance_plain
    mov rcx, [rsi+FuncDecl.name]
    ERR_AT VA(loc), "`%s` does not take type arguments"
    jmp .error
.instance_plain:
    mov rdi, V(owner)
    test rdi, rdi
    jz .plain_function
    mov rsi, V(d)
    xor edx, edx
    xor ecx, ecx
    call method_instance
    jmp .have_f
.plain_function:
    mov rdi, V(d)
    xor esi, esi
    xor edx, edx
    call func_instance
    jmp .have_f
.generic:
    cmp dword [rsi+FuncDecl.ntparams], 32
    jle .generic_ok
    ERR_AT VA(loc), "too many type placeholders"
    jmp .error
.generic_ok:
    mov rdi, rsi                      ; func_template(d, owner, &tps, &ptypes, &ret)
    mov rsi, V(owner)
    lea rdx, V(tps)
    lea rcx, V(ptypes)
    lea r8, V(ret)
    call func_template
    mov rsi, V(d)
    mov rax, V(prefs)                 ; infer_generic(ctx, tps, d->tparams, d->ntparams, d->module,
    mov [rsp], rax                    ;   ptypes, prefs, items, pre, np, targs, ntargs, ret,
    mov rax, V(items)                 ;   expected, bound, loc, d->name)
    mov [rsp+8], rax
    mov rax, V(pre)
    mov [rsp+16], rax
    mov eax, V(np)
    mov [rsp+24], rax
    mov rax, V(targs)
    mov [rsp+32], rax
    mov eax, V(ntargs)
    mov [rsp+40], rax
    mov rax, V(ret)
    mov [rsp+48], rax
    mov rax, V(expected)
    mov [rsp+56], rax
    lea rax, V(bound)
    mov [rsp+64], rax
    mov rax, [VA(loc)]
    mov [rsp+72], rax
    mov eax, [VA(loc)+8]
    mov [rsp+80], rax
    mov rax, [rsi+FuncDecl.name]
    mov [rsp+88], rax
    mov rdi, V(ctx)
    mov rdx, [rsi+FuncDecl.tparams]
    mov ecx, [rsi+FuncDecl.ntparams]
    mov r8, [rsi+FuncDecl.module]
    mov rsi, V(tps)
    mov r9, V(ptypes)
    call infer_generic
    test al, al
    jnz .inferred
    inc dword [refused_calls]         ; the arguments not checked yet are looked at anyway
    mov dword V(i), 0
.look:
    mov eax, V(i)
    cmp eax, V(np)
    jge .looked
    mov rdx, V(pre)
    cmp qword [rdx+rax*8], 0
    jne .look_next
    mov rdx, V(items)
    mov rsi, [rdx+rax*8]
    test rsi, rsi
    jz .look_next
    mov rdi, V(ctx)
    xor edx, edx
    call check_expr
.look_next:
    inc dword V(i)
    jmp .look
.looked:
    dec dword [refused_calls]
    jmp .error
.inferred:
    mov rsi, V(d)
    mov rdi, V(owner)
    test rdi, rdi
    jz .generic_function
    lea rdx, V(bound)                 ; method_instance(owner, d, bound, d->ntparams)
    mov ecx, [rsi+FuncDecl.ntparams]
    call method_instance
    jmp .have_f
.generic_function:
    mov rdi, rsi                      ; func_instance(d, bound, d->ntparams)
    lea rsi, V(bound)
    mov edx, [rdi+FuncDecl.ntparams]
    call func_instance
.have_f:
    mov V(f), rax

    ; ---- build the call
    xor eax, eax
    cmp qword V(owner), 0
    setne al
    mov V(extra), rax
    mov edi, CE_CALL
    mov rsi, V(f)
    mov rsi, [rsi+Func.ret]
    LOC_RDX VA(loc)
    call ce_new
    mov V(c), rax
    mov rcx, V(f)
    mov [rax+CExpr.fn], rcx
    mov edx, V(np)
    add edx, V(extra)
    mov [rax+CExpr.nargs], edx
    lea edi, [rdx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.args], rax
    mov edi, V(np)
    add edi, V(extra)
    inc edi
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.refs], rax
    mov dword V(bad), 0
    mov dword V(i), 0
.arg_loop:
    mov eax, V(i)
    cmp eax, V(np)
    jge .args_done
    mov dword V(given_ref), 0         ; given_ref = items[i] && call->refs && i - shift >= 0 && call->refs[i - shift]
    mov rdx, V(items)
    cmp qword [rdx+rax*8], 0
    je .given_ref_set
    mov rdx, V(call)
    mov rcx, [rdx+Expr.refs]
    test rcx, rcx
    jz .given_ref_set
    sub eax, V(shift)
    js .given_ref_set
    cmp byte [rcx+rax], 0
    je .given_ref_set
    mov dword V(given_ref), 1
.given_ref_set:
    mov eax, V(i)
    mov rcx, V(f)                     ; rcx = f->params[i]
    mov rcx, [rcx+Func.params]
    mov rcx, [rcx+rax*8]
    movzx r8d, byte [rcx+CVar.is_ref]
    mov rcx, [rcx+CVar.type]
    xor r9d, r9d                      ; ast = items[i], except for the first argument of a
    cmp dword V(shift), 0             ; library function used as a method: that one has no
    je .ast_items                     ; expression of its own and counts as `ref` exactly when
    test eax, eax                     ; its parameter is
    jnz .ast_items
    mov V(given_ref), r8d
    jmp .have_ast
.ast_items:
    mov rdx, V(items)
    mov r9, [rdx+rax*8]
.have_ast:
    mov rdx, V(pre)
    mov rdx, [rdx+rax*8]
    mov [rsp+8], rdx                  ; pre[i]
    mov edx, V(given_ref)
    mov [rsp], rdx
    mov rdx, [VA(loc)]
    mov [rsp+16], rdx
    mov edx, [VA(loc)+8]
    mov [rsp+24], rdx
    mov rdi, V(ctx)
    mov rsi, V(d)
    mov edx, eax
    call finish_arg
    test rax, rax
    jnz .have_a
    mov dword V(bad), 1
    jmp .arg_next
.have_a:
    mov V(a), rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    jne .a_ok
    mov dword V(bad), 1
.a_ok:
    mov eax, V(i)                     ; c->args[i + extra] = a; c->refs[i + extra] = param is `ref`
    add eax, V(extra)
    mov rcx, V(c)
    mov rdx, [rcx+CExpr.args]
    mov rsi, V(a)
    mov [rdx+rax*8], rsi
    mov rdx, [rcx+CExpr.refs]
    mov rsi, V(f)
    mov rsi, [rsi+Func.params]
    mov r8d, V(i)
    mov rsi, [rsi+r8*8]
    mov r9b, [rsi+CVar.is_ref]
    mov [rdx+rax], r9b
.arg_next:
    inc dword V(i)
    jmp .arg_loop
.args_done:
    cmp dword V(bad), 0
    jne .error

    ; ---- the receiver
    mov qword V(recv_place), 0
    mov rdx, V(owner)
    test rdx, rdx
    jz .receiver_done
    mov rax, V(first)
    mov V(recv), rax
    cmp dword [rdx+Type.kind], TY_CLASS
    jne .not_class
    mov rsi, V(d)                     ; a constructor call has a dummy receiver (a CE_INT)
    cmp byte [rsi+FuncDecl.is_ctor], 0
    je .coerce_recv
    cmp dword [rax+CExpr.kind], CE_INT
    je .recv_coerced
.coerce_recv:
    mov rdi, V(ctx)
    mov rsi, rax
    LOC_RCX VA(loc)
    LSTR r9, "the object the method is called on"
    call coerce
    mov V(recv), rax
.recv_coerced:
    mov rax, V(f)                     ; a method with a slot is called through the class's table
    cmp dword [rax+Func.slot], 0
    jl .receiver_set
    cmp byte V(static_call), 0
    jne .receiver_set
    mov rcx, V(c)
    mov dword [rcx+CExpr.kind], CE_CALL_VIRT
    jmp .receiver_set
.not_class:
    cmp dword [rdx+Type.kind], TY_STRUCT
    jne .receiver_set
    mov rax, V(f)
    mov rcx, V(ctx)
    cmp rax, [rcx+FnCtx.fn]
    je .no_ensure
    mov rdi, rax
    call ensure_checked
.no_ensure:
    mov rax, V(f)                     ; mutates = f->mutates_this || (f->state == 1 && f != ctx->fn)
    cmp byte [rax+Func.mutates_this], 0
    jne .mutates
    cmp dword [rax+Func.state], 1
    jne .not_mutating
    mov rcx, V(ctx)
    cmp rax, [rcx+FnCtx.fn]
    je .not_mutating
.mutates:
    mov rsi, V(d)
    mov rdx, [rsi+FuncDecl.name]
    mov rsi, rdx
    LSTR rdi, "call `%s`, which changes it, on"
    xor eax, eax
    call xfmt
    mov r8, rax
    mov rdi, V(ctx)
    mov rsi, V(recv)
    LOC_RDX VA(loc)
    xor r9d, r9d
    call require_writable
    test al, al
    jnz .writable
    jmp .error
.writable:
    mov rcx, V(c)
    mov byte [rcx+CExpr.by_copy], 1
.not_mutating:
    mov qword V(recv_place), 1
.receiver_set:
    mov rax, V(c)
    mov rdx, [rax+CExpr.args]
    mov rcx, V(recv)
    mov [rdx], rcx
.receiver_done:
    mov r10, V(c)                     ; check_ref_exclusive(ctx, call, c->args + extra, c->refs + extra,
    mov r11, V(extra)                 ;   np, shift, recv_ast, owner ? c->args[0] : NULL, recv_place)
    mov rdx, [r10+CExpr.args]
    lea rdx, [rdx+r11*8]
    mov rcx, [r10+CExpr.refs]
    add rcx, r11
    mov rax, V(recv_ast)
    mov [rsp], rax
    xor eax, eax
    cmp qword V(owner), 0
    je .no_recv_arg
    mov rax, [r10+CExpr.args]
    mov rax, [rax]
.no_recv_arg:
    mov [rsp+8], rax
    mov rax, V(recv_place)
    mov [rsp+16], rax
    mov rdi, V(ctx)
    mov rsi, V(call)
    mov r8d, V(np)
    mov r9d, V(shift)
    call check_ref_exclusive
    mov rax, V(f)                     ; a call of the function by itself is wrapped for `decreases`
    mov rcx, V(ctx)
    cmp rax, [rcx+FnCtx.fn]
    jne .return_c
    cmp qword [rcx+FnCtx.dec0], 0
    je .return_c
    cmp byte [rcx+FnCtx.in_contract], 0
    jne .return_c
    mov rdi, rcx
    mov rsi, V(c)
    LOC_RDX VA(loc)
    call wrap_decreases
    jmp .ret
.return_c:
    mov rax, V(c)
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; static CExpr *call_closure(FnCtx *ctx, CExpr *callee, Expr *call)    rdi, rsi, rdx
;   A call of a function value (a variable, a field, any expression of function type).
;   Slots: ft = the callee's type, c = the call being built
; ---------------------------------------------------------------------------
FRAME call_closure
LOCAL ctx
LOCAL callee
LOCAL call
LOCAL loc, 16
LOCAL ft
LOCAL c
LOCAL i
call_closure:
    ENTER 16
    mov V(ctx), rdi
    mov V(callee), rsi
    mov V(call), rdx
    COPY_LOC VA(loc), rdx+Expr.loc
    mov rax, [rsi+CExpr.type]
    mov V(ft), rax
    mov ecx, [rax+Type.kind]
    cmp ecx, TY_ERROR
    jne .not_error
    mov rdi, V(ctx)                   ; the callee is wrong already: look at the arguments, give it back
    mov rsi, V(call)
    call check_call_items
    mov rax, V(callee)
    jmp .ret
.not_error:
    cmp ecx, TY_PY
    jne .not_py
    mov rdi, V(ctx)                   ; a Python value is called by the Python rules
    mov rsi, V(callee)
    mov rdx, V(call)
    call py_call
    jmp .ret
.not_py:
    cmp ecx, TY_FUNC
    je .is_func
    mov rdi, rax
    call type_str
    mov rcx, rax
    ERR_AT VA(loc), "this is a `%s`, not a function, so it cannot be called"
    mov rdi, V(ctx)
    mov rsi, V(call)
    call check_call_items
    jmp .error
.is_func:
    mov rdx, V(call)
    mov r8d, [rdx+Expr.nitems]
    mov rcx, V(ft)
    mov ecx, [rcx+Type.nargs]
    cmp r8d, ecx
    je .count_ok
    mov r10d, r8d                     ; "this function value takes %d argument%s, but %d %s given"
    mov r9d, r8d
    SEL_WAS rdx, r10d, r11
    mov [rsp], rdx
    SEL_S r8, ecx, r11
    ERR_AT VA(loc), "this function value takes %d argument%s, but %d %s given"
    jmp .error
.count_ok:
    mov edi, CE_CALL_CLOSURE
    mov rsi, V(ft)
    mov rsi, [rsi+Type.ret]
    LOC_RDX VA(loc)
    call ce_new
    mov V(c), rax
    mov rcx, V(callee)
    mov [rax+CExpr.a], rcx
    mov rdx, V(call)
    mov ecx, [rdx+Expr.nitems]
    mov [rax+CExpr.nargs], ecx
    lea edi, [rcx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.args], rax
    mov dword V(i), 0
.arg_loop:
    mov eax, V(i)
    mov rdx, V(call)
    cmp eax, [rdx+Expr.nitems]
    jge .done
    mov rcx, [rdx+Expr.refs]
    test rcx, rcx
    jz .no_ref
    cmp byte [rcx+rax], 0
    je .no_ref
    mov rdx, [rdx+Expr.items]
    mov rcx, [rdx+rax*8]
    ERR_AT rcx+Expr.loc, "a function value cannot take `ref` arguments"
    mov eax, V(i)
    mov rdx, V(call)
.no_ref:
    mov rdx, [rdx+Expr.items]         ; c->args[i] = check_expr_to(ctx, call->items[i], ft->args[i], "the argument")
    mov rsi, [rdx+rax*8]
    mov rcx, V(ft)
    mov rcx, [rcx+Type.args]
    mov rdx, [rcx+rax*8]
    mov rdi, V(ctx)
    LSTR rcx, "the argument"
    call check_expr_to
    mov ecx, V(i)
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    inc dword V(i)
    jmp .arg_loop
.done:
    mov rax, V(c)
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; static CExpr *call_iface(FnCtx *ctx, Type *iface, Method *m, CExpr *recv, Expr *call)
;   rdi, rsi, rdx, rcx, r8. A call of a method of an interface (through its table).
;   Slots: sig = the method's declaration, tb = the interface's type bindings, c = the call
; ---------------------------------------------------------------------------
FRAME call_iface
LOCAL ctx
LOCAL iface
LOCAL m
LOCAL recv
LOCAL call
LOCAL loc, 16
LOCAL sig
LOCAL tb
LOCAL c
LOCAL i
LOCAL pt
call_iface:
    ENTER 32
    mov V(ctx), rdi
    mov V(iface), rsi
    mov V(m), rdx
    mov V(recv), rcx
    mov V(call), r8
    COPY_LOC VA(loc), r8+Expr.loc
    mov rax, [rdx+Method.decl]
    mov V(sig), rax
    mov rdi, rsi                      ; tb = type_tbinds(iface, NULL)
    xor esi, esi
    call type_tbinds
    mov V(tb), rax
    mov rax, V(call)
    mov rdx, V(sig)
    mov ecx, [rax+Expr.nitems]
    cmp ecx, [rdx+FuncDecl.nparams]
    je .count_ok
    mov r10d, ecx                     ; "`%s` takes %d argument%s, but %d %s given"
    SEL_WAS r11, r10d, rax
    mov [rsp], r10
    mov [rsp+8], r11
    mov r8d, [rdx+FuncDecl.nparams]
    SEL_S r9, r8d, rax
    mov rcx, [rdx+FuncDecl.name]
    ERR_AT VA(loc), "`%s` takes %d argument%s, but %d %s given"
    jmp .error
.count_ok:
    mov rsi, V(tb)                    ; the result type is looked up first
    mov rdx, V(sig)
    mov rdi, [rdx+FuncDecl.module]
    mov rdx, [rdx+FuncDecl.ret]
    call resolve_type
    mov edi, CE_CALL_IFACE
    mov rsi, rax
    LOC_RDX VA(loc)
    call ce_new
    mov V(c), rax
    mov rcx, V(iface)
    mov [rax+CExpr.type2], rcx
    mov rdx, V(m)
    mov ecx, [rdx+Method.slot]
    mov [rax+CExpr.index], ecx
    mov rdx, V(sig)
    mov ecx, [rdx+FuncDecl.nparams]
    inc ecx
    mov [rax+CExpr.nargs], ecx
    lea edi, [rcx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.args], rax
    mov edi, [rcx+CExpr.nargs]
    inc edi
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.refs], rax
    mov rdx, [rcx+CExpr.args]
    mov rax, V(recv)
    mov [rdx], rax
    mov dword V(i), 0
.arg_loop:
    mov eax, V(i)
    mov rdx, V(sig)
    cmp eax, [rdx+FuncDecl.nparams]
    jge .done
    imul rax, rax, Param_size         ; pt = resolve_type(sig->module, tb, sig->params[i].type)
    mov rcx, [rdx+FuncDecl.params]
    mov rdx, [rcx+rax+Param.type]
    mov rdi, V(sig)
    mov rdi, [rdi+FuncDecl.module]
    mov rsi, V(tb)
    call resolve_type
    mov V(pt), rax
    mov eax, V(i)                     ; c->args[i + 1] = finish_arg(ctx, sig, i, pt, is_ref,
    mov rdx, V(sig)                   ;   call->items[i], given_ref, NULL, loc)
    imul rcx, rax, Param_size
    mov rdx, [rdx+FuncDecl.params]
    movzx r8d, byte [rdx+rcx+Param.is_ref]
    mov rsi, V(call)
    xor edx, edx                      ; given_ref = call->refs && call->refs[i]
    mov rcx, [rsi+Expr.refs]
    test rcx, rcx
    jz .given_set
    movzx edx, byte [rcx+rax]
.given_set:
    mov [rsp], rdx
    mov qword [rsp+8], 0
    mov rcx, [VA(loc)]
    mov [rsp+16], rcx
    mov ecx, [VA(loc)+8]
    mov [rsp+24], rcx
    mov rsi, [rsi+Expr.items]
    mov r9, [rsi+rax*8]
    mov rdi, V(ctx)
    mov rsi, V(sig)
    mov edx, eax
    mov rcx, V(pt)
    call finish_arg
    mov ecx, V(i)
    inc ecx
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    mov rax, V(sig)                   ; c->refs[i + 1] = sig->params[i].is_ref
    mov r8d, V(i)
    imul r8, r8, Param_size
    mov rax, [rax+FuncDecl.params]
    mov r9b, [rax+r8+Param.is_ref]
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.refs]
    mov [rdx+rcx], r9b
    inc dword V(i)
    jmp .arg_loop
.done:
    mov rax, V(c)
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; static CExpr *intr_v(int op, Type *t, Loc *loc, int n, CExpr **argv)
;   edi = op, rsi = t, rdx = address of the Loc, ecx = n, r8 = argv
;   ce_intr(op, t, *loc, n, argv[0], ..., argv[n-1]) for n of 0 to 3: the variable arguments
;   of ce_intr are pointers, the first in r9 and the others on the stack.
; ---------------------------------------------------------------------------
intr_v:
    push rbp
    mov rbp, rsp
    sub rsp, 16
    mov r10, rdx
    mov r11, r8
    mov r8d, ecx
    mov rdx, [r10]
    mov ecx, [r10+8]
    mov r9, [r11]                     ; (with n = 0 this is never used)
    cmp r8d, 2
    jl .call
    mov rax, [r11+8]
    mov [rsp], rax
    cmp r8d, 3
    jl .call
    mov rax, [r11+16]
    mov [rsp+8], rax
.call:
    xor eax, eax
    call ce_intr
    leave
    ret

; INTR op, type, loc, n [, a1 [, a2 [, a3]]]: rax = ce_intr(op, type, loc, n, a1, ...) in a
; function that has a 24-byte slot `ia`. `type` is a source operand, `loc` an address
; (without brackets), the arguments are source operands that do not use rax.
%macro INTR 4-7
  %if %0 >= 5
    mov rax, %5
    mov V(ia), rax
  %endif
  %if %0 >= 6
    mov rax, %6
    mov [VA(ia)+8], rax
  %endif
  %if %0 >= 7
    mov rax, %7
    mov [VA(ia)+16], rax
  %endif
    mov edi, %1
    mov rsi, %2
    lea rdx, [%3]
    mov ecx, %4
    lea r8, V(ia)
    call intr_v
%endmacro

; the usual type for a value that does not say what it is: `[]` is int[], `{}` is set<int>,
; `none` is int? (the value is in slot `a`, the context in `ctx`, the Loc in `loc`)
%macro COERCE_ONE 3
    mov rax, V(a)
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], %1
    jne %%skip
    mov rdi, [%3]
    call %2
    mov rdx, rax
    mov rdi, V(ctx)
    mov rsi, V(a)
    LOC_RCX VA(loc)
    xor r9d, r9d
    call coerce
    mov V(a), rax
%%skip:
%endmacro
%macro COERCE_UNKNOWN 0
    COERCE_ONE TY_EMPTY_LIST, type_list, t_int
    COERCE_ONE TY_EMPTY_BRACES, type_set, t_int
    COERCE_ONE TY_NONE, type_opt, t_int
%endmacro

; ---------------------------------------------------------------------------
; static bool arity(Expr *call, int n, const char *name)       rdi = call, esi = n, rdx = name
;   The call must have n arguments; says so (at the call) when it has not.
; ---------------------------------------------------------------------------
arity:
    push rbp
    mov rbp, rsp
    sub rsp, 16
    cmp [rdi+Expr.nitems], esi
    je .ok
    mov r10d, [rdi+Expr.nitems]       ; "`%s` takes %d argument%s, but %d %s given"
    SEL_WAS r11, r10d, rax
    mov [rsp], r10
    mov [rsp+8], r11
    mov r8d, esi
    SEL_S r9, esi, rax
    mov rcx, rdx
    mov rax, rdi
    ERR_AT rax+Expr.loc, "`%s` takes %d argument%s, but %d %s given"
    xor eax, eax
    leave
    ret
.ok:
    mov eax, 1
    leave
    ret

; ---------------------------------------------------------------------------
; Tables of the built-in functions (names that start with two underscores are available
; to the library only).
;   cmath_tab: name, the C function, number of arguments; the arguments and the result are
;              floats
;   fn_tab: name, intrinsic, number of arguments, type of the first argument, of the second,
;           of the result. The types are codes (TC_xxx), looked up in the slots of
;           check_builtin
; ---------------------------------------------------------------------------
%macro CMATH 3
    section .rodata
%%n: db %1, 0
%%c: db %2, 0
    section .data
    dq %%n, %%c, %3
%endmacro
section .data
align 8
cmath_tab:
    CMATH "__sqrt", "sqrt", 1
    CMATH "__sin", "sin", 1
    CMATH "__cos", "cos", 1
    CMATH "__tan", "tan", 1
    CMATH "__asin", "asin", 1
    CMATH "__acos", "acos", 1
    CMATH "__atan", "atan", 1
    CMATH "__exp", "exp", 1
    CMATH "__log", "log", 1
    CMATH "__log2", "log2", 1
    CMATH "__log10", "log10", 1
    CMATH "__floor", "floor", 1
    CMATH "__ceil", "ceil", 1
    CMATH "__round", "round", 1
    CMATH "__trunc", "trunc", 1
    CMATH "__fabs", "fabs", 1
    CMATH "__pow", "pow", 2
    CMATH "__atan2", "atan2", 2
    CMATH "__fmod", "fmod", 2
cmath_end:
%define CMATH_COUNT ((cmath_end - cmath_tab) / 24)

TC_NONE        equ 0
TC_STRING      equ 1
TC_INT         equ 2
TC_CHAR        equ 3
TC_FLOAT       equ 4
TC_VOID        equ 5
TC_BOOL        equ 6
TC_BYTES       equ 7                  ; byte[]
TC_STRINGS     equ 8                  ; string[]
TC_OPT_STRING  equ 9                  ; string?
TC_OPT_STRINGS equ 10                 ; string[]?
TC_COUNT       equ 11

%macro FNTAB 6
    section .rodata
%%n: db %1, 0
    section .data
    dq %%n, %2, %3, %4, %5, %6
%endmacro
section .data
align 8
fn_tab:
    FNTAB "__str_from_bytes", I_STR_FROM_BYTES, 1, TC_BYTES, TC_NONE, TC_STRING
    FNTAB "__str_bytes", I_STR_BYTES, 1, TC_STRING, TC_NONE, TC_BYTES
    FNTAB "__str_from_char", I_STR_FROM_CHAR, 1, TC_CHAR, TC_NONE, TC_STRING
    FNTAB "__exit", I_EXIT, 1, TC_INT, TC_NONE, TC_VOID
    FNTAB "__args", I_ARGS, 0, TC_NONE, TC_NONE, TC_STRINGS
    FNTAB "__clock", I_CLOCK, 0, TC_NONE, TC_NONE, TC_FLOAT
    FNTAB "__random", I_RANDOM, 0, TC_NONE, TC_NONE, TC_FLOAT
    FNTAB "__env", I_ENV, 1, TC_STRING, TC_NONE, TC_OPT_STRING
    FNTAB "__read_file", I_READ_FILE, 1, TC_STRING, TC_NONE, TC_OPT_STRING
    FNTAB "__sleep", I_SLEEP, 1, TC_FLOAT, TC_NONE, TC_VOID
    FNTAB "__now", I_NOW, 0, TC_NONE, TC_NONE, TC_FLOAT
    FNTAB "__seed", I_SEED, 1, TC_INT, TC_NONE, TC_VOID
    FNTAB "__list_dir", I_LIST_DIR, 1, TC_STRING, TC_NONE, TC_OPT_STRINGS
    FNTAB "__append_file", I_APPEND_FILE, 2, TC_STRING, TC_STRING, TC_BOOL
    FNTAB "__file_exists", I_FILE_EXISTS, 1, TC_STRING, TC_NONE, TC_BOOL
    FNTAB "__remove_file", I_REMOVE_FILE, 1, TC_STRING, TC_NONE, TC_BOOL
    FNTAB "__write_file", I_WRITE_FILE, 2, TC_STRING, TC_STRING, TC_BOOL
fn_tab_end:
%define FNTAB_COUNT ((fn_tab_end - fn_tab) / 48)
section .text

; NAME_IS "text", label: continue when the name equals the text, else go to label
%macro NAME_IS 2
    mov rdi, V(name)
    LSTR rsi, %1
    call strcmp
    test eax, eax
    jnz %2
%endmacro

; ---------------------------------------------------------------------------
; static CExpr *check_builtin(FnCtx *ctx, const char *name, Expr *call)
;   rdi = ctx, rsi = name, rdx = call. A call of a built-in function: gives the checked call,
;   or NULL when `name` is not a built-in function.
;   Slots: a = the (first) argument, op = the intrinsic, e = the expression being built,
;   ia = arguments of ce_intr, tcode = the types the codes TC_xxx stand for (made in the
;   order of the C table, since making a type is observable)
; ---------------------------------------------------------------------------
FRAME check_builtin
LOCAL ctx
LOCAL name
LOCAL call
LOCAL loc, 16
LOCAL a
LOCAL op
LOCAL e
LOCAL i
LOCAL ent
LOCAL ia, 24
LOCAL tcode, 8*TC_COUNT
check_builtin:
    ENTER 16
    mov V(ctx), rdi
    mov V(name), rsi
    mov V(call), rdx
    COPY_LOC VA(loc), rdx+Expr.loc

    ; ---- print, write
    NAME_IS "print", .try_write
    jmp .print
.try_write:
    NAME_IS "write", .not_print
.print:
    mov rax, V(name)                  ; op = name[0] == 'p' ? I_PRINT : I_WRITE
    mov ecx, I_PRINT
    mov edx, I_WRITE
    cmp byte [rax], 'p'
    cmove edx, ecx
    mov V(op), rdx
    mov rdx, V(call)
    cmp dword [rdx+Expr.nitems], 0
    jne .print_arg
    LSTR rdi, ""                      ; print() writes an empty line
    xor esi, esi
    LOC_RDX VA(loc)
    call ce_str
    INTR V(op), [t_void], VA(loc), 1, rax
    jmp .ret
.print_arg:
    mov rdi, V(call)
    mov esi, 1
    mov rdx, V(name)
    call arity
    test al, al
    jz .error
    mov rax, V(call)
    mov rax, [rax+Expr.items]
    mov rsi, [rax]
    mov rdi, V(ctx)
    xor edx, edx
    call check_expr
    mov V(a), rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret
    cmp rcx, [t_void]
    jne .print_value
    mov rax, V(call)
    mov rax, [rax+Expr.items]
    mov rax, [rax]
    ERR_AT rax+Expr.loc, "this gives no value, so there is nothing to print"
    jmp .error
.print_value:
    COERCE_UNKNOWN
    mov rdi, V(ctx)
    mov rsi, V(a)
    LOC_RDX VA(loc)
    call show_expr
    INTR V(op), [t_void], VA(loc), 1, rax
    jmp .ret

    ; ---- len
.not_print:
    NAME_IS "len", .not_len
    mov rdi, V(call)
    mov esi, 1
    mov rdx, V(name)
    call arity
    test al, al
    jz .error
    mov rax, V(call)
    mov rax, [rax+Expr.items]
    mov rsi, [rax]
    mov rdi, V(ctx)
    xor edx, edx
    call check_expr
    mov V(a), rax
    mov rcx, [rax+CExpr.type]
    mov edx, [rcx+Type.kind]
    cmp edx, TY_ERROR
    je .ret
    cmp edx, TY_EMPTY_LIST            ; len([]) and len({}) are 0
    je .len_zero
    cmp edx, TY_EMPTY_BRACES
    je .len_zero
    cmp edx, TY_PY
    jne .len_builtin
    INTR I_PY_LEN, [t_int], VA(loc), 1, V(a)
    jmp .ret
.len_zero:
    xor edi, edi
    mov rsi, [t_int]
    LOC_RDX VA(loc)
    call ce_int
    jmp .ret
.len_builtin:
%if TY_SET - TY_STRING != 3
%error "check_builtin: string, list, map and set must be consecutive"
%endif
    lea eax, [rdx-TY_STRING]          ; a list, string, map, set or range can be measured
    cmp eax, 3
    jbe .len_ok
    cmp edx, TY_RANGE
    je .len_ok
    mov rdi, rcx
    call type_str
    mov rcx, rax
    mov rax, V(call)
    mov rax, [rax+Expr.items]
    mov rax, [rax]
    ERR_AT rax+Expr.loc, "`len` needs a list, string, map, set or range, but this is `%s`"
    jmp .error
.len_ok:
    INTR I_LEN, [t_int], VA(loc), 1, V(a)
    jmp .ret

    ; ---- abs
.not_len:
    NAME_IS "abs", .not_abs
    mov rdi, V(call)
    mov esi, 1
    mov rdx, V(name)
    call arity
    test al, al
    jz .error
    mov rax, V(call)
    mov rax, [rax+Expr.items]
    mov rsi, [rax]
    mov rdi, V(ctx)
    xor edx, edx
    call check_expr
    mov V(a), rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret
    mov rdi, rcx
    call type_is_number
    test al, al
    jnz .abs_ok
    mov rax, V(a)
    mov rdi, [rax+CExpr.type]
    call type_str
    mov rcx, rax
    mov rax, V(call)
    mov rax, [rax+Expr.items]
    mov rax, [rax]
    ERR_AT rax+Expr.loc, "`abs` needs a number, but this is `%s`"
    jmp .error
.abs_ok:
    mov rax, V(a)
    mov rax, [rax+CExpr.type]
    mov V(e), rax
    INTR I_ABS, V(e), VA(loc), 1, V(a)
    jmp .ret

    ; ---- parse_int, parse_float
.not_abs:
    NAME_IS "parse_int", .try_parse_float
    mov dword V(op), I_PARSE_INT
    jmp .parse
.try_parse_float:
    NAME_IS "parse_float", .not_parse
    mov dword V(op), I_PARSE_FLOAT
.parse:
    mov rdi, V(call)
    mov esi, 1
    mov rdx, V(name)
    call arity
    test al, al
    jz .error
    mov rax, V(call)
    mov rax, [rax+Expr.items]
    mov rsi, [rax]
    mov rdi, V(ctx)
    mov rdx, [t_string]
    LSTR rcx, "the text to read a number from"
    call check_expr_to
    mov V(a), rax
    mov rax, [t_int]
    cmp dword V(op), I_PARSE_INT
    je .parse_type
    mov rax, [t_float]
.parse_type:
    mov rdi, rax
    call type_opt
    mov V(e), rax
    INTR V(op), V(e), VA(loc), 1, V(a)
    jmp .ret

    ; ---- read_line
.not_parse:
    NAME_IS "read_line", .not_read_line
    mov rdi, V(call)
    xor esi, esi
    mov rdx, V(name)
    call arity
    test al, al
    jz .error
    mov rdi, [t_string]
    call type_opt
    mov V(e), rax
    INTR I_READ_LINE, V(e), VA(loc), 0
    jmp .ret

    ; ---- __py_import("module") in a global's starting value
.not_read_line:
    NAME_IS "__py_import", .not_py_import
    mov rcx, V(ctx)
    cmp byte [rcx+FnCtx.in_global_init], 0
    je .not_py_import
    mov rdx, V(call)
    cmp dword [rdx+Expr.nitems], 1
    jne .not_py_import
    mov rax, [rdx+Expr.items]
    mov rax, [rax]
    cmp dword [rax+Expr.kind], E_STR
    jne .not_py_import
    mov V(a), rax
    mov edi, CE_INTR
    mov rsi, [t_py]
    LOC_RDX VA(loc)
    call ce_new
    mov dword [rax+CExpr.op], I_PY_IMPORT
    mov rdx, V(a)
    mov rcx, [rdx+Expr.parts]
    mov rsi, [rcx+StrPart.text]
    mov [rax+CExpr.sval], rsi
    mov esi, [rcx+StrPart.len]
    mov [rax+CExpr.slen], esi
    jmp .ret

    ; ---- __foreign(): the body of a foreign function's wrapper is the call itself
.not_py_import:
    NAME_IS "__foreign", .not_foreign
    mov rcx, V(ctx)
    mov rdx, [rcx+FnCtx.fn]
    test rdx, rdx
    jz .not_foreign
    mov rax, [rdx+Func.decl]
    test rax, rax
    jz .not_foreign
    cmp dword [rax+FuncDecl.foreign], 0
    je .not_foreign
    mov edi, CE_INTR
    mov rsi, [rdx+Func.ret]
    LOC_RDX VA(loc)
    call ce_new
    mov V(e), rax
    mov dword [rax+CExpr.op], I_FOREIGN
    mov rdx, V(ctx)
    mov rdx, [rdx+FnCtx.fn]
    mov [rax+CExpr.fn], rdx
    mov ecx, [rdx+Func.nparams]
    mov [rax+CExpr.nargs], ecx
    lea edi, [rcx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(e)
    mov [rcx+CExpr.args], rax
    mov dword V(i), 0
.foreign_args:                        ; each argument is the wrapper's own parameter
    mov rdx, V(ctx)
    mov rdx, [rdx+FnCtx.fn]
    mov eax, V(i)
    cmp eax, [rdx+Func.nparams]
    jge .foreign_done
    mov rcx, [rdx+Func.params]
    mov rdi, [rcx+rax*8]
    LOC_RSI VA(loc)
    call ce_var
    mov ecx, V(i)
    mov rdx, V(e)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    mov rdx, V(ctx)
    mov rdx, [rdx+FnCtx.fn]
    mov rdx, [rdx+Func.params]
    mov rdx, [rdx+rcx*8]
    mov byte [rdx+CVar.used], 1
    inc dword V(i)
    jmp .foreign_args
.foreign_done:
    mov rax, V(e)
    jmp .ret

    ; ---- from here on: names with two leading underscores in a library module
.not_foreign:
    mov rcx, V(ctx)
    mov rcx, [rcx+FnCtx.mod]
    cmp byte [rcx+Module.is_lib], 0
    je .none
    mov rax, V(name)
    cmp byte [rax], '_'
    jne .none
    cmp byte [rax+1], '_'
    jne .none
    mov qword V(i), 0                 ; the floating-point functions
.cmath:
    mov eax, V(i)
    cmp eax, CMATH_COUNT
    jge .fn_types
    lea rdx, [cmath_tab]
    lea rax, [rax+rax*2]
    lea rax, [rdx+rax*8]
    mov V(ent), rax
    mov rdi, V(name)
    mov rsi, [rax]
    call strcmp
    test eax, eax
    jz .cmath_found
    inc dword V(i)
    jmp .cmath
.cmath_found:
    mov rdi, V(call)
    mov rax, V(ent)
    mov esi, [rax+16]
    mov rdx, V(name)
    call arity
    test al, al
    jz .error
    mov edi, CE_INTR
    mov rsi, [t_float]
    LOC_RDX VA(loc)
    call ce_new
    mov V(e), rax
    mov dword [rax+CExpr.op], I_CMATH
    mov rcx, V(ent)
    mov rdx, [rcx+8]
    mov [rax+CExpr.sval], rdx
    mov rdx, V(call)
    mov ecx, [rdx+Expr.nitems]
    mov [rax+CExpr.nargs], ecx
    lea edi, [rcx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(e)
    mov [rcx+CExpr.args], rax
    mov dword V(i), 0
.cmath_args:
    mov eax, V(i)
    mov rdx, V(call)
    cmp eax, [rdx+Expr.nitems]
    jge .cmath_done
    mov rdx, [rdx+Expr.items]
    mov rsi, [rdx+rax*8]
    mov rdi, V(ctx)
    mov rdx, [t_float]
    LSTR rcx, "the argument"
    call check_expr_to
    mov ecx, V(i)
    mov rdx, V(e)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    inc dword V(i)
    jmp .cmath_args
.cmath_done:
    mov rax, V(e)
    jmp .ret

.fn_types:                            ; the types of the table, made in the C table's order
    lea rax, V(tcode)
    mov qword [rax+8*TC_NONE], 0
    mov rcx, [t_string]
    mov [rax+8*TC_STRING], rcx
    mov rcx, [t_int]
    mov [rax+8*TC_INT], rcx
    mov rcx, [t_char]
    mov [rax+8*TC_CHAR], rcx
    mov rcx, [t_float]
    mov [rax+8*TC_FLOAT], rcx
    mov rcx, [t_void]
    mov [rax+8*TC_VOID], rcx
    mov rcx, [t_bool]
    mov [rax+8*TC_BOOL], rcx
    mov rdi, [t_byte]
    call type_list
    mov [VA(tcode)+8*TC_BYTES], rax
    mov rdi, [t_string]
    call type_list
    mov [VA(tcode)+8*TC_STRINGS], rax
    mov rdi, [t_string]
    call type_opt
    mov [VA(tcode)+8*TC_OPT_STRING], rax
    mov rdi, [VA(tcode)+8*TC_STRINGS]
    call type_opt
    mov [VA(tcode)+8*TC_OPT_STRINGS], rax
    mov dword V(i), 0
.fn_search:
    mov eax, V(i)
    cmp eax, FNTAB_COUNT
    jge .none
    lea rdx, [fn_tab]
    lea rax, [rax+rax*2]
    shl rax, 4
    add rax, rdx
    mov V(ent), rax
    mov rdi, V(name)
    mov rsi, [rax]
    call strcmp
    test eax, eax
    jz .fn_found
    inc dword V(i)
    jmp .fn_search
.fn_found:
    mov rdi, V(call)
    mov rax, V(ent)
    mov esi, [rax+16]
    mov rdx, V(name)
    call arity
    test al, al
    jz .error
    mov rax, V(ent)                   ; e = ce_new(CE_INTR, ret type, loc)
    mov rcx, [rax+40]
    mov rsi, [VA(tcode)+rcx*8]
    mov edi, CE_INTR
    LOC_RDX VA(loc)
    call ce_new
    mov V(e), rax
    mov rcx, V(ent)
    mov edx, [rcx+8]
    mov [rax+CExpr.op], edx
    mov rdx, V(call)
    mov ecx, [rdx+Expr.nitems]
    mov [rax+CExpr.nargs], ecx
    lea edi, [rcx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(e)
    mov [rcx+CExpr.args], rax
    mov rax, V(ent)
    cmp qword [rax+16], 0
    jle .fn_done
    mov rdx, V(call)                  ; args[0] = check_expr_to(ctx, items[0], a0, "the argument")
    mov rdx, [rdx+Expr.items]
    mov rsi, [rdx]
    mov rcx, [rax+24]
    mov rdx, [VA(tcode)+rcx*8]
    mov rdi, V(ctx)
    LSTR rcx, "the argument"
    call check_expr_to
    mov rdx, V(e)
    mov rdx, [rdx+CExpr.args]
    mov [rdx], rax
    mov rax, V(ent)
    cmp qword [rax+16], 1
    jle .fn_done
    mov rdx, V(call)                  ; args[1] likewise
    mov rdx, [rdx+Expr.items]
    mov rsi, [rdx+8]
    mov rcx, [rax+32]
    mov rdx, [VA(tcode)+rcx*8]
    mov rdi, V(ctx)
    LSTR rcx, "the argument"
    call check_expr_to
    mov rdx, V(e)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+8], rax
.fn_done:
    mov rax, V(e)
    jmp .ret
.none:
    xor eax, eax
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; Methods of the built-in types. One entry per method:
;   type kind, name, number of arguments, intrinsic, needs a place that may be written,
;   type of the result (R_xxx), then type (A_xxx) and description of each argument.
; ---------------------------------------------------------------------------
R_VOID      equ 0
R_INT       equ 1
R_BOOL      equ 2
R_ELEM      equ 3                     ; the element type of the receiver
R_OPT_ELEM  equ 4                     ; an optional of it
R_OPT_VAL   equ 5                     ; an optional of the value type of the (map) receiver
A_INT       equ 0
A_ELEM      equ 1
A_STRING    equ 2

%macro METH_ENTRY 10
    section .rodata
%%n: db %2, 0
%%w0: db %9, 0
%%w1: db %10, 0
    section .data
    dq %1, %%n, %3, %4, %5, %6, %7, %8, %%w0, %%w1
%endmacro
%macro METH0 5                        ; type, name, intrinsic, writable, result
    METH_ENTRY %1, %2, 0, %3, %4, %5, 0, 0, "", ""
%endmacro
%macro METH1 7                        ; ..., argument type, description
    METH_ENTRY %1, %2, 1, %3, %4, %5, %6, 0, %7, ""
%endmacro
%macro METH2 9                        ; ..., first argument type and description, second ...
    METH_ENTRY %1, %2, 2, %3, %4, %5, %6, %8, %7, %9
%endmacro
%macro KIND 2
    section .rodata
%%n: db %2, 0
    section .data
    dq %1, %%n
%endmacro

section .data
align 8
meth_tab:
    METH0 TY_ATOMIC, "get", I_ATOMIC_GET, 0, R_INT
    METH1 TY_ATOMIC, "add", I_ATOMIC_ADD, 0, R_INT, A_INT, "the amount to add"
    METH1 TY_ATOMIC, "set", I_ATOMIC_SET, 0, R_VOID, A_INT, "the new value"
    METH0 TY_STREAM, "next", I_STREAM_NEXT, 0, R_OPT_ELEM
    METH1 TY_LIST, "push", I_LIST_PUSH, 1, R_VOID, A_ELEM, "the value to add"
    METH0 TY_LIST, "pop", I_LIST_POP, 1, R_ELEM
    METH2 TY_LIST, "insert", I_LIST_INSERT, 1, R_VOID, A_INT, "the position", A_ELEM, "the value to insert"
    METH1 TY_LIST, "remove_at", I_LIST_REMOVE_AT, 1, R_ELEM, A_INT, "the position"
    METH0 TY_LIST, "clear", I_LIST_CLEAR, 1, R_VOID
    METH1 TY_LIST, "contains", I_LIST_CONTAINS, 0, R_BOOL, A_ELEM, "the value to look for"
    METH1 TY_STRING, "contains", I_STR_CONTAINS, 0, R_BOOL, A_STRING, "the text to look for"
    METH1 TY_MAP, "get", I_MAP_GETOPT, 0, R_OPT_VAL, A_ELEM, "the key"
    METH1 TY_MAP, "remove", I_MAP_REMOVE, 1, R_VOID, A_ELEM, "the key"
    METH0 TY_MAP, "clear", I_MAP_CLEAR, 1, R_VOID
    METH1 TY_MAP, "contains", I_MAP_HAS, 0, R_BOOL, A_ELEM, "the key"
    METH1 TY_SET, "add", I_SET_ADD, 1, R_VOID, A_ELEM, "the value to add"
    METH1 TY_SET, "remove", I_MAP_REMOVE, 1, R_VOID, A_ELEM, "the value to remove"
    METH0 TY_SET, "clear", I_MAP_CLEAR, 1, R_VOID
    METH1 TY_SET, "contains", I_MAP_HAS, 0, R_BOOL, A_ELEM, "the value to look for"
meth_tab_end:
%define METH_COUNT ((meth_tab_end - meth_tab) / 80)
%define METH_tykind 0
%define METH_name   8
%define METH_nargs  16
%define METH_op     24
%define METH_write  32
%define METH_ret    40
%define METH_a0     48
%define METH_a1     56
%define METH_what0  64
%define METH_what1  72

; the name by which the prelude (lib/) knows the methods of each built-in type
align 8
kind_tab:
    KIND TY_ATOMIC, "Atomic"
    KIND TY_STREAM, "stream"
    KIND TY_LIST, "list"
    KIND TY_STRING, "string"
    KIND TY_MAP, "map"
    KIND TY_SET, "set"
    KIND TY_EMPTY_LIST, "list"
kind_tab_end:
%define KIND_COUNT ((kind_tab_end - kind_tab) / 16)
section .text

; ---------------------------------------------------------------------------
; static CExpr *builtin_method(FnCtx *ctx, CExpr *recv, Expr *recv_ast, const char *name,
;                              Expr *call, Type *expected)
;   rdi = ctx, rsi = recv (the checked receiver), rdx = recv_ast, rcx = name, r8 = call,
;   r9 = expected. A call of a method on a value of a built-in type: the intrinsic for
;   those the compiler knows, else the prelude's `list_name`, `string_name`, ... function.
;   Slots: t = the receiver's type, kind = its prelude prefix (or NULL), ent = the entry of
;   meth_tab, ia = arguments of ce_intr, k = argument index, ret = the result type
; ---------------------------------------------------------------------------
FRAME builtin_method
LOCAL ctx
LOCAL recv
LOCAL recv_ast
LOCAL name
LOCAL call
LOCAL expected
LOCAL loc, 16
LOCAL t
LOCAL kind
LOCAL ent
LOCAL k
LOCAL ret
LOCAL pf
LOCAL ia, 24
builtin_method:
    ENTER 32
    mov V(ctx), rdi
    mov V(recv), rsi
    mov V(recv_ast), rdx
    mov V(name), rcx
    mov V(call), r8
    mov V(expected), r9
    COPY_LOC VA(loc), r8+Expr.loc
    mov rax, [rsi+CExpr.type]
    mov V(t), rax
    mov ecx, [rax+Type.kind]
    cmp ecx, TY_PY
    je .py
    cmp ecx, TY_FOREIGN
    je .foreign
    cmp ecx, TY_MUTEX
    je .mutex
    mov qword V(kind), 0              ; the prelude's name for this kind of type
    xor edx, edx
    lea rsi, [kind_tab]
.kind:
    cmp edx, KIND_COUNT
    jge .kind_done
    mov rax, rdx
    shl rax, 4
    cmp [rsi+rax], rcx
    jne .kind_next
    mov rax, [rsi+rax+8]
    mov V(kind), rax
    jmp .kind_done
.kind_next:
    inc edx
    jmp .kind
.kind_done:
    cmp qword V(kind), 0
    je .no_kind
    mov qword V(k), 0                 ; the methods the compiler does itself
.search:
    mov eax, V(k)
    cmp eax, METH_COUNT
    jge .prelude
    imul rax, rax, 80
    lea rdx, [meth_tab]
    add rax, rdx
    mov V(ent), rax
    mov rcx, V(t)
    mov ecx, [rcx+Type.kind]
    cmp [rax+METH_tykind], rcx
    jne .search_next
    mov rdi, V(name)
    mov rsi, [rax+METH_name]
    call strcmp
    test eax, eax
    jz .method
.search_next:
    inc dword V(k)
    jmp .search

.method:
    mov rax, V(ent)
    mov rdi, V(call)
    mov esi, [rax+METH_nargs]
    mov rdx, V(name)
    call arity
    test al, al
    jz .error
    mov rax, V(ent)
    cmp qword [rax+METH_write], 0
    je .arguments
    call .require_writable
    test al, al
    jz .error
.arguments:
    mov rax, V(recv)
    mov V(ia), rax
    mov qword V(k), 0
.arg:
    mov rax, V(ent)
    mov ecx, V(k)
    cmp rcx, [rax+METH_nargs]
    jge .result_type
    mov rdx, [rax+METH_a0+rcx*8]      ; the type of this argument
    mov r8, [rax+METH_what0+rcx*8]
    mov r9, V(t)
    mov rsi, [t_int]
    test rdx, rdx
    jz .arg_type_set
    mov rsi, [r9+Type.elem]
    cmp rdx, A_ELEM
    je .arg_type_set
    mov rsi, [t_string]
.arg_type_set:
    mov rdx, rsi
    mov rcx, r8
    mov rax, V(call)
    mov rax, [rax+Expr.items]
    mov r8d, V(k)
    mov rsi, [rax+r8*8]
    mov rdi, V(ctx)
    call check_expr_to
    mov ecx, V(k)
    mov [VA(ia)+rcx*8+8], rax
    inc dword V(k)
    jmp .arg
.result_type:
    mov rax, V(ent)                   ; the type of the result
    mov rcx, [rax+METH_ret]
    mov rdx, V(t)
    mov rax, [t_void]
    cmp rcx, R_VOID
    je .ret_ready
    mov rax, [t_int]
    cmp rcx, R_INT
    je .ret_ready
    mov rax, [t_bool]
    cmp rcx, R_BOOL
    je .ret_ready
    mov rax, [rdx+Type.elem]
    cmp rcx, R_ELEM
    je .ret_ready
    mov rdi, [rdx+Type.elem]
    cmp rcx, R_OPT_ELEM
    je .make_opt
    mov rdi, [rdx+Type.val]
.make_opt:
    call type_opt
.ret_ready:
    mov V(ret), rax
    mov rax, V(ent)
    mov ecx, [rax+METH_nargs]
    inc ecx
    mov edi, [rax+METH_op]
    mov rsi, V(ret)
    lea rdx, [VA(loc)]
    lea r8, V(ia)
    call intr_v
    jmp .ret

.py:                                  ; a Python value: the attribute, called by the Python rules
    mov rdi, V(recv)
    mov rsi, V(name)
    LOC_RDX VA(loc)
    call py_attr
    mov rsi, rax
    mov rdi, V(ctx)
    mov rdx, V(call)
    call py_call
    jmp .ret

.foreign:                             ; a method that the import declares as `Type.name`
    mov rax, V(t)
    mov rax, [rax+Type.decl]
    mov rsi, [rax+TypeDecl.name]
    mov rdx, V(name)
    LSTR rdi, "%s.%s"
    xor eax, eax
    call xfmt
    mov rdi, rax
    call intern
    mov rsi, rax
    mov rax, V(t)
    mov rax, [rax+Type.decl]
    mov rdi, [rax+TypeDecl.module]
    call mod_lookup_own
    test rax, rax
    jz .foreign_missing
    cmp dword [rax+Sym.kind], SYM_FUNC
    jne .foreign_missing
    mov rsi, [rax+Sym.func]
    jmp .call_function
.foreign_missing:
    mov rdi, V(t)
    call type_str
    mov r8, rax
    mov rcx, V(name)
    ERR_AT VA(loc), "the import declares no method `%s` for `%s`"
    jmp .items_error
.mutex:
    ERR_AT VA(loc), "a `Mutex` is used through `lock (m) as name { ... }`"
    jmp .items_error

.prelude:                             ; the library's `list_push`, `map_keys`, ... functions
    mov rsi, V(kind)
    mov rdx, V(name)
    LSTR rdi, "%s_%s"
    xor eax, eax
    call xfmt
    mov rdi, rax
    call prelude_func
    mov V(pf), rax
    test rax, rax
    jz .no_method
    cmp dword [rax+FuncDecl.nparams], 1
    jl .no_method
    mov rcx, [rax+FuncDecl.params]
    cmp byte [rcx+Param.is_ref], 0
    je .prelude_call
    call .require_writable
    test al, al
    jz .error
.prelude_call:
    mov rsi, V(pf)
.call_function:                       ; call_function(ctx, rsi, NULL, recv, recv_ast, false, call, expected, NULL, 0)
    mov rax, V(call)
    mov [rsp], rax
    mov rax, V(expected)
    mov [rsp+8], rax
    mov qword [rsp+16], 0
    mov qword [rsp+24], 0
    mov rdi, V(ctx)
    xor edx, edx
    mov rcx, V(recv)
    mov r8, V(recv_ast)
    xor r9d, r9d
    call call_function
    jmp .ret
.no_method:
    mov rdi, V(name)                  ; the closest method of this kind of value, or `len(...)`
    call near_start
    mov rdi, V(kind)
    call near_builtin_methods
    mov rdi, V(t)
    mov rsi, V(name)
    call member_help
    mov V(pf), rax                    ; (pf is not needed any more: the slot keeps the help over type_str)
    mov rdi, V(t)
    call type_str
    mov rcx, rax
    mov r8, V(name)
    mov r9, V(pf)
    ERR_AT VA(loc), "`%s` has no method named `%s`%s"
    jmp .items_error

.no_kind:
    mov rax, V(t)
    mov rdi, rax
    call type_str
    mov rcx, rax
    mov rax, V(t)
    cmp dword [rax+Type.kind], TY_OPT
    je .optional
    mov r8, V(name)
    ERR_AT VA(loc), "`%s` has no method named `%s`"
    jmp .items_error
.optional:
    mov r8, V(name)
    ERR_AT VA(loc), "this `%s` may be `none`, so `%s` cannot be called on it yet", 10, "help: test it against `none` first, as in `if (x != none) { ... }`"
.items_error:
    mov rdi, V(ctx)
    mov rsi, V(call)
    call check_call_items
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; al = require_writable(ctx, recv, recv_ast->loc, xfmt("call `%s` on", name), false)
; (entered with `call`: rsp is 8 off, so room is made before calling anything)
.require_writable:
    sub rsp, 8
    mov rsi, V(name)
    LSTR rdi, "call `%s` on"
    xor eax, eax
    call xfmt
    mov r8, rax
    mov rdi, V(ctx)
    mov rsi, V(recv)
    mov rax, V(recv_ast)
    LOC_RDX rax+Expr.loc
    xor r9d, r9d
    call require_writable
    add rsp, 8
    ret

; ---------------------------------------------------------------------------
; static CExpr *construct_case(FnCtx *ctx, const char *name, const char *qual,
;                              TypeExpr **qtargs, int nqtargs, Expr **args, int nargs,
;                              bool has_parens, Type *expected, Loc loc)
;   rdi = ctx, rsi = name, rdx = qual, rcx = qtargs, r8d = nqtargs, r9 = args; nargs,
;   has_parens, expected and loc (two slots) on the stack.
;   The creation of a value of an enum: `Case`, `Case(args)`, `Enum.Case(args)`. Works out
;   the enum's type arguments when it is generic.
;   Slots: ed/idx = the enum's declaration and the case's number (found by find_case),
;   cd = the case's declaration, pre = arguments checked while inferring, T = the enum
;   type, ti = its members, c = the result, templ/tps/ptypes/bound = for the inference
; ---------------------------------------------------------------------------
FRAME construct_case
LOCAL ctx
LOCAL name
LOCAL qual
LOCAL qtargs
LOCAL nqtargs
LOCAL args
ARGSTK nargs, 0
ARGSTK has_parens, 1
ARGSTK expected, 2
ARGSTK loc, 3
LOCAL ed
LOCAL idx
LOCAL cd
LOCAL pre
LOCAL T
LOCAL ti
LOCAL c
LOCAL i
LOCAL exp
LOCAL templ
LOCAL tps
LOCAL ptypes
LOCAL bound, 256
LOCAL what
construct_case:
    ENTER 96
    mov V(ctx), rdi
    mov V(name), rsi
    mov V(qual), rdx
    mov V(qtargs), rcx
    mov V(nqtargs), r8
    mov V(args), r9
    mov rdi, [rdi+FnCtx.mod]          ; find_case(ctx->mod, name, qual, expected, &ed, &idx, loc, false)
    mov rdx, V(qual)
    mov rcx, V(expected)
    lea r8, V(ed)
    lea r9, V(idx)
    mov rax, [VA(loc)]
    mov [rsp], rax
    mov eax, [VA(loc)+8]
    mov [rsp+8], rax
    mov qword [rsp+16], 0
    call find_case
    test al, al
    jnz .found
    mov rdi, V(ctx)
    mov rsi, V(args)
    mov edx, V(nargs)
    call check_items
    jmp .error
.found:
    mov rax, V(ed)                    ; cd = &ed->cases[idx]
    mov rax, [rax+TypeDecl.cases]
    mov ecx, V(idx)
    imul rcx, rcx, CaseDecl_size
    add rax, rcx
    mov V(cd), rax
    mov rcx, V(name)
    mov r8, rcx
    cmp byte V(has_parens), 0
    jne .has_parens
    cmp dword [rax+CaseDecl.nfields], 0
    je .shape_ok
    ERR_AT VA(loc), "the case `%s` carries data", 10, "help: write `%s(...)` with its values"
    jmp .error
.has_parens:
    cmp dword [rax+CaseDecl.nfields], 0
    jne .shape_ok
    ERR_AT VA(loc), "the case `%s` carries no data", 10, "help: write it without parentheses"
    jmp .error
.shape_ok:
    mov rax, V(cd)
    mov ecx, V(nargs)
    cmp ecx, [rax+CaseDecl.nfields]
    je .count_ok
    mov r10d, ecx                     ; "the case `%s` carries %d value%s, but %d %s given"
    SEL_WAS r11, r10d, rdx
    mov [rsp], r10
    mov [rsp+8], r11
    mov r8d, [rax+CaseDecl.nfields]
    SEL_S r9, r8d, rdx
    mov rcx, V(name)
    ERR_AT VA(loc), "the case `%s` carries %d value%s, but %d %s given"
    mov rdi, V(ctx)
    mov rsi, V(args)
    mov edx, V(nargs)
    call check_items
    jmp .error
.count_ok:
    mov edi, V(nargs)
    inc edi
    shl rdi, 3
    call xalloc
    mov V(pre), rax
    mov rsi, V(ed)
    cmp dword [rsi+TypeDecl.ntparams], 0
    jne .generic
    mov rdi, rsi                      ; T = type_nominal(ed, NULL, 0)
    xor esi, esi
    xor edx, edx
    call type_nominal
    mov V(T), rax
    jmp .have_T
.generic:
    mov rax, V(expected)              ; exp = expected, without its `?`
    test rax, rax
    jz .exp_set
    cmp dword [rax+Type.kind], TY_OPT
    jne .exp_set
    mov rax, [rax+Type.elem]
.exp_set:
    mov V(exp), rax
    cmp dword V(nqtargs), 0
    je .infer
    mov rsi, V(ed)                    ; type arguments written out
    mov eax, V(nqtargs)
    cmp eax, [rsi+TypeDecl.ntparams]
    je .written_ok
    mov r8d, [rsi+TypeDecl.ntparams]  ; "`%s` takes %d type argument%s"
    SEL_S r9, r8d, rax
    mov rcx, [rsi+TypeDecl.name]
    ERR_AT VA(loc), "`%s` takes %d type argument%s"
    jmp .error
.written_ok:
    mov dword V(i), 0
.written:
    mov eax, V(i)
    cmp eax, V(nqtargs)
    jge .written_done
    cmp eax, 32
    jge .written_done
    mov rcx, V(ctx)
    mov rdi, [rcx+FnCtx.mod]
    mov rsi, [rcx+FnCtx.tbinds]
    mov rdx, V(qtargs)
    mov rdx, [rdx+rax*8]
    call resolve_type
    mov ecx, V(i)
    mov [VA(bound)+rcx*8], rax
    cmp dword [rax+Type.kind], TY_ERROR
    je .error
    inc dword V(i)
    jmp .written
.written_done:
    mov rdi, V(ed)
    lea rsi, V(bound)
    mov edx, V(nqtargs)
    call type_nominal
    mov V(T), rax
    jmp .have_T
.infer:
    mov rax, V(exp)                   ; a context that already names this enum
    test rax, rax
    jz .template
    cmp dword [rax+Type.kind], TY_ENUM
    jne .template
    mov rcx, V(ed)
    cmp [rax+Type.decl], rcx
    jne .template
    mov rdi, rax
    call type_has_param
    test al, al
    jnz .template
    mov rax, V(exp)
    mov V(T), rax
    jmp .have_T
.template:
    mov rdi, V(ed)                    ; templ = nominal_template(ed, &tps)
    lea rsi, V(tps)
    call nominal_template
    mov V(templ), rax
    mov rdi, rax
    call type_info
    mov V(ti), rax
    mov edi, V(nargs)
    inc edi
    shl rdi, 3
    call xalloc
    mov V(ptypes), rax
    mov dword V(i), 0                 ; ptypes[i] = the template's case field i
.ptypes:
    mov eax, V(i)
    cmp eax, V(nargs)
    jge .ptypes_done
    mov rdx, V(ti)
    mov rdx, [rdx+TypeInfo.cases]
    mov ecx, V(idx)
    imul rcx, rcx, Case_size
    mov rdx, [rdx+rcx+Case.fields]
    imul rax, rax, Field_size
    mov rdx, [rdx+rax+Field.type]
    mov ecx, V(i)
    mov rax, V(ptypes)
    mov [rax+rcx*8], rdx
    inc dword V(i)
    jmp .ptypes
.ptypes_done:
    mov rsi, V(ed)                    ; infer_generic(ctx, tps, ed->tparams, ed->ntparams, ed->module, ptypes,
    mov qword [rsp], 0                ;   NULL, args, pre, nargs, NULL, 0, templ, exp, bound, loc, name)
    mov rax, V(args)
    mov [rsp+8], rax
    mov rax, V(pre)
    mov [rsp+16], rax
    mov eax, V(nargs)
    mov [rsp+24], rax
    mov qword [rsp+32], 0
    mov qword [rsp+40], 0
    mov rax, V(templ)
    mov [rsp+48], rax
    mov rax, V(exp)
    mov [rsp+56], rax
    lea rax, V(bound)
    mov [rsp+64], rax
    mov rax, [VA(loc)]
    mov [rsp+72], rax
    mov eax, [VA(loc)+8]
    mov [rsp+80], rax
    mov rax, V(name)
    mov [rsp+88], rax
    mov rdi, V(ctx)
    mov rdx, [rsi+TypeDecl.tparams]
    mov ecx, [rsi+TypeDecl.ntparams]
    mov r8, [rsi+TypeDecl.module]
    mov rsi, V(tps)
    mov r9, V(ptypes)
    call infer_generic
    test al, al
    jnz .inferred
    mov dword V(i), 0
.look:
    mov eax, V(i)
    cmp eax, V(nargs)
    jge .error
    mov rdx, V(pre)
    cmp qword [rdx+rax*8], 0
    jne .look_next
    mov rdx, V(args)
    mov rsi, [rdx+rax*8]
    mov rdi, V(ctx)
    xor edx, edx
    call check_expr
.look_next:
    inc dword V(i)
    jmp .look
.inferred:
    mov rsi, V(ed)
    mov rdi, rsi
    lea rsi, V(bound)
    mov rdx, V(ed)
    mov edx, [rdx+TypeDecl.ntparams]
    call type_nominal
    mov V(T), rax
.have_T:
    mov rdi, V(T)
    call type_info
    mov V(ti), rax
    mov edi, CE_ENUM
    mov rsi, V(T)
    LOC_RDX VA(loc)
    call ce_new
    mov V(c), rax
    mov ecx, V(idx)
    mov [rax+CExpr.index], ecx
    mov ecx, V(nargs)
    mov [rax+CExpr.nargs], ecx
    lea edi, [rcx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.args], rax
    mov dword V(i), 0
.fields:
    mov eax, V(i)
    cmp eax, V(nargs)
    jge .done
    mov rdx, V(cd)                    ; what = xfmt("`%s` of `%s`", cd->fields[i].name, name)
    mov rdx, [rdx+CaseDecl.fields]
    imul rax, rax, FieldDecl_size
    mov rsi, [rdx+rax+FieldDecl.name]
    mov rdx, V(name)
    LSTR rdi, "`%s` of `%s`"
    xor eax, eax
    call xfmt
    mov V(what), rax
    mov rdx, V(ti)                    ; ft = ti->cases[idx].fields[i].type
    mov rdx, [rdx+TypeInfo.cases]
    mov ecx, V(idx)
    imul rcx, rcx, Case_size
    mov rdx, [rdx+rcx+Case.fields]
    mov eax, V(i)
    imul rcx, rax, Field_size
    mov rdx, [rdx+rcx+Field.type]
    mov r10, V(args)
    mov r10, [r10+rax*8]              ; args[i]
    mov r11, V(pre)
    mov r11, [r11+rax*8]              ; pre[i]
    mov rdi, V(ctx)
    test r11, r11
    jz .unchecked
    mov rsi, r11
    LOC_RCX r10+Expr.loc
    mov r9, V(what)
    call coerce
    jmp .stored
.unchecked:
    mov rsi, r10
    mov rcx, V(what)
    call check_expr_to
.stored:
    mov ecx, V(i)
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .error
    inc dword V(i)
    jmp .fields
.done:
    mov rax, V(c)
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; CExpr *check_typename(FnCtx *ctx, Expr *e, Type *expected)     rdi, rsi, rdx
;   A name that starts with a capital letter used as a value: a case without data
;   (`Red`, `Color.Red`, `m.Color.Red`); everything else is told what to write instead.
;   Slots: name/qual/qt/nqt = the case's name, the qualifier and its type arguments,
;   s = the symbol of the name, ed/idx = results of find_case (not used)
; ---------------------------------------------------------------------------
FRAME check_typename
LOCAL ctx
LOCAL e
LOCAL expected
LOCAL loc, 16
LOCAL name
LOCAL qual
LOCAL qt
LOCAL nqt
LOCAL s
LOCAL ed
LOCAL idx
check_typename:
    ENTER 96
    mov V(ctx), rdi
    mov V(e), rsi
    mov V(expected), rdx
    COPY_LOC VA(loc), rsi+Expr.loc
    mov rax, [rsi+Expr.name]
    mov V(name), rax
    mov qword V(qual), 0
    mov qword V(qt), 0
    mov qword V(nqt), 0
    cmp dword [rsi+Expr.kind], E_FIELD
    jne .plain
    mov rax, [rsi+Expr.a]             ; Enum.Case or module.Case
    cmp dword [rax+Expr.kind], E_TYPENAME
    jne .base_not_type
    mov rcx, [rax+Expr.name]
    mov V(qual), rcx
    mov rcx, [rax+Expr.targs]
    mov V(qt), rcx
    mov ecx, [rax+Expr.ntargs]
    mov V(nqt), rcx
    jmp .construct
.base_not_type:
    cmp dword [rax+Expr.kind], E_IDENT
    jne .not_after_dot
    mov rcx, [rax+Expr.name]
    mov V(qual), rcx
    jmp .construct
.not_after_dot:
    mov rcx, V(name)
    ERR_AT VA(loc), "`%s` is not something that can follow `.` here"
    jmp .error
.plain:
    mov rdi, V(ctx)
    mov rdi, [rdi+FnCtx.mod]
    mov rsi, V(name)
    call mod_lookup
    mov V(s), rax
    test rax, rax
    jz .construct
    cmp dword [rax+Sym.kind], SYM_TYPE
    jne .construct
    mov rcx, [rax+Sym.type]
    cmp dword [rcx+TypeDecl.kind], D_ENUM
    je .enum_symbol
    call .find_quiet                  ; a struct, class or interface name is not a value ...
    test al, al
    jnz .construct                    ; ... unless some enum has a case of that name
    mov rax, V(s)
    mov rax, [rax+Sym.type]
    mov edx, [rax+TypeDecl.kind]
    mov rcx, V(name)
    mov r8, rcx
    mov r9, rcx
    cmp edx, D_STRUCT
    jne .not_struct
    ERR_AT VA(loc), "`%s` is a type, not a value", 10, "help: create one with `%s{...}`"
    jmp .error
.not_struct:
    cmp edx, D_CLASS
    jne .interface
    ERR_AT VA(loc), "`%s` is a type, not a value", 10, "help: create one with `%s{...}` or `%s(...)`"
    jmp .error
.interface:
    ERR_AT VA(loc), "`%s` is an interface, not a value"
    jmp .error
.enum_symbol:
    call .find_quiet
    test al, al
    jnz .construct
    mov rax, V(s)                     ; an enum's own name: name one of its cases
    mov rax, [rax+Sym.type]
    mov rax, [rax+TypeDecl.cases]
    mov r9, [rax+CaseDecl.name]
    mov rcx, V(name)
    mov r8, rcx
    ERR_AT VA(loc), "`%s` is an enum, not a value", 10, "help: name one of its cases, as in `%s.%s`"
    jmp .error
.construct:
                                      ; construct_case(ctx, name, qual, qt, nqt, NULL, 0, false, expected, loc)
    mov qword [rsp], 0
    mov qword [rsp+8], 0
    mov rax, V(expected)
    mov [rsp+16], rax
    mov rax, [VA(loc)]
    mov [rsp+24], rax
    mov eax, [VA(loc)+8]
    mov [rsp+32], rax
    mov rdi, V(ctx)
    mov rsi, V(name)
    mov rdx, V(qual)
    mov rcx, V(qt)
    mov r8d, V(nqt)
    xor r9d, r9d
    call construct_case
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; al = find_case(ctx->mod, name, NULL, expected, &ed, &idx, loc, true)
; (entered with `call`: rsp is 8 off, so room is made first)
.find_quiet:
    sub rsp, 40
    mov rdi, V(ctx)
    mov rdi, [rdi+FnCtx.mod]
    mov rsi, V(name)
    xor edx, edx
    mov rcx, V(expected)
    lea r8, V(ed)
    lea r9, V(idx)
    mov rax, [VA(loc)]
    mov [rsp], rax
    mov eax, [VA(loc)+8]
    mov [rsp+8], rax
    mov qword [rsp+16], 1
    call find_case
    add rsp, 40
    ret

; ---------------------------------------------------------------------------
; static bool class_needs_ctor(Type *t, Type **which)       rdi = t, rsi = which
;   Does the class or one of its ancestors declare a constructor? *which is the nearest.
; ---------------------------------------------------------------------------
class_needs_ctor:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    mov rbx, rdi
    mov r12, rsi
.loop:
    test rbx, rbx
    jz .no
    mov rax, [rbx+Type.decl]
    cmp dword [rax+TypeDecl.nctors], 0
    jg .yes
    mov rdi, rbx
    call type_info
    mov rbx, [rax+TypeInfo.parent]
    jmp .loop
.yes:
    mov [r12], rbx
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    pop r12
    pop rbx
    pop rbp
    ret

; ---------------------------------------------------------------------------
; CExpr *check_struct_lit(FnCtx *ctx, Expr *e, Type *expected)     rdi, rsi, rdx
;   `Name{field: value, ...}`: a struct or a class made by naming its fields. A generic
;   type gets its arguments from the values or from the expected type.
;   Slots: te = the written type, s = its symbol, d = its declaration, n = number of
;   values, pre = values checked while inferring, T = the type made, ti = its members,
;   c = the result, where[i] = the field value i goes to (-1: none), in_order/bad/last =
;   bookkeeping of the loop over the values, missing = names of the fields without value,
;   sv = temporaries made to keep the written order of evaluation, misnamed = a field name
;   that does not exist was written, help = the "did you mean" line of a message
; ---------------------------------------------------------------------------
FRAME check_struct_lit
LOCAL ctx
LOCAL e
LOCAL expected
LOCAL loc, 16
LOCAL te
LOCAL s
LOCAL d
LOCAL n
LOCAL pre
LOCAL T
LOCAL exp
LOCAL templ
LOCAL tps
LOCAL ptypes
LOCAL bound, 256
LOCAL ti
LOCAL ctor_class
LOCAL c
LOCAL where
LOCAL in_order
LOCAL bad
LOCAL last
LOCAL i
LOCAL idx
LOCAL f
LOCAL what
LOCAL missing, 24
LOCAL sv, 16
LOCAL v
LOCAL tmp
LOCAL misnamed
LOCAL help
check_struct_lit:
    ENTER 96
    mov V(ctx), rdi
    mov V(e), rsi
    mov V(expected), rdx
    COPY_LOC VA(loc), rsi+Expr.loc
    mov rax, [rsi+Expr.texpr]
    mov V(te), rax
    cmp qword [rax+TypeExpr.qual], 0
    je .unqualified
    mov rdi, V(ctx)                   ; `mod.Name{...}`: the module must be imported ...
    mov rdi, [rdi+FnCtx.mod]
    mov rsi, [rax+TypeExpr.qual]
    call mod_lookup
    test rax, rax
    jz .not_module
    cmp dword [rax+Sym.kind], SYM_MODULE
    je .is_module
.not_module:
    mov rax, V(te)
    mov rcx, [rax+TypeExpr.qual]
    ERR_AT VA(loc), "`%s` is not an imported module"
    jmp .error
.is_module:
    mov rdi, [rax+Sym.module]         ; ... and the name must be public in it
    mov rax, V(te)
    mov rsi, [rax+TypeExpr.name]
    call mod_lookup_own
    test rax, rax
    jz .have_s
    cmp byte [rax+Sym.imported], 0
    jne .hidden
    cmp byte [rax+Sym.is_private], 0
    je .have_s
.hidden:
    xor eax, eax
    jmp .have_s
.unqualified:
    mov rdx, [rax+TypeExpr.name]
    mov rcx, V(ctx)
    mov rcx, [rcx+FnCtx.tbinds]
.binds:                               ; a type placeholder cannot be created
    test rcx, rcx
    jz .lookup
    cmp [rcx+TBind.name], rdx
    je .placeholder
    mov rcx, [rcx+TBind.next]
    jmp .binds
.placeholder:
    mov rcx, rdx
    ERR_AT VA(loc), "cannot create a value of the type placeholder `%s`"
    jmp .error
.lookup:
    mov rdi, V(ctx)
    mov rdi, [rdi+FnCtx.mod]
    mov rsi, rdx
    call mod_lookup
.have_s:
    mov V(s), rax
    test rax, rax
    jz .no_type
    cmp dword [rax+Sym.kind], SYM_TYPE
    je .is_type
.no_type:
    mov rax, V(te)
    mov rdi, [rax+TypeExpr.name]
    call near_start
    mov rdi, V(ctx)                   ; near_syms(ctx->mod, 2, false): the types
    mov rdi, [rdi+FnCtx.mod]
    mov esi, 2
    xor edx, edx
    call near_syms
    call near_help
    mov r8, rax
    mov rax, V(te)
    mov rcx, [rax+TypeExpr.name]
    ERR_AT VA(loc), "there is no type named `%s`%s"
    jmp .error
.is_type:
    mov rax, [rax+Sym.type]
    mov V(d), rax
    mov edx, [rax+TypeDecl.kind]
    cmp edx, D_STRUCT
    je .kind_ok
    cmp edx, D_CLASS
    je .kind_ok
    mov rcx, [rax+TypeDecl.name]      ; "`%s{...}` creates a struct or class, but `%s` is %s"
    mov r8, rcx
    LSTR r9, "an interface"
    LSTR rsi, "an enum"
    cmp edx, D_ENUM
    cmove r9, rsi
    ERR_AT VA(loc), "`%s{...}` creates a struct or class, but `%s` is %s"
    jmp .error
.kind_ok:
    mov rax, V(e)
    mov eax, [rax+Expr.nitems]
    mov V(n), rax
    lea edi, [rax+1]
    shl rdi, 3
    call xalloc
    mov V(pre), rax
    mov rsi, V(d)
    cmp dword [rsi+TypeDecl.ntparams], 0
    je .written_type
    mov rax, V(te)
    cmp dword [rax+TypeExpr.nargs], 0
    jne .written_type

    ; ---- a generic type without written arguments
    mov rax, V(expected)
    test rax, rax
    jz .exp_set
    cmp dword [rax+Type.kind], TY_OPT
    jne .exp_set
    mov rax, [rax+Type.elem]
.exp_set:
    mov V(exp), rax
    test rax, rax
    jz .template
    mov rcx, V(d)
    cmp [rax+Type.decl], rcx
    jne .template
    mov rdi, rax
    call type_has_param
    test al, al
    jnz .template
    mov rax, V(exp)
    mov V(T), rax
    jmp .have_T
.template:
    mov rdi, V(d)
    lea rsi, V(tps)
    call nominal_template
    mov V(templ), rax
    mov edi, V(n)
    inc edi
    shl rdi, 3
    call xalloc
    mov V(ptypes), rax
    mov dword V(i), 0                 ; ptypes[i] = the type of the template's field of that name
.ptypes:
    mov eax, V(i)
    cmp eax, V(n)
    jge .ptypes_done
    mov rdx, V(e)
    mov rdx, [rdx+Expr.names]
    mov rsi, [rdx+rax*8]
    mov rdi, V(templ)
    xor edx, edx
    call find_field
    test rax, rax
    jz .field_unknown
    mov rax, [rax+Field.type]
    jmp .ptype_set
.field_unknown:
    mov rax, [t_error]
.ptype_set:
    mov ecx, V(i)
    mov rdx, V(ptypes)
    mov [rdx+rcx*8], rax
    inc dword V(i)
    jmp .ptypes
.ptypes_done:
    mov rsi, V(d)                     ; infer_generic(ctx, tps, d->tparams, d->ntparams, d->module, ptypes,
    mov qword [rsp], 0                ;   NULL, e->vals, pre, n, NULL, 0, templ, exp, bound, loc, d->name)
    mov rax, V(e)
    mov rax, [rax+Expr.vals]
    mov [rsp+8], rax
    mov rax, V(pre)
    mov [rsp+16], rax
    mov eax, V(n)
    mov [rsp+24], rax
    mov qword [rsp+32], 0
    mov qword [rsp+40], 0
    mov rax, V(templ)
    mov [rsp+48], rax
    mov rax, V(exp)
    mov [rsp+56], rax
    lea rax, V(bound)
    mov [rsp+64], rax
    mov rax, [VA(loc)]
    mov [rsp+72], rax
    mov eax, [VA(loc)+8]
    mov [rsp+80], rax
    mov rax, [rsi+TypeDecl.name]
    mov [rsp+88], rax
    mov rdi, V(ctx)
    mov rdx, [rsi+TypeDecl.tparams]
    mov ecx, [rsi+TypeDecl.ntparams]
    mov r8, [rsi+TypeDecl.module]
    mov rsi, V(tps)
    mov r9, V(ptypes)
    call infer_generic
    test al, al
    jnz .inferred
    call .look_unchecked
    jmp .error
.inferred:
    mov rdi, V(d)
    lea rsi, V(bound)
    mov edx, [rdi+TypeDecl.ntparams]
    call type_nominal
    mov V(T), rax
    jmp .have_T
.written_type:
    mov rax, V(ctx)
    mov rdi, [rax+FnCtx.mod]
    mov rsi, [rax+FnCtx.tbinds]
    mov rdx, V(te)
    call resolve_type
    mov V(T), rax
    cmp dword [rax+Type.kind], TY_ERROR
    je .error

    ; ---- the type is known
.have_T:
    mov rdi, V(T)
    call type_info
    mov V(ti), rax
    mov rax, V(T)
    cmp dword [rax+Type.kind], TY_CLASS
    jne .no_ctor
    mov rdi, rax
    lea rsi, V(ctor_class)
    call class_needs_ctor
    test al, al
    jz .no_ctor
    mov rax, V(ctor_class)
    mov rcx, V(d)
    mov rcx, [rcx+TypeDecl.name]
    cmp rax, V(T)
    jne .parent_ctor
    mov r8, rcx
    ERR_AT VA(loc), "`%s` has a constructor, so it cannot be created by naming its fields", 10, "help: create it with `%s(...)`"
    jmp .ctor_error
.parent_ctor:
    mov rdi, rax
    call type_str
    mov r8, rax
    mov rcx, V(d)
    mov rcx, [rcx+TypeDecl.name]
    mov r9, rcx
    ERR_AT VA(loc), "`%s` cannot be created by naming its fields, because its parent `%s` has a constructor; give `%s` a constructor"
.ctor_error:
    call .look_unchecked
    jmp .error
.no_ctor:
    mov rax, V(T)                     ; c = ce_new(T is a struct ? CE_STRUCT : CE_NEW, T, loc)
    mov edi, CE_NEW
    mov ecx, CE_STRUCT
    cmp dword [rax+Type.kind], TY_STRUCT
    cmove edi, ecx
    mov rsi, rax
    LOC_RDX VA(loc)
    call ce_new
    mov V(c), rax
    mov rcx, V(ti)
    mov edx, [rcx+TypeInfo.nfields]
    mov [rax+CExpr.nargs], edx
    lea edi, [rdx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.args], rax
    mov edi, V(n)
    inc edi
    shl rdi, 2
    call xalloc
    mov V(where), rax
    mov dword V(in_order), 1
    mov dword V(bad), 0
    mov dword V(misnamed), 0
    mov dword V(last), -1
    mov dword V(i), 0
.values:
    mov eax, V(i)
    cmp eax, V(n)
    jge .values_done
    mov rdx, V(e)                     ; f = find_field(T, e->names[i], &idx)
    mov rdx, [rdx+Expr.names]
    mov rsi, [rdx+rax*8]
    mov rdi, V(T)
    lea rdx, V(idx)
    call find_field
    mov V(f), rax
    test rax, rax
    jnz .field_found
    mov eax, V(i)                     ; the closest field name
    mov rdx, V(e)
    mov rdx, [rdx+Expr.names]
    mov rdi, [rdx+rax*8]
    call near_start
    mov rdi, V(T)
    mov esi, 1
    call near_members
    call near_help
    mov V(help), rax
    mov rdi, V(T)                     ; "`%s` has no field named `%s`%s"
    call type_str
    mov rcx, rax
    mov eax, V(i)
    mov rdx, V(e)
    mov rdx, [rdx+Expr.names]
    mov r8, [rdx+rax*8]
    mov r9, V(help)
    call .value_loc
    ERR_AT rax+Expr.loc, "`%s` has no field named `%s`%s"
    mov rax, V(d)                     ; note_at(d->loc, "`%s` is declared here", d->name)
    mov rcx, [rax+TypeDecl.name]
    LOC_RDI rax+TypeDecl.loc
    LSTR rdx, "`%s` is declared here"
    xor eax, eax
    call note_at
    mov eax, V(i)                     ; the value is still looked at, unless it is checked already
    mov rdx, V(pre)
    cmp qword [rdx+rax*8], 0
    jne .no_field_checked
    call .value_loc
    mov rsi, rax
    mov rdi, V(ctx)
    xor edx, edx
    call check_expr
.no_field_checked:
    mov dword V(bad), 1
    mov dword V(misnamed), 1
    mov eax, V(i)
    mov rdx, V(where)
    mov dword [rdx+rax*4], -1
    jmp .next_value
.field_found:
    mov eax, V(idx)                   ; the field must not be given twice
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    cmp qword [rdx+rax*8], 0
    je .not_twice
    mov eax, V(i)
    mov rdx, V(e)
    mov rdx, [rdx+Expr.names]
    mov rcx, [rdx+rax*8]
    call .value_loc
    ERR_AT rax+Expr.loc, "the field `%s` is given twice"
    mov dword V(bad), 1
.not_twice:
    mov rax, V(f)                     ; a private field only inside its type
    cmp byte [rax+Field.is_private], 0
    je .access_ok
    mov rdi, V(ctx)
    mov rsi, [rax+Field.owner]
    call inside_type
    test al, al
    jnz .access_ok
    mov rax, V(f)
    mov rdi, [rax+Field.owner]
    call type_str
    mov r8, rax
    mov rax, V(f)
    mov rcx, [rax+Field.name]
    call .value_loc
    ERR_AT rax+Expr.loc, "the field `%s` is private to `%s`"
    mov dword V(bad), 1
.access_ok:
    mov rax, V(f)
    mov rsi, [rax+Field.name]
    LSTR rdi, "the field `%s`"
    xor eax, eax
    call xfmt
    mov V(what), rax
    mov eax, V(i)
    mov rdx, V(e)
    mov rdx, [rdx+Expr.vals]
    mov r10, [rdx+rax*8]              ; e->vals[i]
    mov rdx, V(pre)
    mov r11, [rdx+rax*8]              ; pre[i]
    mov rax, V(f)
    mov rdx, [rax+Field.type]
    mov rdi, V(ctx)
    test r11, r11
    jz .field_unchecked
    mov rsi, r11
    LOC_RCX r10+Expr.loc
    mov r9, V(what)
    call coerce
    jmp .field_stored
.field_unchecked:
    mov rsi, r10
    mov rcx, V(what)
    call check_expr_to
.field_stored:
    mov ecx, V(idx)
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    mov rdx, [rax+CExpr.type]
    cmp dword [rdx+Type.kind], TY_ERROR
    jne .not_error
    mov dword V(bad), 1
.not_error:
    mov eax, V(i)
    mov ecx, V(idx)
    mov rdx, V(where)
    mov [rdx+rax*4], ecx
    cmp ecx, V(last)
    jge .ordered
    mov dword V(in_order), 0
.ordered:
    mov V(last), ecx
.next_value:
    inc dword V(i)
    jmp .values
.values_done:

    ; ---- fields without a value: the default, or listed as missing
    mov qword V(missing), 0
    mov qword [VA(missing)+8], 0
    mov qword [VA(missing)+16], 0
    mov dword V(i), 0
.fields:
    mov eax, V(i)
    mov rcx, V(ti)
    cmp eax, [rcx+TypeInfo.nfields]
    jge .fields_done
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    cmp qword [rdx+rax*8], 0
    jne .next_field
    imul rax, rax, Field_size
    add rax, [rcx+TypeInfo.fields]
    mov V(f), rax
    mov rdx, [rax+Field.decl]
    test rdx, rdx
    jz .is_missing
    cmp qword [rdx+FieldDecl.def], 0
    jne .has_default
.is_missing:
    cmp qword [VA(missing)+8], 0
    je .first_missing
    lea rdi, V(missing)
    LSTR rsi, ", "
    call sb_puts
.first_missing:
    mov rax, V(f)
    lea rdi, V(missing)
    mov rsi, [rax+Field.name]
    call sb_puts
    jmp .next_field
.has_default:                         ; a default that needs itself again would never end
    mov rcx, [filling+VEC_data]
    mov edx, [filling+VEC_len]
.filling:
    test edx, edx
    jz .not_again
    dec edx
    mov rax, V(T)
    cmp [rcx+rdx*8], rax
    jne .filling
    mov rax, V(f)                     ; (a struct that contains itself has been reported already,
    mov rax, [rax+Field.type]         ;  and its field has no type)
    cmp dword [rax+Type.kind], TY_ERROR
    je .again_done
    mov rdi, V(T)
    call type_str
    mov V(tmp), rax
    mov rax, V(f)
    mov rdi, [rax+Field.type]
    cmp dword [rdi+Type.kind], TY_OPT
    jne .field_type
    mov rdi, [rdi+Type.elem]
.field_type:
    call type_str
    mov r9, rax
    mov rax, V(tmp)
    mov [rsp], rax
    mov r8, rax
    mov rax, V(f)
    mov rcx, [rax+Field.name]
    mov rax, [rax+Field.decl]
    ERR_AT rax+FieldDecl.loc, "the default value of the field `%s` makes another `%s`, which needs that default again, without end", 10, "help: make the field a `%s?` that starts as `none`, or give it a value where the `%s` is made"
.again_done:
    mov rdi, [VA(loc)]                ; c->args[i] = ce_error(loc); bad = true
    mov esi, [VA(loc)+8]
    call ce_error
    mov ecx, V(i)
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    mov dword V(bad), 1
    jmp .next_field
.not_again:
    mov rax, V(T)                     ; filling.push(T)
    lea rdi, [filling]
    mov rsi, rax
    call vec_push8
    mov rcx, V(ctx)                   ; the default is checked in the module of the type that declares the field
    mov rdx, [rcx+FnCtx.mod]
    mov V(tmp), rdx
    mov rdx, [rcx+FnCtx.tbinds]
    mov V(v), rdx
    mov rax, V(f)
    mov rax, [rax+Field.owner]
    mov rax, [rax+Type.decl]
    mov rax, [rax+TypeDecl.module]
    mov [rcx+FnCtx.mod], rax
    mov rdi, V(f)
    mov rdi, [rdi+Field.owner]
    xor esi, esi
    call type_tbinds
    mov rcx, V(ctx)
    mov [rcx+FnCtx.tbinds], rax
    mov rax, V(f)
    mov rsi, [rax+Field.name]
    LSTR rdi, "the default value of `%s`"
    xor eax, eax
    call xfmt
    mov rcx, rax
    mov rax, V(f)
    mov rdx, [rax+Field.type]
    mov rax, [rax+Field.decl]
    mov rsi, [rax+FieldDecl.def]
    mov rdi, V(ctx)
    call check_expr_to
    dec dword [filling+VEC_len]
    mov ecx, V(i)
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    mov rcx, V(ctx)
    mov rax, V(tmp)
    mov [rcx+FnCtx.mod], rax
    mov rax, V(v)
    mov [rcx+FnCtx.tbinds], rax
.next_field:
    inc dword V(i)
    jmp .fields
.fields_done:
    cmp qword [VA(missing)+8], 0
    je .none_missing
    cmp dword V(misnamed), 0          ; after a field name that does not exist, the field it was
    jne .error                        ; meant to be is of course missing
    lea rdi, V(missing)
    call sb_str
    mov r8, rax
    mov rax, V(d)
    mov rcx, [rax+TypeDecl.name]
    ERR_AT VA(loc), "`%s{...}` does not give every field a value", 10, "note: missing: %s", 10, "help: give each a value here, or a default where the field is declared"
    jmp .error
.none_missing:
    cmp dword V(bad), 0
    jne .error
    cmp dword V(in_order), 0
    jne .return_c

    ; ---- the values were written in another order than the fields: keep the written order of
    ; evaluation by moving each value that is not pure into a temporary first
    mov qword V(sv), 0
    mov qword [VA(sv)+8], 0
    mov dword V(i), 0
.reorder:
    mov eax, V(i)
    cmp eax, V(n)
    jge .reorder_done
    mov rdx, V(where)
    movsxd rcx, dword [rdx+rax*4]
    test ecx, ecx
    js .reorder_next
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    mov rax, [rdx+rcx*8]
    mov V(v), rax
    mov rdi, rax
    call is_pure
    test al, al
    jnz .reorder_next
    mov rax, V(v)
    mov rdi, V(ctx)
    mov rsi, [rax+CExpr.type]
    call new_tmp
    mov V(tmp), rax
    mov r10, V(v)                     ; cs_let(tmp, v, v->loc)
    mov rdi, rax
    mov rsi, r10
    LOC_RDX r10+CExpr.loc
    call cs_let
    lea rdi, V(sv)
    mov rsi, rax
    call vec_push8
    mov rdx, V(v)                     ; c->args[where[i]] = ce_var(tmp, v->loc)
    mov rdi, V(tmp)
    LOC_RSI rdx+CExpr.loc
    call ce_var
    mov ecx, V(i)
    mov rdx, V(where)
    movsxd rdx, dword [rdx+rcx*4]
    mov rcx, V(c)
    mov rcx, [rcx+CExpr.args]
    mov [rcx+rdx*8], rax
.reorder_next:
    inc dword V(i)
    jmp .reorder
.reorder_done:
    cmp dword [VA(sv)+8], 0
    je .return_c
    mov rdi, V(sv)                    ; ce_block(sv, c, T, loc)
    mov rsi, [VA(sv)+8]
    mov rdx, V(c)
    mov rcx, V(T)
    LOC_R8 VA(loc)
    call ce_block
    jmp .ret
.return_c:
    mov rax, V(c)
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; rax = e->vals[i]  (the expression of value i; clobbers only rax and rdx)
.value_loc:
    mov eax, V(i)
    mov rdx, V(e)
    mov rdx, [rdx+Expr.vals]
    mov rax, [rdx+rax*8]
    ret

; for (i < n) if (!pre[i]) check_expr(ctx, e->vals[i], NULL): the values that were not
; looked at yet are looked at after a failure
.look_unchecked:
    sub rsp, 8
    mov dword V(i), 0
.look:
    mov eax, V(i)
    cmp eax, V(n)
    jge .look_done
    mov rdx, V(pre)
    cmp qword [rdx+rax*8], 0
    jne .look_next
    mov rdx, V(e)
    mov rdx, [rdx+Expr.vals]
    mov rsi, [rdx+rax*8]
    mov rdi, V(ctx)
    xor edx, edx
    call check_expr
.look_next:
    inc dword V(i)
    jmp .look
.look_done:
    add rsp, 8
    ret

; ---------------------------------------------------------------------------
; static CExpr *construct_class(FnCtx *ctx, TypeDecl *d, TypeExpr **targs, int ntargs,
;                               Expr *call, Type *expected)     rdi, rsi, rdx, ecx, r8, r9
;   `Class(args)`: the creation of an object by its constructor. A generic class gets
;   its type arguments from the written ones, the expected type or the arguments.
;   Slots: T = the class type, ti = its members, cd = the declaration of the first
;   constructor, ctor = the Func of it, c = the call being built, np = its parameter
;   count, items/pre/ptypes = for the inference
; ---------------------------------------------------------------------------
FRAME construct_class
LOCAL ctx
LOCAL d
LOCAL targs
LOCAL ntargs
LOCAL call
LOCAL expected
LOCAL loc, 16
LOCAL T
LOCAL exp
LOCAL ti
LOCAL cd
LOCAL ctor
LOCAL c
LOCAL np
LOCAL templ
LOCAL tps
LOCAL tb
LOCAL ptypes
LOCAL items
LOCAL pre
LOCAL bound, 256
LOCAL i
construct_class:
    ENTER 96
    mov V(ctx), rdi
    mov V(d), rsi
    mov V(targs), rdx
    mov V(ntargs), rcx
    mov V(call), r8
    mov V(expected), r9
    COPY_LOC VA(loc), r8+Expr.loc
    cmp dword [rsi+TypeDecl.ntparams], 0
    jne .generic
    mov rdi, rsi                      ; T = type_nominal(d, NULL, 0)
    xor esi, esi
    xor edx, edx
    call type_nominal
    mov V(T), rax
    jmp .have_T
.generic:
    cmp dword V(ntargs), 0
    je .inferred_type
    mov eax, V(ntargs)                ; the type arguments are written out
    cmp eax, [rsi+TypeDecl.ntparams]
    je .written_ok
    mov r8d, [rsi+TypeDecl.ntparams]
    SEL_S r9, r8d, rax
    mov rcx, [rsi+TypeDecl.name]
    ERR_AT VA(loc), "`%s` takes %d type argument%s"
    jmp .error
.written_ok:
    mov dword V(i), 0
.written:
    mov eax, V(i)
    cmp eax, V(ntargs)
    jge .written_done
    cmp eax, 32
    jge .written_done
    mov rcx, V(ctx)
    mov rdi, [rcx+FnCtx.mod]
    mov rsi, [rcx+FnCtx.tbinds]
    mov rdx, V(targs)
    mov rdx, [rdx+rax*8]
    call resolve_type
    mov ecx, V(i)
    mov [VA(bound)+rcx*8], rax
    cmp dword [rax+Type.kind], TY_ERROR
    je .error
    inc dword V(i)
    jmp .written
.written_done:
    mov rdi, V(d)
    lea rsi, V(bound)
    mov edx, V(ntargs)
    call type_nominal
    mov V(T), rax
    jmp .have_T
.inferred_type:
    mov rax, V(expected)
    test rax, rax
    jz .exp_set
    cmp dword [rax+Type.kind], TY_OPT
    jne .exp_set
    mov rax, [rax+Type.elem]
.exp_set:
    mov V(exp), rax
    test rax, rax
    jz .from_ctor
    mov rcx, V(d)
    cmp [rax+Type.decl], rcx
    jne .from_ctor
    mov rdi, rax
    call type_has_param
    test al, al
    jnz .from_ctor
    mov rax, V(exp)                   ; the context names this class already
    mov V(T), rax
    jmp .have_T
.from_ctor:
    mov rsi, V(d)
    cmp dword [rsi+TypeDecl.nctors], 0
    jne .has_ctor
    mov rcx, [rsi+TypeDecl.name]
    mov r8, rcx
    ERR_AT VA(loc), "`%s` has no constructor", 10, "help: create it by naming its fields: `%s{...}`"
    jmp .error
.has_ctor:
    mov rax, [rsi+TypeDecl.ctors]     ; cd = d->ctors[0]
    mov rax, [rax]
    mov V(cd), rax
    mov rdi, rsi
    lea rsi, V(tps)
    call nominal_template
    mov V(templ), rax
    mov rdi, rax
    xor esi, esi
    call type_tbinds
    mov V(tb), rax
    mov rax, V(cd)
    mov eax, [rax+FuncDecl.nparams]
    mov V(np), rax
    mov rdx, V(call)
    cmp [rdx+Expr.nitems], eax
    jle .arity_ok
    mov r8d, eax                      ; "the constructor of `%s` takes %d argument%s"
    SEL_S r9, eax, rcx
    mov rax, V(d)
    mov rcx, [rax+TypeDecl.name]
    ERR_AT VA(loc), "the constructor of `%s` takes %d argument%s"
    jmp .error
.arity_ok:
    mov edi, V(np)
    inc edi
    shl rdi, 3
    call xalloc
    mov V(ptypes), rax
    mov edi, V(np)
    inc edi
    shl rdi, 3
    call xalloc
    mov V(items), rax
    mov edi, V(np)
    inc edi
    shl rdi, 3
    call xalloc
    mov V(pre), rax
    mov dword V(i), 0                 ; ptypes[i] = the parameter's type, with the class's placeholders
.ptypes:
    mov eax, V(i)
    cmp eax, V(np)
    jge .ptypes_done
    imul rax, rax, Param_size
    mov rdx, V(cd)
    mov rcx, [rdx+FuncDecl.params]
    mov rdx, [rcx+rax+Param.type]
    mov rdi, V(cd)
    mov rdi, [rdi+FuncDecl.module]
    mov rsi, V(tb)
    call resolve_type
    mov ecx, V(i)
    mov rdx, V(ptypes)
    mov [rdx+rcx*8], rax
    inc dword V(i)
    jmp .ptypes
.ptypes_done:
    mov dword V(i), 0                 ; items[i] = call->items[i]
.items:
    mov eax, V(i)
    mov rdx, V(call)
    cmp eax, [rdx+Expr.nitems]
    jge .items_done
    mov rdx, [rdx+Expr.items]
    mov rcx, [rdx+rax*8]
    mov rdx, V(items)
    mov [rdx+rax*8], rcx
    inc dword V(i)
    jmp .items
.items_done:
    mov rsi, V(d)                     ; infer_generic(ctx, tps, d->tparams, d->ntparams, d->module, ptypes,
    mov qword [rsp], 0                ;   NULL, items, pre, np, NULL, 0, templ, exp, bound, loc, d->name)
    mov rax, V(items)
    mov [rsp+8], rax
    mov rax, V(pre)
    mov [rsp+16], rax
    mov eax, V(np)
    mov [rsp+24], rax
    mov qword [rsp+32], 0
    mov qword [rsp+40], 0
    mov rax, V(templ)
    mov [rsp+48], rax
    mov rax, V(exp)
    mov [rsp+56], rax
    lea rax, V(bound)
    mov [rsp+64], rax
    mov rax, [VA(loc)]
    mov [rsp+72], rax
    mov eax, [VA(loc)+8]
    mov [rsp+80], rax
    mov rax, [rsi+TypeDecl.name]
    mov [rsp+88], rax
    mov rdi, V(ctx)
    mov rdx, [rsi+TypeDecl.tparams]
    mov ecx, [rsi+TypeDecl.ntparams]
    mov r8, [rsi+TypeDecl.module]
    mov rsi, V(tps)
    mov r9, V(ptypes)
    call infer_generic
    test al, al
    jz .error
    mov rdi, V(d)                     ; the arguments were checked while inferring: build the call from them
    lea rsi, V(bound)
    mov edx, [rdi+TypeDecl.ntparams]
    call type_nominal
    mov V(T), rax
    mov rdi, rax
    call type_info
    mov V(ti), rax
    mov rax, [rax+TypeInfo.ctors]
    mov rax, [rax]
    mov V(ctor), rax
    mov edi, CE_CALL
    mov rsi, V(T)
    LOC_RDX VA(loc)
    call ce_new
    mov V(c), rax
    mov rcx, V(ctor)
    mov [rax+CExpr.fn], rcx
    mov ecx, V(np)
    mov [rax+CExpr.nargs], ecx
    lea edi, [rcx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.args], rax
    mov edi, V(np)
    inc edi
    call xalloc
    mov rcx, V(c)
    mov [rcx+CExpr.refs], rax
    mov dword V(i), 0
.ctor_args:
    mov eax, V(i)
    cmp eax, V(np)
    jge .ctor_done
    mov rdx, V(ctor)                  ; finish_arg(ctx, cd, i, ctor->params[i]->type, false, items[i], false, pre[i], loc)
    mov rdx, [rdx+Func.params]
    mov rdx, [rdx+rax*8]
    mov rcx, [rdx+CVar.type]
    mov rdx, V(items)
    mov r9, [rdx+rax*8]
    mov rdx, V(pre)
    mov rdx, [rdx+rax*8]
    mov qword [rsp], 0
    mov [rsp+8], rdx
    mov rdx, [VA(loc)]
    mov [rsp+16], rdx
    mov edx, [VA(loc)+8]
    mov [rsp+24], rdx
    mov rdi, V(ctx)
    mov rsi, V(cd)
    mov edx, eax
    xor r8d, r8d
    call finish_arg
    test rax, rax
    jnz .ctor_arg_ok
    mov r8d, V(np)                    ; "the constructor of `%s` needs %d argument%s"
    SEL_S r9, r8d, rax
    mov rax, V(d)
    mov rcx, [rax+TypeDecl.name]
    ERR_AT VA(loc), "the constructor of `%s` needs %d argument%s"
    jmp .error
.ctor_arg_ok:
    mov ecx, V(i)
    mov rdx, V(c)
    mov rdx, [rdx+CExpr.args]
    mov [rdx+rcx*8], rax
    inc dword V(i)
    jmp .ctor_args
.ctor_done:
    mov rax, V(c)
    jmp .ret

    ; ---- the type is known
.have_T:
    mov rdi, V(T)
    call type_info
    mov V(ti), rax
    cmp dword [rax+TypeInfo.nctors], 0
    jne .typed_ctor
    mov rax, V(d)
    mov rcx, [rax+TypeDecl.name]
    mov r8, rcx
    ERR_AT VA(loc), "`%s` has no constructor", 10, "help: create it by naming its fields: `%s{...}`"
    mov rdi, V(ctx)
    mov rsi, V(call)
    call check_call_items
    jmp .error
.typed_ctor:
    mov rax, [rax+TypeInfo.ctors]     ; call_function(ctx, ctor->decl, T, ce_int(0, t_int, loc), NULL, true,
    mov rax, [rax]                    ;   call, expected, NULL, 0)
    mov rax, [rax+Func.decl]
    mov V(cd), rax
    xor edi, edi
    mov rsi, [t_int]
    LOC_RDX VA(loc)
    call ce_int
    mov rcx, rax
    mov rax, V(call)
    mov [rsp], rax
    mov rax, V(expected)
    mov [rsp+8], rax
    mov qword [rsp+16], 0
    mov qword [rsp+24], 0
    mov rdi, V(ctx)
    mov rsi, V(cd)
    mov rdx, V(T)
    xor r8d, r8d
    mov r9d, 1
    call call_function
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret
    add qword [rax+CExpr.args], 8     ; a constructor call has no receiver: drop the placeholder
    inc qword [rax+CExpr.refs]
    dec dword [rax+CExpr.nargs]
    mov dword [rax+CExpr.kind], CE_CALL
    mov rcx, V(T)
    mov [rax+CExpr.type], rcx
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; static CExpr *method_call(FnCtx *ctx, CExpr *recv, Expr *recv_ast, const char *name,
;                           Expr *call, Type *expected, TypeExpr **targs, int ntargs)
;   rdi = ctx, rsi = recv, rdx = recv_ast, rcx = name, r8 = call, r9 = expected; targs and
;   ntargs on the stack. `recv.name(args)`: a method of a struct, class or interface, a
;   field that holds a function, or a method of a built-in type.
;   Slots: bt = the receiver's type, m = the method, f = a field of that name, help = the
;   "did you mean" line of a message
; ---------------------------------------------------------------------------
FRAME method_call
LOCAL ctx
LOCAL recv
LOCAL recv_ast
LOCAL name
LOCAL call
LOCAL expected
ARGSTK targs, 0
ARGSTK ntargs, 1
LOCAL loc, 16
LOCAL bt
LOCAL m
LOCAL idx
LOCAL help
method_call:
    ENTER 48
    mov V(ctx), rdi
    mov V(recv), rsi
    mov V(recv_ast), rdx
    mov V(name), rcx
    mov V(call), r8
    mov V(expected), r9
    COPY_LOC VA(loc), r8+Expr.loc
    mov rax, [rsi+CExpr.type]
    mov V(bt), rax
    mov ecx, [rax+Type.kind]
    test ecx, ecx                     ; TY_ERROR: the receiver is wrong already
    jne .not_error
    mov rdi, V(ctx)
    mov rsi, V(call)
    call check_call_items
    mov rax, V(recv)
    jmp .ret
.not_error:
    cmp ecx, TY_STRUCT
    je .declared
    cmp ecx, TY_CLASS
    je .declared
    cmp ecx, TY_INTERFACE
    je .declared
    mov rdi, V(ctx)                   ; any other type: a built-in type
    mov rsi, V(recv)
    mov rdx, V(recv_ast)
    mov rcx, V(name)
    mov r8, V(call)
    mov r9, V(expected)
    call builtin_method
    jmp .ret
.declared:
    mov rdi, rax
    mov rsi, V(name)
    call find_method
    mov V(m), rax
    test rax, rax
    jnz .have_method
    mov rdi, V(bt)                    ; no method: perhaps a field that holds a function
    mov rsi, V(name)
    lea rdx, V(idx)
    call find_field
    test rax, rax
    jz .no_method
    mov rax, [rax+Field.type]
    cmp dword [rax+Type.kind], TY_FUNC
    jne .no_method
    mov rdi, V(ctx)
    mov rsi, V(recv)
    mov rdx, V(name)
    LOC_RCX VA(loc)
    call field_access
    mov rsi, rax
    mov rdi, V(ctx)
    mov rdx, V(call)
    call call_closure
    jmp .ret
.no_method:
    mov rdi, V(name)                  ; the closest method name
    call near_start
    mov rdi, V(bt)
    mov esi, 2
    call near_members
    call near_help
    mov V(help), rax
    mov rdi, V(bt)
    call type_str
    mov rcx, rax
    mov r8, V(name)
    mov r9, V(help)
    ERR_AT VA(loc), "`%s` has no method named `%s`%s"
    mov rdi, V(bt)                    ; note_at(bt->decl->loc, "`%s` is declared here", type_str(bt))
    call type_str
    mov rcx, rax
    mov rax, V(bt)
    mov rax, [rax+Type.decl]
    LOC_RDI rax+TypeDecl.loc
    LSTR rdx, "`%s` is declared here"
    xor eax, eax
    call note_at
    mov rdi, V(ctx)
    mov rsi, V(call)
    call check_call_items
    CE_ERROR VA(loc)
    jmp .ret
.have_method:
    mov rcx, V(bt)
    cmp dword [rcx+Type.kind], TY_INTERFACE
    jne .method_function
    mov rdi, V(ctx)                   ; a method of an interface: through the table
    mov rsi, rcx
    mov rdx, rax
    mov rcx, V(recv)
    mov r8, V(call)
    call call_iface
    jmp .ret
.method_function:
    mov rax, V(call)                  ; call_function(ctx, m->decl, m->owner, recv, recv_ast, false,
    mov [rsp], rax                    ;   call, expected, targs, ntargs)
    mov rax, V(expected)
    mov [rsp+8], rax
    mov rax, V(targs)
    mov [rsp+16], rax
    mov eax, V(ntargs)
    mov [rsp+24], rax
    mov rax, V(m)
    mov rdi, V(ctx)
    mov rsi, [rax+Method.decl]
    mov rdx, [rax+Method.owner]
    mov rcx, V(recv)
    mov r8, V(recv_ast)
    xor r9d, r9d
    call call_function
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; CExpr *check_call(FnCtx *ctx, Expr *e, Type *expected)       rdi, rsi, rdx
;   Every call `f(args)`, `x.f(args)`, `T(args)`, `Case(args)`, `super(...)`, `f(x)(y)`:
;   decides what is being called and hands over to the function for it.
;   Slots: callee = e->a, name = its name, owner = the context a local belongs to,
;   c = the context being looked at, m/f = a method/field found, s = a symbol, self = `this`
;   as a value, ia = arguments of ce_intr, tmp = the declaration to call, ms = the module
;   named before the dot, help = the "did you mean" line of a message
; ---------------------------------------------------------------------------
FRAME check_call
LOCAL ctx
LOCAL e
LOCAL expected
LOCAL loc, 16
LOCAL callee
LOCAL name
LOCAL owner
LOCAL v
LOCAL c
LOCAL m
LOCAL idx
LOCAL s
LOCAL self
LOCAL tmp
LOCAL base
LOCAL i
LOCAL is_field
LOCAL ed
LOCAL want
LOCAL exp
LOCAL ia, 24
LOCAL ret
LOCAL is_mutex
LOCAL ms
LOCAL help

; CALLFN decl, owner, first, recv_ast, static: call_function(ctx, decl, owner, first, recv_ast,
; static, e, expected, callee->targs, callee->ntargs); the first four are source operands
; (slots or constants), the result stays in rax
%macro CALLFN 5
    mov rax, V(e)
    mov [rsp], rax
    mov rax, V(expected)
    mov [rsp+8], rax
    mov rax, V(callee)
    mov rcx, [rax+Expr.targs]
    mov [rsp+16], rcx
    mov ecx, [rax+Expr.ntargs]
    mov [rsp+24], rcx
    mov rsi, %1
    mov rdx, %2
    mov rcx, %3
    mov r8, %4
    mov r9d, %5
    mov rdi, V(ctx)
    call call_function
%endmacro

check_call:
    ENTER 96
    mov V(ctx), rdi
    mov V(e), rsi
    mov V(expected), rdx
    COPY_LOC VA(loc), rsi+Expr.loc
    mov rax, [rsi+Expr.a]
    mov V(callee), rax
    cmp dword [rax+Expr.kind], E_FIELD     ; Py.attempt(...) when `Py` is not declared by the program
    jne .dispatch
    mov rcx, [rax+Expr.a]
    cmp dword [rcx+Expr.kind], E_TYPENAME
    jne .dispatch
    mov rdi, [rcx+Expr.name]
    LSTR rsi, "Py"
    call strcmp
    test eax, eax
    jnz .dispatch
    mov rax, V(callee)
    mov rdi, [rax+Expr.name]
    LSTR rsi, "attempt"
    call strcmp
    test eax, eax
    jnz .dispatch
    mov rax, V(callee)
    mov rax, [rax+Expr.a]
    mov rsi, [rax+Expr.name]
    mov rdi, V(ctx)
    mov rdi, [rdi+FnCtx.mod]
    call mod_lookup
    test rax, rax
    jnz .dispatch
    mov rdi, V(ctx)
    mov rsi, V(e)
    call py_attempt
    jmp .ret
.dispatch:
    mov rax, V(callee)
    mov eax, [rax+Expr.kind]
    cmp eax, E_IDENT
    je .ident
    cmp eax, E_TYPENAME
    je .typename
    cmp eax, E_SUPER
    je .super
    cmp eax, E_FIELD
    je .field
    mov rdi, V(ctx)                   ; anything else is an expression of function type
    mov rsi, V(callee)
    xor edx, edx
    call check_expr
    mov rsi, rax
    mov rdi, V(ctx)
    mov rdx, V(e)
    call call_closure
    jmp .ret

    ; ---- a name: a local, a method of `this`, a global, a function or a built-in function
.ident:
    mov rax, V(callee)
    mov rax, [rax+Expr.name]
    mov V(name), rax
    mov qword V(owner), 0
    mov rdi, V(ctx)
    mov rsi, rax
    lea rdx, V(owner)
    call lookup_local
    test rax, rax
    jz .not_local
    mov rdi, V(ctx)                   ; a variable holding a function value
    mov rsi, rax
    mov rdx, V(owner)
    mov r10, V(callee)
    LOC_RCX r10+Expr.loc
    call read_var
    mov rsi, rax
    mov rdi, V(ctx)
    mov rdx, V(e)
    call call_closure
    jmp .ret
.not_local:
    mov rax, V(ctx)
    mov V(c), rax
.this_loop:                           ; the nearest context that has a `this`
    mov rax, V(c)
    test rax, rax
    jz .after_this
    cmp qword [rax+FnCtx.this_type], 0
    je .this_next
    mov rdi, [rax+FnCtx.this_type]
    mov rsi, V(name)
    call find_method
    test rax, rax
    jz .this_field
    mov V(m), rax
    mov rdi, V(ctx)                   ; (a constructor that uses `this` before its fields are all set)
    LOC_RSI VA(loc)
    call ctor_this_used
    mov rax, V(c)                     ; self = read_var(ctx, c->this_var, c, loc)
    mov rdi, V(ctx)
    mov rsi, [rax+FnCtx.this_var]
    mov rdx, rax
    LOC_RCX VA(loc)
    call read_var
    mov V(self), rax
    mov rax, V(c)
    mov rax, [rax+FnCtx.this_type]
    cmp dword [rax+Type.kind], TY_INTERFACE
    jne .this_method
    mov rdi, V(ctx)
    mov rsi, rax
    mov rdx, V(m)
    mov rcx, V(self)
    mov r8, V(e)
    call call_iface
    jmp .ret
.this_method:
    mov rax, V(m)
    mov rcx, [rax+Method.decl]
    mov V(tmp), rcx
    mov rcx, [rax+Method.owner]
    mov V(ret), rcx
    CALLFN V(tmp), V(ret), V(self), 0, 0
    jmp .ret
.this_field:                          ; a field of `this` that holds a function
    mov rax, V(c)
    mov rdi, [rax+FnCtx.this_type]
    mov rsi, V(name)
    lea rdx, V(idx)
    call find_field
    test rax, rax
    jz .after_this
    mov rdi, V(ctx)
    mov rsi, V(callee)
    xor edx, edx
    call check_expr
    mov rsi, rax
    mov rdi, V(ctx)
    mov rdx, V(e)
    call call_closure
    jmp .ret
.this_next:
    mov rax, V(c)
    mov rax, [rax+FnCtx.outer]
    mov V(c), rax
    jmp .this_loop
.after_this:
    mov rdi, V(ctx)                   ; a symbol of this module, else a built-in function, else an imported symbol
    mov rdi, [rdi+FnCtx.mod]
    mov rsi, V(name)
    call mod_lookup_own
    mov V(s), rax
    test rax, rax
    jnz .have_sym
    mov rdi, V(ctx)
    mov rsi, V(name)
    mov rdx, V(e)
    call check_builtin
    test rax, rax
    jnz .ret
    mov rdi, V(ctx)
    mov rdi, [rdi+FnCtx.mod]
    mov rsi, V(name)
    call mod_lookup
    mov V(s), rax
.have_sym:
    mov rax, V(s)
    test rax, rax
    jz .no_function
    mov ecx, [rax+Sym.kind]
    cmp ecx, SYM_FUNC
    jne .not_sym_func
    mov rcx, [rax+Sym.func]
    mov V(tmp), rcx
    CALLFN V(tmp), 0, 0, 0, 0
    jmp .ret
.not_sym_func:
    cmp ecx, SYM_GLOBAL
    jne .not_sym_global
    mov rdi, V(ctx)                   ; a global holding a function value
    mov rsi, [rax+Sym.global]
    xor edx, edx
    mov r10, V(callee)
    LOC_RCX r10+Expr.loc
    call read_var
    mov rsi, rax
    mov rdi, V(ctx)
    mov rdx, V(e)
    call call_closure
    jmp .ret
.not_sym_global:
    cmp ecx, SYM_MODULE
    jne .no_function
    mov rcx, V(name)
    mov r8, rcx
    ERR_AT VA(loc), "`%s` is a module, not a function", 10, "help: call something from it, as in `%s.name(...)`"
    jmp .items_error
.no_function:
    mov rdi, V(name)
    LSTR rsi, "old"
    call strcmp
    test eax, eax
    jnz .no_such
    mov rax, V(ctx)
    cmp byte [rax+FnCtx.in_contract], 0
    je .no_such
    mov dword V(i), 0                 ; `old(e)`: the value saved when the function started
.old:
    mov rax, V(ctx)
    mov ecx, V(i)
    cmp ecx, [rax+FnCtx.nold]
    jge .old_missing
    mov rdx, [rax+FnCtx.old_exprs]
    mov rdx, [rdx+rcx*8]
    cmp rdx, V(e)
    je .old_found
    inc dword V(i)
    jmp .old
.old_found:
    mov rdx, [rax+FnCtx.old_vars]
    mov rdi, [rdx+rcx*8]
    LOC_RSI VA(loc)
    call ce_var
    jmp .ret
.old_missing:
    ERR_AT VA(loc), "`old(...)` can only be used in a function's `ensures`"
    jmp .items_error
.no_such:
    mov rdi, V(name)                  ; the closest name that can be called
    call near_start
    mov rdi, V(ctx)
    call near_locals
    mov rdi, V(ctx)                   ; near_syms(ctx->mod, 9, false): functions and modules
    mov rdi, [rdi+FnCtx.mod]
    mov esi, 9
    xor edx, edx
    call near_syms
    call near_help
    mov r8, rax
    mov rcx, V(name)
    ERR_AT VA(loc), "there is no function named `%s`%s"
.items_error:
    mov rdi, V(ctx)
    mov rsi, V(e)
    call check_call_items
    jmp .error

    ; ---- Name(...): Mutex, Atomic, a case with data, a class, a foreign type
.typename:
    mov rax, V(callee)
    mov rax, [rax+Expr.name]
    mov V(name), rax
    mov rdi, V(ctx)
    mov rdi, [rdi+FnCtx.mod]
    mov rsi, rax
    call mod_lookup
    mov V(s), rax
    test rax, rax
    jnz .named_type
    mov rdi, V(name)                  ; not declared by the program: Mutex or Atomic
    LSTR rsi, "Mutex"
    call strcmp
    test eax, eax
    jz .holder
    mov rdi, V(name)
    LSTR rsi, "Atomic"
    call strcmp
    test eax, eax
    jnz .named_type
.holder:
    mov rax, V(name)
    xor ecx, ecx
    cmp byte [rax], 'M'
    sete cl
    mov V(is_mutex), rcx
    mov rdx, V(e)
    cmp dword [rdx+Expr.nitems], 1
    je .holder_one
    mov rcx, V(name)
    ERR_AT VA(loc), "`%s(...)` takes the value to hold"
    jmp .error
.holder_one:
    mov rax, V(expected)              ; exp = expected without its `?`
    test rax, rax
    jz .holder_exp
    cmp dword [rax+Type.kind], TY_OPT
    jne .holder_exp
    mov rax, [rax+Type.elem]
.holder_exp:
    mov V(exp), rax
    mov qword V(want), 0
    mov rcx, V(callee)
    cmp dword [rcx+Expr.ntargs], 1
    jne .holder_by_context
    mov rax, V(ctx)                   ; written out: Mutex<T>(...)
    mov rdi, [rax+FnCtx.mod]
    mov rsi, [rax+FnCtx.tbinds]
    mov rdx, [rcx+Expr.targs]
    mov rdx, [rdx]
    call resolve_type
    mov V(want), rax
    jmp .holder_value
.holder_by_context:
    mov rax, V(exp)
    test rax, rax
    jz .holder_default
    mov edx, TY_ATOMIC
    mov ecx, TY_MUTEX
    cmp dword V(is_mutex), 0
    cmovne edx, ecx
    cmp [rax+Type.kind], edx
    jne .holder_default
    mov rax, [rax+Type.elem]
    mov V(want), rax
    jmp .holder_value
.holder_default:
    cmp dword V(is_mutex), 0
    jne .holder_value
    mov rax, [t_int]
    mov V(want), rax
.holder_value:
    mov rax, V(e)                     ; v = check_expr(ctx, e->items[0], want)
    mov rax, [rax+Expr.items]
    mov rsi, [rax]
    mov rdi, V(ctx)
    mov rdx, V(want)
    call check_expr
    mov V(v), rax
    cmp qword V(want), 0
    je .holder_checked
    mov r11, V(e)                     ; v = coerce(ctx, v, want, e->items[0]->loc, "the value to hold")
    mov r11, [r11+Expr.items]
    mov r11, [r11]
    mov rdi, V(ctx)
    mov rsi, rax
    mov rdx, V(want)
    LOC_RCX r11+Expr.loc
    LSTR r9, "the value to hold"
    call coerce
    mov V(v), rax
.holder_checked:
    mov rax, V(v)
    mov rcx, [rax+CExpr.type]
    mov edx, [rcx+Type.kind]
    test edx, edx
    jz .error
    cmp edx, TY_NONE
    je .holder_unknown
    cmp edx, TY_EMPTY_LIST
    je .holder_unknown
    cmp edx, TY_EMPTY_BRACES
    je .holder_unknown
    cmp rcx, [t_void]
    jne .holder_known
.holder_unknown:
    mov rcx, V(name)
    ERR_AT VA(loc), "cannot work out what this `%s` holds", 10, "help: write the variable's type, as in `Mutex<int[]> m = Mutex([]);`"
    jmp .error
.holder_known:
    cmp dword V(is_mutex), 0
    jne .holder_make
    cmp rcx, [t_int]
    je .holder_make
    ERR_AT VA(loc), "an `Atomic` holds an `int`"
    jmp .error
.holder_make:
    mov byte [program_uses_threads], 1
    mov rdi, rcx
    mov edx, I_ATOMIC_NEW
    mov r8d, I_MUTEX_NEW
    cmp dword V(is_mutex), 0
    cmovne edx, r8d
    mov V(want), rdx                  ; (the intrinsic)
    cmp dword V(is_mutex), 0
    je .make_atomic
    call type_mutex
    jmp .holder_intr
.make_atomic:
    call type_atomic
.holder_intr:
    mov V(ret), rax
    INTR V(want), V(ret), VA(loc), 1, V(v)
    jmp .ret

.named_type:
    mov rax, V(callee)                ; is_case = find_case(ctx->mod, name, NULL, expected, &ed, &idx, loc, true)
    mov rdi, V(ctx)
    mov rdi, [rdi+FnCtx.mod]
    mov rsi, V(name)
    xor edx, edx
    mov rcx, V(expected)
    lea r8, V(ed)
    lea r9, V(idx)
    mov rax, [VA(loc)]
    mov [rsp], rax
    mov eax, [VA(loc)+8]
    mov [rsp+8], rax
    mov qword [rsp+16], 1
    call find_case
    movzx eax, al
    mov V(is_mutex), rax              ; (is_case)
    mov rax, V(s)
    test rax, rax
    jz .case_call
    cmp dword [rax+Sym.kind], SYM_TYPE
    jne .case_call
    cmp dword V(is_mutex), 0
    jne .case_call
    mov rax, [rax+Sym.type]
    mov edx, [rax+TypeDecl.kind]
    cmp edx, D_FOREIGN
    jne .not_foreign_type
    mov rdi, V(ctx)                   ; a type from an import: only C++ types can be made, empty
    mov rsi, V(e)
    call check_call_items
    mov rax, V(s)
    mov rax, [rax+Sym.type]
    cmp dword [rax+TypeDecl.foreign], FOREIGN_CPP
    je .cpp
    mov rcx, V(name)
    ERR_AT VA(loc), "a `%s` comes from C; it can only be made by a function of the import"
    jmp .error
.cpp:
    mov rdx, V(e)
    cmp dword [rdx+Expr.nitems], 0
    je .cpp_new
    mov rcx, V(name)
    mov r8, rcx
    ERR_AT VA(loc), "`%s()` makes an empty `%s` and takes no arguments", 10, "help: to build one from values, declare a function for it in the import"
    jmp .error
.cpp_new:
    mov rdi, rax
    call type_foreign
    mov V(ret), rax
    INTR I_CPP_NEW, V(ret), VA(loc), 0
    jmp .ret
.not_foreign_type:
    cmp edx, D_CLASS
    jne .not_class
    mov rdx, V(callee)                ; construct_class(ctx, s->type, callee->targs, callee->ntargs, e, expected)
    mov rdi, V(ctx)
    mov rsi, rax
    mov ecx, [rdx+Expr.ntargs]
    mov rdx, [rdx+Expr.targs]
    mov r8, V(e)
    mov r9, V(expected)
    call construct_class
    jmp .ret
.not_class:
    mov rcx, V(name)
    cmp edx, D_STRUCT
    jne .cannot_be_called
    ERR_AT VA(loc), "a struct is not created with `(...)`", 10, "help: name its fields: `%s{...}`"
    jmp .items_error
.cannot_be_called:
    ERR_AT VA(loc), "`%s` cannot be called"
    jmp .items_error
.case_call:                           ; Case(args)
    mov dword V(i), 0
.ref_args:
    mov eax, V(i)
    mov rdx, V(e)
    cmp eax, [rdx+Expr.nitems]
    jge .ref_done
    mov rcx, [rdx+Expr.refs]
    test rcx, rcx
    jz .ref_done
    cmp byte [rcx+rax], 0
    je .ref_next
    mov rdx, [rdx+Expr.items]
    mov rax, [rdx+rax*8]
    ERR_AT rax+Expr.loc, "`ref` cannot be used when creating a value"
.ref_next:
    inc dword V(i)
    jmp .ref_args
.ref_done:
    mov rdx, V(e)                     ; construct_case(ctx, callee->name, NULL, NULL, 0, e->items, e->nitems, true, expected, loc)
    mov eax, [rdx+Expr.nitems]
    mov [rsp], rax
    mov qword [rsp+8], 1
    mov rax, V(expected)
    mov [rsp+16], rax
    mov rax, [VA(loc)]
    mov [rsp+24], rax
    mov eax, [VA(loc)+8]
    mov [rsp+32], rax
    mov r9, [rdx+Expr.items]
    mov rdi, V(ctx)
    mov rsi, V(name)
    xor edx, edx
    xor ecx, ecx
    xor r8d, r8d
    call construct_case
    jmp .ret

    ; ---- super(...): the call of the parent's constructor, the first statement of a constructor
.super:
    mov rax, V(ctx)
    mov rax, [rax+FnCtx.fn]
    mov V(tmp), rax
    cmp byte [rax+Func.is_ctor], 0
    je .super_misplaced
    mov rax, [rax+Func.decl]
    mov rax, [rax+FuncDecl.body]
    test rax, rax
    jz .super_misplaced
    cmp dword [rax+Stmt.nstmts], 0
    jle .super_misplaced
    mov rax, [rax+Stmt.stmts]
    mov rax, [rax]
    cmp dword [rax+Stmt.kind], S_EXPR
    jne .super_misplaced
    mov rax, [rax+Stmt.expr]
    cmp rax, V(e)
    je .super_ok
.super_misplaced:
    ERR_AT VA(loc), "`super(...)` can only be the first statement of a constructor"
    jmp .error
.super_ok:
    mov rax, V(tmp)
    mov rdi, [rax+Func.owner]
    call type_info
    mov rax, [rax+TypeInfo.parent]
    mov V(m), rax                     ; the parent class
    test rax, rax
    jz .error
    mov rdi, rax
    call type_info
    mov V(self), rax                  ; its members
    cmp dword [rax+TypeInfo.nctors], 0
    jne .parent_has_ctor
    mov rdi, V(m)
    call type_str
    mov rcx, rax
    ERR_AT VA(loc), "`%s` has no constructor to call; its fields are set by name instead"
    jmp .error
.parent_has_ctor:
    mov edi, CE_UPCAST                ; up = an upcast of `this` to the parent class
    mov rsi, V(m)
    LOC_RDX VA(loc)
    call ce_new
    mov V(v), rax
    mov rdx, V(ctx)
    mov rdi, [rdx+FnCtx.this_var]
    LOC_RSI VA(loc)
    call ce_var
    mov rcx, V(v)
    mov [rcx+CExpr.a], rax
    mov rax, V(self)                  ; call_function(ctx, pi->ctors[0]->decl, parent, up, NULL, true, e, NULL, NULL, 0)
    mov rax, [rax+TypeInfo.ctors]
    mov rax, [rax]
    mov rsi, [rax+Func.decl]
    mov rax, V(e)
    mov [rsp], rax
    mov qword [rsp+8], 0
    mov qword [rsp+16], 0
    mov qword [rsp+24], 0
    mov rdi, V(ctx)
    mov rdx, V(m)
    mov rcx, V(v)
    xor r8d, r8d
    mov r9d, 1
    call call_function
    mov V(c), rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .super_after
    mov rcx, [t_void]                 ; the call becomes a statement of its own
    mov [rax+CExpr.type], rcx
    mov dword [rax+CExpr.kind], CE_CALL
    mov rdi, rax
    call cs_expr
    mov rdi, V(ctx)
    mov rsi, rax
    call emit
.super_after:
    mov rdi, V(ctx)
    LOC_RSI VA(loc)
    call ctor_after_super
    xor edi, edi                      ; an empty block, of type void: ce_block({}, NULL, t_void, loc)
    xor esi, esi
    xor edx, edx
    mov rcx, [t_void]
    LOC_R8 VA(loc)
    call ce_block
    jmp .ret

    ; ---- x.name(...), Enum.Case(...), module.name(...), super.name(...)
.field:
    mov rax, V(callee)
    mov rcx, [rax+Expr.a]
    mov V(base), rcx
    mov rdx, [rax+Expr.name]
    mov V(name), rdx
    mov eax, [rcx+Expr.kind]
    cmp eax, E_SUPER
    je .super_method
    cmp eax, E_TYPENAME
    jne .not_enum_case
    mov rdx, V(callee)
    cmp dword [rdx+Expr.op], 1
    jne .receiver
    mov rdx, V(e)                     ; Enum.Case(args): construct_case(ctx, name, base->name, base->targs,
    mov eax, [rdx+Expr.nitems]        ;   base->ntargs, e->items, e->nitems, true, expected, loc)
    mov [rsp], rax
    mov qword [rsp+8], 1
    mov rax, V(expected)
    mov [rsp+16], rax
    mov rax, [VA(loc)]
    mov [rsp+24], rax
    mov eax, [VA(loc)+8]
    mov [rsp+32], rax
    mov r9, [rdx+Expr.items]
    mov rax, V(base)
    mov rdx, [rax+Expr.name]
    mov r8d, [rax+Expr.ntargs]
    mov rcx, [rax+Expr.targs]
    mov rdi, V(ctx)
    mov rsi, V(name)
    call construct_case
    jmp .ret
.not_enum_case:
    cmp eax, E_IDENT
    jne .receiver
    mov rdi, V(ctx)                   ; module.name(...): when `module` is not a local variable
    mov rsi, [rcx+Expr.name]
    xor edx, edx
    call lookup_local
    test rax, rax
    jnz .receiver
    mov dword V(is_field), 0          ; ... nor a field of `this`
    mov rax, V(ctx)
    mov V(c), rax
.field_loop:
    mov rax, V(c)
    test rax, rax
    jz .field_loop_done
    cmp qword [rax+FnCtx.this_type], 0
    je .field_next
    mov rdi, [rax+FnCtx.this_type]
    mov rcx, V(base)
    mov rsi, [rcx+Expr.name]
    xor edx, edx
    call find_field
    test rax, rax
    jz .field_next
    mov dword V(is_field), 1
.field_next:
    mov rax, V(c)
    mov rax, [rax+FnCtx.outer]
    mov V(c), rax
    jmp .field_loop
.field_loop_done:
    cmp dword V(is_field), 0
    jne .receiver
    mov rdi, V(ctx)
    mov rdi, [rdi+FnCtx.mod]
    mov rax, V(base)
    mov rsi, [rax+Expr.name]
    call mod_lookup
    test rax, rax
    jz .receiver
    cmp dword [rax+Sym.kind], SYM_MODULE
    jne .receiver
    mov rdi, [rax+Sym.module]
    mov V(ms), rdi                    ; ms->module
    mov rsi, V(name)
    call mod_lookup_own
    mov V(s), rax
    test rax, rax
    jz .module_symbol
    cmp byte [rax+Sym.imported], 0
    jne .module_hidden
    cmp dword [rax+Sym.kind], SYM_MODULE
    jne .module_symbol
.module_hidden:
    mov qword V(s), 0
.module_symbol:
    mov rax, V(s)
    test rax, rax
    jz .module_other
    cmp byte [rax+Sym.is_private], 0
    je .module_public
    mov rcx, V(name)
    mov rax, V(base)
    mov r8, [rax+Expr.name]
    ERR_AT VA(loc), "`%s` is private to the module `%s`"
    jmp .error
.module_public:
    mov ecx, [rax+Sym.kind]
    cmp ecx, SYM_FUNC
    jne .module_not_func
    mov rcx, [rax+Sym.func]
    mov V(tmp), rcx
    CALLFN V(tmp), 0, 0, 0, 0
    jmp .ret
.module_not_func:
    cmp ecx, SYM_GLOBAL
    jne .module_not_global
    mov rdi, V(ctx)
    mov rsi, [rax+Sym.global]
    xor edx, edx
    LOC_RCX VA(loc)
    call read_var
    mov rsi, rax
    mov rdi, V(ctx)
    mov rdx, V(e)
    call call_closure
    jmp .ret
.module_not_global:
    cmp ecx, SYM_TYPE
    jne .module_other
    mov rax, [rax+Sym.type]
    cmp dword [rax+TypeDecl.kind], D_CLASS
    jne .module_other
    mov rdi, V(ctx)                   ; module.Class(...)
    mov rsi, rax
    xor edx, edx
    xor ecx, ecx
    mov r8, V(e)
    mov r9, V(expected)
    call construct_class
    jmp .ret
.module_other:
    mov rax, V(callee)
    cmp dword [rax+Expr.op], 1
    jne .module_missing
    mov rdx, V(e)                     ; module.Case(args)
    mov eax, [rdx+Expr.nitems]
    mov [rsp], rax
    mov qword [rsp+8], 1
    mov rax, V(expected)
    mov [rsp+16], rax
    mov rax, [VA(loc)]
    mov [rsp+24], rax
    mov eax, [VA(loc)+8]
    mov [rsp+32], rax
    mov r9, [rdx+Expr.items]
    mov rax, V(base)
    mov rdx, [rax+Expr.name]
    mov rdi, V(ctx)
    mov rsi, V(name)
    xor ecx, ecx
    xor r8d, r8d
    call construct_case
    jmp .ret
.module_missing:
    mov rdi, V(name)                  ; the closest function of that module
    call near_start
    mov rdi, V(ms)                    ; near_syms(ms->module, 1, true)
    mov esi, 1
    mov edx, 1
    call near_syms
    call near_help
    mov r9, rax
    mov rax, V(base)
    mov rcx, [rax+Expr.name]
    mov r8, V(name)
    ERR_AT VA(loc), "the module `%s` has no function named `%s`%s"
    jmp .items_error

.receiver:                            ; an ordinary method call on a value
    mov rdi, V(ctx)
    mov rsi, V(base)
    xor edx, edx
    call place_expr
    mov rcx, V(callee)
    mov rdx, [rcx+Expr.targs]
    mov [rsp], rdx
    mov edx, [rcx+Expr.ntargs]
    mov [rsp+8], rdx
    mov rdi, V(ctx)
    mov rsi, rax
    mov rdx, V(base)
    mov rcx, V(name)
    mov r8, V(e)
    mov r9, V(expected)
    call method_call
    jmp .ret

.super_method:                        ; super.name(...): the parent's method, called without the table
    mov qword V(owner), 0
    mov rdi, V(ctx)
    LOC_RSI VA(loc)
    lea rcx, V(owner)
    call resolve_this
    mov V(self), rax
    mov rdi, V(ctx)
    LOC_RSI VA(loc)
    call ctor_this_used
    mov rcx, V(owner)
    xor eax, eax
    test rcx, rcx
    jz .parent_set
    mov rdx, [rcx+FnCtx.this_type]
    cmp dword [rdx+Type.kind], TY_CLASS
    jne .parent_set
    mov rdi, rdx
    call type_info
    mov rax, [rax+TypeInfo.parent]
.parent_set:
    mov V(m), rax
    cmp qword V(self), 0
    je .no_parent
    test rax, rax
    jnz .have_parent
.no_parent:
    ERR_AT VA(loc), "`super` can only be used in a method of a class that has a parent class"
    jmp .error
.have_parent:
    mov rdi, V(m)
    mov rsi, V(name)
    call find_method
    test rax, rax
    jnz .parent_method
    mov rdi, V(name)                  ; the closest method of the parent
    call near_start
    mov rdi, V(m)
    mov esi, 2
    call near_members
    call near_help
    mov V(help), rax
    mov rdi, V(m)
    call type_str
    mov rcx, rax
    mov r8, V(name)
    mov r9, V(help)
    ERR_AT VA(loc), "`%s` has no method named `%s`%s"
    jmp .error
.parent_method:
    mov rcx, [rax+Method.decl]
    mov V(tmp), rcx
    mov rcx, [rax+Method.owner]
    mov V(ret), rcx
    CALLFN V(tmp), V(ret), V(self), 0, 1
    jmp .ret

.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; CExpr *check_lambda(FnCtx *ctx, Expr *e, Type *expected)      rdi, rsi, rdx
;   A lambda `(T x) => body` or `x => { ... }`, checked in a context of its own (lc, a copy
;   of FnCtx made by ctx_init) against the function type expected of it, if there is one.
;   Slots: ft = the expected function type, f = the function made for the lambda, lc = its
;   FnCtx, body = its statements, ptypes = its parameter types, bad = a parameter's type is
;   unknown, want_ret = its result type when that is known beforehand, p = the Param being
;   looked at, pt = its type, v = its variable (or the body's value), r = a return statement
; ---------------------------------------------------------------------------
FRAME check_lambda
LOCAL ctx
LOCAL e
LOCAL expected
LOCAL loc, 16
LOCAL ft
LOCAL f
LOCAL lc, FnCtx_size
LOCAL body, 16
LOCAL ptypes, 512
LOCAL bad
LOCAL i
LOCAL p
LOCAL pt
LOCAL v
LOCAL want_ret
LOCAL r
check_lambda:
    ENTER 16
    mov V(ctx), rdi
    mov V(e), rsi
    COPY_LOC VA(loc), rsi+Expr.loc
    test rdx, rdx
    jz .have_expected
    cmp dword [rdx+Type.kind], TY_OPT
    jne .have_expected
    mov rdx, [rdx+Type.elem]
.have_expected:
    xor eax, eax                      ; ft = expected, when it is a function type
    test rdx, rdx
    jz .ft_set
    cmp dword [rdx+Type.kind], TY_FUNC
    jne .ft_set
    mov rax, rdx
.ft_set:
    mov V(ft), rax
    test rax, rax
    jz .shape_ok
    mov ecx, [rax+Type.nargs]
    cmp ecx, [rsi+Expr.nparams]
    je .shape_ok
    mov r9d, ecx                      ; "this lambda takes %d parameter%s, but a function taking %d is needed here"
    mov ecx, [rsi+Expr.nparams]
    SEL_S r8, ecx, rax
    ERR_AT VA(loc), "this lambda takes %d parameter%s, but a function taking %d is needed here"
    jmp .error
.shape_ok:
    mov rdi, V(ctx)
    mov rsi, V(e)
    call new_lambda_func
    mov V(f), rax
    lea rdi, V(lc)                    ; ctx_init(&lc, f, ctx->mod, ctx)
    mov rsi, rax
    mov rcx, V(ctx)
    mov rdx, [rcx+FnCtx.mod]
    call ctx_init
    mov qword V(body), 0
    mov qword [VA(body)+8], 0
    lea rax, V(body)
    mov [VA(lc)+FnCtx.out], rax
    lea rdi, V(lc)
    call push_scope
    mov rax, V(f)
    mov rsi, V(e)
    mov ecx, [rsi+Expr.nparams]
    mov [rax+Func.nparams], rcx
    lea edi, [rcx+1]
    shl rdi, 3
    call xalloc
    mov rcx, V(f)
    mov [rcx+Func.params], rax
    mov rsi, V(e)
    cmp dword [rsi+Expr.nparams], 64
    jle .params_ok
    ERR_AT VA(loc), "too many parameters"
    jmp .error
.params_ok:
    mov dword V(bad), 0
    mov dword V(i), 0
.params:
    mov eax, V(i)
    mov rsi, V(e)
    cmp eax, [rsi+Expr.nparams]
    jge .params_done
    imul rax, rax, Param_size
    add rax, [rsi+Expr.params]
    mov V(p), rax
    mov rcx, [rax+Param.type]
    test rcx, rcx
    jz .untyped
    mov rax, V(ctx)                   ; written: pt = resolve_type(ctx->mod, ctx->tbinds, p->type)
    mov rdi, [rax+FnCtx.mod]
    mov rsi, [rax+FnCtx.tbinds]
    mov rdx, rcx
    call resolve_type
    mov V(pt), rax
    jmp .have_pt
.untyped:
    cmp qword V(ft), 0                ; else from the expected function type, when that is known
    je .unknown_type
    mov rcx, V(ft)
    mov eax, V(i)
    mov rcx, [rcx+Type.args]
    mov rdi, [rcx+rax*8]
    call type_has_param
    test al, al
    jnz .unknown_type
    mov rcx, V(ft)
    mov eax, V(i)
    mov rcx, [rcx+Type.args]
    mov rax, [rcx+rax*8]
    mov V(pt), rax
    jmp .have_pt
.unknown_type:
    cmp dword [refused_calls], 0      ; (not asked of a lambda in the arguments of a refused call)
    jne .unknown_told
    mov rax, V(p)
    mov rcx, [rax+Param.name]
    mov r8, rcx
    ERR_AT rax+Param.loc, "cannot work out the type of the parameter `%s`", 10, "help: write it, as in `(int %s) => ...`"
.unknown_told:
    mov rax, [t_error]
    mov V(pt), rax
    mov dword V(bad), 1
.have_pt:
    cmp qword V(ft), 0                ; a written type must be the one the context needs
    je .pt_checked
    mov rax, V(p)
    cmp qword [rax+Param.type], 0
    je .pt_checked
    mov rcx, V(ft)
    mov edx, V(i)
    mov rcx, [rcx+Type.args]
    mov rdi, [rcx+rdx*8]
    mov rsi, V(pt)
    cmp rsi, rdi
    je .pt_checked
    call type_has_param
    test al, al
    jnz .pt_checked
    mov rax, V(pt)
    cmp dword [rax+Type.kind], TY_ERROR
    je .pt_checked
    mov rdi, rax
    call type_str
    mov V(v), rax
    mov rcx, V(ft)
    mov edx, V(i)
    mov rcx, [rcx+Type.args]
    mov rdi, [rcx+rdx*8]
    call type_str
    mov r9, rax
    mov r8, V(v)
    mov rax, V(p)
    mov rcx, [rax+Param.name]
    ERR_AT rax+Param.loc, "the parameter `%s` is `%s`, but a function taking `%s` is needed here"
    mov dword V(bad), 1
.pt_checked:
    mov eax, V(i)
    mov rcx, V(pt)
    mov [VA(ptypes)+rax*8], rcx
    mov rax, V(p)                     ; check_name_free(&lc, p->name, p->loc)
    lea rdi, V(lc)
    mov rsi, [rax+Param.name]
    LOC_RDX rax+Param.loc
    call check_name_free
    mov edi, CVar_size                ; v = a new variable for the parameter
    call xalloc
    mov V(v), rax
    mov rdx, V(p)
    mov rcx, [rdx+Param.name]
    mov [rax+CVar.name], rcx
    mov rcx, V(pt)
    mov [rax+CVar.type], rcx
    mov r10, rax
    COPY_LOC r10+CVar.loc, rdx+Param.loc
    call next_id
    mov rcx, V(v)
    mov [rcx+CVar.id], eax
    mov rdx, V(f)
    mov [rcx+CVar.fn], rdx
    mov byte [rcx+CVar.is_param], 1
    mov byte [rcx+CVar.is_fixed], 1
    mov byte [rcx+CVar.has_init], 1
    mov byte [rcx+CVar.used], 1
    mov dword [rcx+CVar.da], -1
    mov rdx, V(p)                     ; cname = name is "_" ? "u_<id>" : "v_<name>"
    mov rdi, [rdx+Param.name]
    LSTR rsi, "_"
    call strcmp
    test eax, eax
    jnz .named_param
    mov rax, V(v)
    mov esi, [rax+CVar.id]
    LSTR rdi, "u_%d"
    jmp .make_cname
.named_param:
    mov rax, V(p)
    mov rsi, [rax+Param.name]
    LSTR rdi, "v_%s"
.make_cname:
    xor eax, eax
    call xfmt
    mov rcx, V(v)
    mov [rcx+CVar.cname], rax
    mov eax, V(i)                     ; f->params[i] = v; and into the lambda's scope
    mov rdx, V(f)
    mov rdx, [rdx+Func.params]
    mov [rdx+rax*8], rcx
    mov rax, [VA(lc)+FnCtx.scope]
    lea rdi, [rax+Scope.vars]
    mov rsi, rcx
    call vec_push8
    inc dword V(i)
    jmp .params
.params_done:
    mov qword V(want_ret), 0          ; the result type, when the context fixes it
    mov rax, V(ft)
    test rax, rax
    jz .ret_set
    mov rdi, [rax+Type.ret]
    call type_has_param
    test al, al
    jnz .ret_set
    mov rax, V(ft)
    mov rax, [rax+Type.ret]
    mov V(want_ret), rax
.ret_set:
    mov rax, V(want_ret)
    test rax, rax
    jz .ret_unknown
    mov [VA(lc)+FnCtx.ret_type], rax
    jmp .ret_done
.ret_unknown:
    mov byte [VA(lc)+FnCtx.ret_unknown], 1
.ret_done:
    cmp dword V(bad), 0
    je .body
    lea rdi, V(lc)
    call pop_scope
    jmp .error

.body:
    mov rax, V(e)
    mov rsi, [rax+Expr.body_expr]
    test rsi, rsi
    jz .block_body
    mov rax, V(want_ret)
    cmp rax, [t_void]
    jne .value_body
    lea rdi, V(lc)                    ; a lambda with no result: the value is dropped
    xor edx, edx
    call check_expr
    mov V(v), rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .body_done
    mov rdi, rax
    call cs_expr
    lea rdi, V(body)
    mov rsi, rax
    call vec_push8
    jmp .body_done
.value_body:
    lea rdi, V(lc)
    mov rdx, V(want_ret)
    call check_expr
    mov V(v), rax
    cmp qword V(want_ret), 0
    je .result_open
    mov r11, V(e)                     ; v = coerce(&lc, v, want_ret, e->body_expr->loc, "the lambda's result")
    mov r11, [r11+Expr.body_expr]
    lea rdi, V(lc)
    mov rsi, rax
    mov rdx, V(want_ret)
    LOC_RCX r11+Expr.loc
    LSTR r9, "the lambda's result"
    call coerce
    mov V(v), rax
    jmp .have_value
.result_open:                         ; the result type is whatever the body has
    mov rcx, [rax+CExpr.type]
    mov edx, [rcx+Type.kind]
    cmp edx, TY_NONE
    je .value_unknown
    cmp edx, TY_EMPTY_LIST
    je .value_unknown
    cmp edx, TY_EMPTY_BRACES
    jne .value_known
.value_unknown:
    mov rax, V(e)
    mov rax, [rax+Expr.body_expr]
    ERR_AT rax+Expr.loc, "cannot work out what this lambda gives back", 10, "help: write out the types where it is used"
    CE_ERROR VA(loc)
    mov V(v), rax
.value_known:
    mov rax, V(v)
    mov rcx, [rax+CExpr.type]
    mov [VA(lc)+FnCtx.ret_type], rcx
    mov byte [VA(lc)+FnCtx.ret_unknown], 0
.have_value:
    mov rax, V(v)
    mov rcx, [rax+CExpr.type]
    cmp rcx, [t_void]
    jne .return_value
    mov rdi, rax
    call cs_expr
    lea rdi, V(body)
    mov rsi, rax
    call vec_push8
    jmp .body_done
.return_value:
    mov edi, CS_RETURN
    LOC_RSI VA(loc)
    call cs_new
    mov rcx, V(v)
    mov [rax+CStmt.e], rcx
    lea rdi, V(body)
    mov rsi, rax
    call vec_push8
    jmp .body_done
.block_body:
    mov dword V(i), 0
.stmts:
    mov eax, V(i)
    mov rcx, V(e)
    mov rcx, [rcx+Expr.body_block]
    cmp eax, [rcx+Stmt.nstmts]
    jge .stmts_done
    mov rdx, [rcx+Stmt.stmts]
    mov rsi, [rdx+rax*8]
    lea rdi, V(lc)
    call check_stmt
    inc dword V(i)
    jmp .stmts
.stmts_done:
    cmp byte [VA(lc)+FnCtx.ret_unknown], 0
    je .ret_known
    mov rax, [t_void]
    mov [VA(lc)+FnCtx.ret_type], rax
    mov byte [VA(lc)+FnCtx.ret_unknown], 0
.ret_known:
    mov rax, [VA(lc)+FnCtx.ret_type]
    cmp rax, [t_void]
    je .body_done
    cmp dword [rax+Type.kind], TY_ERROR
    je .body_done
    cmp byte [VA(lc)+FnCtx.flow+Flow.dead], 0
    jne .body_done
    mov rdi, rax
    call type_str
    mov rcx, rax
    mov rax, V(e)
    mov rax, [rax+Expr.body_block]
    ERR_AT rax+Stmt.end_loc, "this lambda returns `%s`, but this point can be reached without returning a value"
.body_done:
    lea rdi, V(lc)
    call pop_scope
    mov rax, [VA(lc)+FnCtx.ret_type]  ; f->ret = lc.ret_type ? lc.ret_type : t_void
    test rax, rax
    jnz .have_ret
    mov rax, [t_void]
.have_ret:
    mov rcx, V(f)
    mov [rcx+Func.ret], rax
    lea rdi, V(ptypes)                ; f->ftype = type_func(ptypes, e->nparams, f->ret)
    mov rsi, V(e)
    mov esi, [rsi+Expr.nparams]
    mov rdx, rax
    call type_func
    mov rcx, V(f)
    mov [rcx+Func.ftype], rax
    mov rax, [VA(body)]
    mov [rcx+Func.body], rax
    mov eax, [VA(body)+8]
    mov [rcx+Func.nbody], eax
    mov rax, [VA(lc)+FnCtx.cap_inner]
    mov [rcx+Func.captures], rax
    mov eax, [VA(lc)+FnCtx.cap_inner+8]
    mov [rcx+Func.ncaptures], eax
    lea rdi, [all_funcs]
    mov rsi, rcx
    call vec_push8
    mov edi, CE_CLOSURE
    mov rsi, V(f)
    mov rsi, [rsi+Func.ftype]
    LOC_RDX VA(loc)
    call ce_new
    mov rcx, V(f)
    mov [rax+CExpr.fn], rcx
    mov ecx, [VA(lc)+FnCtx.cap_init+8]
    mov [rax+CExpr.nargs], ecx
    mov rcx, [VA(lc)+FnCtx.cap_init]
    mov [rax+CExpr.args], rcx
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; void comp_body(FnCtx *ctx, void *arg)                   rdi = ctx, rsi = arg (a CompState)
;   The innermost part of a comprehension clause, called by lower_forin for the body of the
;   loop over clause st->k: the `if` of the clause guards what follows; the last clause adds
;   the element (or key and value) to the result; an earlier one starts the loop of the next.
;   Slots: st = the state, e = the comprehension, cl = the clause, target = the statements
;   that were being written, guarded = those under the clause's `if`, cond = its condition,
;   mark = number of narrowings at the start, inner = a copy of the state for the next
;   clause, loopv = statements of the next clause's loop, key/val = the checked element,
;   kt/vt = their types, rt = the type of the result
; ---------------------------------------------------------------------------
FRAME comp_body
LOCAL ctx
LOCAL st
LOCAL e
LOCAL cl
LOCAL loc, 16
LOCAL target
LOCAL guarded, 16
LOCAL cond
LOCAL mark
LOCAL inner, CompState_size
LOCAL loopv, 16
LOCAL save
LOCAL b
LOCAL key
LOCAL val
LOCAL kt
LOCAL vt
LOCAL rt
LOCAL ov
LOCAL ia, 24
comp_body:
    ENTER 16
    mov V(ctx), rdi
    mov V(st), rsi
    mov rax, [rsi+CompState.e]
    mov V(e), rax
    mov rdx, rax
    COPY_LOC VA(loc), rdx+Expr.loc
    mov rax, V(e)
    mov rcx, [rax+Expr.comps]         ; cl = &e->comps[st->k]
    mov edx, [rsi+CompState.k]
    imul rdx, rdx, CompClause_size
    add rcx, rdx
    mov V(cl), rcx
    mov rdx, [rdi+FnCtx.out]
    mov V(target), rdx
    mov qword V(guarded), 0
    mov qword [VA(guarded)+8], 0
    mov qword V(cond), 0
    mov edx, [rdi+FnCtx.narrows+VEC_len]
    mov V(mark), rdx
    cmp qword [rcx+CompClause.cond], 0
    je .no_cond
    mov rsi, [rcx+CompClause.cond]    ; cond = check_cond(ctx, cl->cond, "the condition after `if`")
    LSTR rdx, "the condition after `if`"
    call check_cond
    mov V(cond), rax
    mov rcx, V(cl)
    mov rdi, V(ctx)
    mov rsi, [rcx+CompClause.cond]
    mov edx, 1
    call narrow_from_cond
    mov rdi, V(ctx)
    lea rax, V(guarded)
    mov [rdi+FnCtx.out], rax
.no_cond:
    mov rsi, V(st)
    mov rax, V(e)
    mov ecx, [rsi+CompState.k]
    inc ecx
    cmp ecx, [rax+Expr.ncomps]
    jge .last_clause

    ; ---- not the last clause: the loop of the next clause, inside this one
    mov rdx, rsi                      ; inner = *st; inner.k = st->k + 1
    lea rdi, V(inner)
    mov ecx, CompState_size / 8
.copy_state:
    mov rax, [rdx]
    mov [rdi], rax
    add rdx, 8
    add rdi, 8
    dec ecx
    jnz .copy_state
    mov rsi, V(st)
    mov ecx, [rsi+CompState.k]
    inc ecx
    mov [VA(inner)+CompState.k], ecx
    mov qword V(loopv), 0
    mov qword [VA(loopv)+8], 0
    mov rdi, V(ctx)
    mov rax, [rdi+FnCtx.out]
    mov V(save), rax
    lea rax, V(loopv)
    mov [rdi+FnCtx.out], rax
    mov rax, V(e)                     ; lower_forin(ctx, &nc->vars, nc->iter, false, loc, comp_body, &inner)
    mov rax, [rax+Expr.comps]
    mov ecx, [VA(inner)+CompState.k]
    imul rcx, rcx, CompClause_size
    add rax, rcx
    lea rcx, [comp_body]
    mov [rsp], rcx
    lea rcx, V(inner)
    mov [rsp+8], rcx
    mov rdi, V(ctx)
    mov rsi, rax
    mov rdx, [rax+CompClause.iter]
    xor ecx, ecx
    LOC_R8 VA(loc)
    call lower_forin
    mov rdi, V(ctx)
    mov rax, V(save)
    mov [rdi+FnCtx.out], rax
    mov edi, CS_BLOCK
    LOC_RSI VA(loc)
    call cs_new
    mov V(b), rax
    mov rcx, [VA(loopv)]
    mov [rax+CStmt.body], rcx
    mov ecx, [VA(loopv)+8]
    mov [rax+CStmt.nbody], ecx
    mov rdi, V(ctx)
    mov rsi, rax
    call emit
    mov rsi, V(st)
    cmp byte [VA(inner)+CompState.failed], 0
    je .inner_ok
    mov byte [rsi+CompState.failed], 1
.inner_ok:
    mov rax, [VA(inner)+CompState.out]   ; st->out->type = inner.out->type
    mov rax, [rax+CVar.type]
    mov rcx, [rsi+CompState.out]
    mov [rcx+CVar.type], rax
    jmp .clause_done

    ; ---- the last clause: add the element
.last_clause:
    mov rax, V(e)                     ; key = check_expr(ctx, e->a, st->want_elem)
    mov rsi, [rax+Expr.a]
    mov rdx, V(st)
    mov rdx, [rdx+CompState.want_elem]
    mov rdi, V(ctx)
    call check_expr
    mov V(key), rax
    mov rdx, V(st)
    cmp qword [rdx+CompState.want_elem], 0
    je .key_done
    mov r11, V(e)                     ; key = coerce(ctx, key, want_elem, e->a->loc, "the key"/"the element")
    mov r11, [r11+Expr.a]
    mov rdi, V(ctx)
    mov rsi, rax
    mov rdx, [rdx+CompState.want_elem]
    LOC_RCX r11+Expr.loc
    mov rax, V(e)
    LSTR r9, "the element"
    LSTR r10, "the key"
    cmp dword [rax+Expr.brace_kind], 1
    cmove r9, r10
    call coerce
    mov V(key), rax
.key_done:
    mov qword V(val), 0
    mov rax, V(e)
    cmp dword [rax+Expr.brace_kind], 1
    jne .value_done
    mov rsi, [rax+Expr.b]             ; val = check_expr(ctx, e->b, st->want_val)
    mov rdx, V(st)
    mov rdx, [rdx+CompState.want_val]
    mov rdi, V(ctx)
    call check_expr
    mov V(val), rax
    mov rdx, V(st)
    cmp qword [rdx+CompState.want_val], 0
    je .value_done
    mov r11, V(e)
    mov r11, [r11+Expr.b]
    mov rdi, V(ctx)
    mov rsi, rax
    mov rdx, [rdx+CompState.want_val]
    LOC_RCX r11+Expr.loc
    LSTR r9, "the value"
    call coerce
    mov V(val), rax
.value_done:
    mov rax, V(key)
    mov rax, [rax+CExpr.type]
    mov V(kt), rax
    mov qword V(vt), 0
    mov rcx, V(val)
    test rcx, rcx
    jz .types_known
    mov rcx, [rcx+CExpr.type]
    mov V(vt), rcx
.types_known:
    mov rsi, V(st)
    cmp dword [rax+Type.kind], TY_ERROR
    je .failed
    mov rcx, V(vt)
    test rcx, rcx
    jz .check_unknown
    cmp dword [rcx+Type.kind], TY_ERROR
    je .failed
.check_unknown:
    mov edx, [rax+Type.kind]          ; a key (or value) that says nothing about its type
    cmp edx, TY_NONE
    je .unknown
    cmp edx, TY_EMPTY_LIST
    je .unknown
    cmp edx, TY_EMPTY_BRACES
    je .unknown
    cmp rax, [t_void]
    je .unknown
    test rcx, rcx
    jz .known
    mov edx, [rcx+Type.kind]
    cmp edx, TY_NONE
    je .unknown
    cmp edx, TY_EMPTY_LIST
    je .unknown
    cmp edx, TY_EMPTY_BRACES
    je .unknown
    cmp rcx, [t_void]
    jne .known
.unknown:
    mov rax, V(e)
    mov rax, [rax+Expr.a]
    ERR_AT rax+Expr.loc, "cannot work out what this comprehension holds", 10, "help: write the variable's type"
    jmp .failed
.known:
    mov rax, V(e)
    cmp dword [rax+Expr.brace_kind], 0
    je .element_ok
    mov rdi, V(kt)
    call type_is_hashable
    test al, al
    jnz .element_ok
    mov rdi, V(kt)
    call type_str
    mov rcx, rax
    mov rax, V(e)
    LSTR r8, "set element"
    LSTR rdx, "map key"
    cmp dword [rax+Expr.brace_kind], 1
    cmove r8, rdx
    mov rax, [rax+Expr.a]
    ERR_AT rax+Expr.loc, "`%s` cannot be a %s"
.failed:
    mov rsi, V(st)
    mov byte [rsi+CompState.failed], 1
    jmp .clause_done
.element_ok:
    mov rdi, V(kt)                    ; rt = list<kt>, map<kt, vt> or set<kt>
    mov rax, V(e)
    mov eax, [rax+Expr.brace_kind]
    test eax, eax
    jz .rt_list
    cmp eax, 1
    je .rt_map
    call type_set
    jmp .rt_done
.rt_list:
    call type_list
    jmp .rt_done
.rt_map:
    mov rsi, V(vt)
    call type_map
.rt_done:
    mov V(rt), rax
    mov rsi, V(st)
    mov rcx, [rsi+CompState.out]
    mov [rcx+CVar.type], rax
    mov rcx, [rsi+CompState.init]
    mov [rcx+CExpr.type], rax
    mov rdi, [rsi+CompState.out]      ; ov = ce_var(st->out, loc)
    LOC_RSI VA(loc)
    call ce_var
    mov V(ov), rax
    mov rax, V(e)
    mov eax, [rax+Expr.brace_kind]
    test eax, eax
    jnz .not_list
    INTR I_LIST_PUSH, [t_void], VA(loc), 2, V(ov), V(key)
    jmp .push_done
.not_list:
    cmp eax, 2
    jne .is_map
    INTR I_SET_ADD, [t_void], VA(loc), 2, V(ov), V(key)
    jmp .push_done
.is_map:
    INTR I_MAP_SET, [t_void], VA(loc), 3, V(ov), V(key), V(val)
.push_done:
    mov rdi, rax
    call cs_expr
    mov rdi, V(ctx)
    mov rsi, rax
    call emit

    ; ---- the clause's `if`: what was written under it goes into an `if` statement
.clause_done:
    mov rcx, V(cl)
    cmp qword [rcx+CompClause.cond], 0
    je .done
    mov rdi, V(ctx)
    mov esi, V(mark)
    call pop_narrows
    mov rdi, V(ctx)
    mov rax, V(target)
    mov [rdi+FnCtx.out], rax
    mov edi, CS_IF
    LOC_RSI VA(loc)
    call cs_new
    mov V(b), rax
    mov rcx, V(cond)
    mov [rax+CStmt.e], rcx
    mov rcx, [VA(guarded)]
    mov [rax+CStmt.body], rcx
    mov ecx, [VA(guarded)+8]
    mov [rax+CStmt.nbody], ecx
    mov rdi, V(ctx)
    mov rsi, rax
    call emit
.done:
    LEAVE

; ---------------------------------------------------------------------------
; CExpr *check_comp(FnCtx *ctx, Expr *e, Type *expected)       rdi, rsi, rdx
;   A comprehension `[x for ... if ...]`, `{k: v for ...}`, `{x for ...}`: a block that makes
;   the result in a temporary and fills it in loops (lower_forin does each `for`, comp_body
;   what is inside).
;   Slots: st = the CompState, sv = the statements of the block, save = ctx->out on entry,
;   dead = ctx->flow.dead on entry, loopv = the statements of the first loop
; ---------------------------------------------------------------------------
FRAME check_comp
LOCAL ctx
LOCAL e
LOCAL expected
LOCAL loc, 16
LOCAL st, CompState_size
LOCAL sv, 16
LOCAL save
LOCAL dead
LOCAL loopv, 16
LOCAL b
check_comp:
    ENTER 16
    mov V(ctx), rdi
    mov V(e), rsi
    COPY_LOC VA(loc), rsi+Expr.loc
    test rdx, rdx                     ; expected without its `?`
    jz .have_expected
    cmp dword [rdx+Type.kind], TY_OPT
    jne .have_expected
    mov rdx, [rdx+Type.elem]
.have_expected:
    xor eax, eax                      ; st = {0}; st.e = e
    mov [VA(st)], rax
    mov [VA(st)+8], rax
    mov [VA(st)+16], rax
    mov [VA(st)+24], rax
    mov [VA(st)+32], rax
    mov [VA(st)+40], rax
    mov [VA(st)+48], rax
    mov [VA(st)+CompState.e], rsi
    test rdx, rdx
    jz .expected_done
    mov ecx, [rsi+Expr.brace_kind]
    mov eax, [rdx+Type.kind]
    test ecx, ecx
    jnz .not_list
    cmp eax, TY_LIST
    jne .expected_done
    mov rax, [rdx+Type.elem]
    mov [VA(st)+CompState.want_elem], rax
    jmp .expected_done
.not_list:
    cmp ecx, 1
    jne .not_map
    cmp eax, TY_MAP
    jne .expected_done
    mov rax, [rdx+Type.elem]
    mov [VA(st)+CompState.want_elem], rax
    mov rax, [rdx+Type.val]
    mov [VA(st)+CompState.want_val], rax
    jmp .expected_done
.not_map:
    cmp ecx, 2
    jne .expected_done
    cmp eax, TY_SET
    jne .expected_done
    mov rax, [rdx+Type.elem]
    mov [VA(st)+CompState.want_elem], rax
.expected_done:
    mov qword V(sv), 0
    mov qword [VA(sv)+8], 0
    mov rdi, V(ctx)
    mov rax, [rdi+FnCtx.out]
    mov V(save), rax
    movzx eax, byte [rdi+FnCtx.flow+Flow.dead]
    mov V(dead), rax
    lea rax, V(sv)
    mov [rdi+FnCtx.out], rax
    call push_scope
    mov rdi, V(ctx)                   ; st.out = new_tmp(ctx, t_error)
    mov rsi, [t_error]
    call new_tmp
    mov [VA(st)+CompState.out], rax
    mov rax, V(e)                     ; st.init = ce_new(list/map/set, t_error, loc)
    mov ecx, [rax+Expr.brace_kind]
    mov edi, CE_LIST
    mov edx, CE_MAP
    mov esi, CE_SET
    cmp ecx, 1
    cmove edi, edx
    cmp ecx, 1
    jle .kind_set
    mov edi, esi
.kind_set:
    mov rsi, [t_error]
    LOC_RDX VA(loc)
    call ce_new
    mov [VA(st)+CompState.init], rax
    mov rdi, [VA(st)+CompState.out]   ; emit(ctx, cs_let(st.out, st.init, loc))
    mov rsi, rax
    LOC_RDX VA(loc)
    call cs_let
    mov rdi, V(ctx)
    mov rsi, rax
    call emit
    mov qword V(loopv), 0
    mov qword [VA(loopv)+8], 0
    mov rdi, V(ctx)
    lea rax, V(loopv)
    mov [rdi+FnCtx.out], rax
    mov rax, V(e)                     ; lower_forin(ctx, &e->comps[0].vars, e->comps[0].iter, false, loc,
    mov rsi, [rax+Expr.comps]         ;   comp_body, &st)
    mov rdx, [rsi+CompClause.iter]
    xor ecx, ecx
    LOC_R8 VA(loc)
    lea rax, [comp_body]
    mov [rsp], rax
    lea rax, V(st)
    mov [rsp+8], rax
    call lower_forin
    mov rdi, V(ctx)
    lea rax, V(sv)
    mov [rdi+FnCtx.out], rax
    mov edi, CS_BLOCK
    LOC_RSI VA(loc)
    call cs_new
    mov V(b), rax
    mov rcx, [VA(loopv)]
    mov [rax+CStmt.body], rcx
    mov ecx, [VA(loopv)+8]
    mov [rax+CStmt.nbody], ecx
    mov rdi, V(ctx)
    mov rsi, rax
    call emit
    mov rdi, V(ctx)
    call pop_scope
    mov rdi, V(ctx)
    mov rax, V(save)
    mov [rdi+FnCtx.out], rax
    mov rax, V(dead)
    mov [rdi+FnCtx.flow+Flow.dead], al
    cmp byte [VA(st)+CompState.failed], 0
    jne .failed
    mov rax, [VA(st)+CompState.out]
    mov rax, [rax+CVar.type]
    cmp dword [rax+Type.kind], TY_ERROR
    jne .make_block
    cmp dword [error_count], 0        ; (a failure that told nothing yet is told now)
    jne .failed
    ERR_AT VA(loc), "cannot work out what this comprehension holds"
.failed:
    CE_ERROR VA(loc)
    jmp .ret
.make_block:
    mov rdi, [VA(st)+CompState.out]   ; ce_block(sv, ce_var(st.out, loc), st.out->type, loc)
    LOC_RSI VA(loc)
    call ce_var
    mov rdx, rax
    mov rcx, [VA(st)+CompState.out]
    mov rcx, [rcx+CVar.type]
    mov rdi, [VA(sv)]
    mov rsi, [VA(sv)+8]
    LOC_R8 VA(loc)
    call ce_block
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; CExpr *check_try(FnCtx *ctx, Expr *e)                      rdi = ctx, rsi = e
;   `try e`: e must be a Result; its failure is returned from the enclosing function (which
;   must return a Result with the same failure type), its success is the value. Builds
;       { let t = e; if (tag(t) == 1) return Err(t.error); } t.value
;   Slots: v = the checked operand, rs = the symbol of `Result`, rt = the function's result
;   type, sv = the statements of the block, t = the temporary, tag/errv/mk/okv = the parts
; ---------------------------------------------------------------------------
FRAME check_try
LOCAL ctx
LOCAL e
LOCAL loc, 16
LOCAL v
LOCAL rs
LOCAL rt
LOCAL sv, 16
LOCAL t
LOCAL tag
LOCAL c
LOCAL errv
LOCAL mk
LOCAL r
LOCAL okv
check_try:
    ENTER 16
    mov V(ctx), rdi
    mov V(e), rsi
    COPY_LOC VA(loc), rsi+Expr.loc
    mov rsi, [rsi+Expr.a]
    xor edx, edx
    call check_expr
    mov V(v), rax
    mov rcx, [rax+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret
    xor eax, eax                      ; rs = prelude ? mod_lookup_own(prelude, intern("Result")) : NULL
    cmp qword [prelude], 0
    je .have_rs
    LSTR rdi, "Result"
    call intern
    mov rsi, rax
    mov rdi, [prelude]
    call mod_lookup_own
.have_rs:
    mov V(rs), rax
    test rax, rax
    jz .not_result
    mov rcx, V(v)
    mov rcx, [rcx+CExpr.type]
    cmp dword [rcx+Type.kind], TY_ENUM
    jne .not_result
    mov rdx, [rax+Sym.type]
    cmp [rcx+Type.decl], rdx
    je .is_result
.not_result:
    mov rax, V(v)
    mov rdi, [rax+CExpr.type]
    call type_str
    mov rcx, rax
    ERR_AT VA(loc), "`try` works on a `Result`, but this is `%s`"
    jmp .error
.is_result:
    mov rax, V(ctx)
    mov rcx, [rax+FnCtx.ret_type]
    mov V(rt), rcx
    cmp byte [rax+FnCtx.ret_unknown], 0
    jne .not_in_result
    test rcx, rcx
    jz .not_in_result
    cmp dword [rcx+Type.kind], TY_ENUM
    jne .not_in_result
    mov rdx, V(rs)
    mov rdx, [rdx+Sym.type]
    cmp [rcx+Type.decl], rdx
    je .in_result
.not_in_result:
    ERR_AT VA(loc), "`try` can only be used in a function that returns a `Result`", 10, "note: `try` passes a failure back to the caller", 10, "help: make this function return a `Result`, or take the value apart with `case`"
    jmp .error
.in_result:
    mov rax, V(v)
    mov rax, [rax+CExpr.type]
    mov rax, [rax+Type.args]
    mov rax, [rax+8]                  ; the operand's failure type
    mov rcx, V(rt)
    mov rcx, [rcx+Type.args]
    mov rcx, [rcx+8]                  ; the function's
    cmp rax, rcx
    je .same_failure
    mov rdi, rax
    call type_str
    mov V(t), rax
    mov rax, V(rt)
    mov rax, [rax+Type.args]
    mov rdi, [rax+8]
    call type_str
    mov r8, rax
    mov rcx, V(t)
    ERR_AT VA(loc), "`try` would pass on a failure of type `%s`, but this function's failures are `%s`"
    jmp .error
.same_failure:
    mov qword V(sv), 0
    mov qword [VA(sv)+8], 0
    mov rax, V(v)                     ; t = new_tmp(ctx, v->type); let t = v
    mov rdi, V(ctx)
    mov rsi, [rax+CExpr.type]
    call new_tmp
    mov V(t), rax
    mov rdi, rax
    mov rsi, V(v)
    LOC_RDX VA(loc)
    call cs_let
    lea rdi, V(sv)
    mov rsi, rax
    call vec_push8
    mov edi, CE_ENUM_TAG              ; tag = the case number of t
    mov rsi, [t_int]
    LOC_RDX VA(loc)
    call ce_new
    mov V(tag), rax
    mov rdi, V(t)
    LOC_RSI VA(loc)
    call ce_var
    mov rcx, V(tag)
    mov [rcx+CExpr.a], rax
    mov edi, CS_IF
    LOC_RSI VA(loc)
    call cs_new
    mov V(c), rax
    xor edi, edi                      ; c->e = ce_cmp(OP_EQ, tag, ce_int(1, t_int, loc), loc)
    mov edi, 1
    mov rsi, [t_int]
    LOC_RDX VA(loc)
    call ce_int
    mov edi, OP_EQ
    mov rsi, V(tag)
    mov rdx, rax
    LOC_RCX VA(loc)
    call ce_cmp
    mov rcx, V(c)
    mov [rcx+CStmt.e], rax
    mov rax, V(v)                     ; errv = the failure of t
    mov rax, [rax+CExpr.type]
    mov rax, [rax+Type.args]
    mov rsi, [rax+8]
    mov edi, CE_ENUM_GET
    LOC_RDX VA(loc)
    call ce_new
    mov V(errv), rax
    mov rdi, V(t)
    LOC_RSI VA(loc)
    call ce_var
    mov rcx, V(errv)
    mov [rcx+CExpr.a], rax
    mov dword [rcx+CExpr.index], 1
    mov dword [rcx+CExpr.index2], 0
    mov edi, CE_ENUM                  ; mk = Err(errv), of the function's result type
    mov rsi, V(rt)
    LOC_RDX VA(loc)
    call ce_new
    mov V(mk), rax
    mov dword [rax+CExpr.index], 1
    mov dword [rax+CExpr.nargs], 1
    mov edi, 8
    call xalloc
    mov rcx, V(mk)
    mov [rcx+CExpr.args], rax
    mov rdx, V(errv)
    mov [rax], rdx
    mov edi, CS_RETURN
    LOC_RSI VA(loc)
    call cs_new
    mov V(r), rax
    mov rcx, V(mk)
    mov [rax+CStmt.e], rcx
    mov edi, 8
    call xalloc
    mov rcx, V(c)
    mov [rcx+CStmt.body], rax
    mov rdx, V(r)
    mov [rax], rdx
    mov dword [rcx+CStmt.nbody], 1
    lea rdi, V(sv)
    mov rsi, rcx
    call vec_push8
    mov rax, V(v)                     ; okv = the value of t
    mov rax, [rax+CExpr.type]
    mov rax, [rax+Type.args]
    mov rsi, [rax]
    mov edi, CE_ENUM_GET
    LOC_RDX VA(loc)
    call ce_new
    mov V(okv), rax
    mov rdi, V(t)
    LOC_RSI VA(loc)
    call ce_var
    mov rcx, V(okv)
    mov [rcx+CExpr.a], rax
    mov dword [rcx+CExpr.index], 0
    mov dword [rcx+CExpr.index2], 0
    mov rdi, [VA(sv)]                 ; ce_block(sv, okv, okv->type, loc)
    mov rsi, [VA(sv)+8]
    mov rdx, rcx
    mov rcx, [rcx+CExpr.type]
    LOC_R8 VA(loc)
    call ce_block
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE

; ---------------------------------------------------------------------------
; CExpr *check_conv(FnCtx *ctx, Expr *e)                     rdi = ctx, rsi = e
;   `T(x)` for a built-in type T: text of anything, a conversion between numbers and chars.
;   Slots: to = the target type, a = the operand, from = its type, lit = the operand as a
;   literal of the target type, c = the conversion
; ---------------------------------------------------------------------------
FRAME check_conv
LOCAL ctx
LOCAL e
LOCAL loc, 16
LOCAL to
LOCAL a
LOCAL from
LOCAL lit
LOCAL ok
check_conv:
    ENTER 16
    mov V(ctx), rdi
    mov V(e), rsi
    COPY_LOC VA(loc), rsi+Expr.loc
    mov rax, V(ctx)
    mov rdi, [rax+FnCtx.mod]
    mov rsi, [rax+FnCtx.tbinds]
    mov rdx, V(e)
    mov rdx, [rdx+Expr.texpr]
    call resolve_type
    mov V(to), rax
    mov rdi, rax                      ; a = check_expr(ctx, e->a, type_is_number(to) ? to : NULL)
    call type_is_number
    xor edx, edx
    test al, al
    jz .operand
    mov rdx, V(to)
.operand:
    mov rax, V(e)
    mov rsi, [rax+Expr.a]
    mov rdi, V(ctx)
    call check_expr
    mov V(a), rax
    mov rcx, [rax+CExpr.type]
    mov V(from), rcx
    cmp dword [rcx+Type.kind], TY_ERROR
    je .ret
    mov rax, V(to)
    cmp rax, [t_string]
    jne .not_text
    cmp rcx, [t_void]
    jne .text
    ERR_AT VA(loc), "this gives no value to convert"
    jmp .error
.text:
    COERCE_UNKNOWN
    mov rdi, V(ctx)
    mov rsi, V(a)
    LOC_RDX VA(loc)
    call show_expr
    jmp .ret
.not_text:
    cmp rcx, rax                      ; the same type: nothing to do
    jne .convert
    mov rax, V(a)
    jmp .ret
.convert:
    cmp dword [rcx+Type.kind], TY_PY  ; from Python
    jne .not_py
    mov rdi, rax
    call type_is_number
    test al, al
    jnz .from_py
    mov rax, V(to)
    cmp rax, [t_bool]
    je .from_py
    cmp rax, [t_char]
    jne .not_py
.from_py:
    mov rdi, V(ctx)
    mov rsi, V(a)
    mov rdx, V(to)
    call py_coerce
    jmp .ret
.not_py:
    mov dword V(ok), 0
    mov rdi, V(to)
    call type_is_number
    test al, al
    jz .to_not_number
    mov rdi, V(from)                  ; a number converts from a number or a char
    call type_is_number
    test al, al
    jnz .ok
    mov rax, V(from)
    cmp rax, [t_char]
    jne .check_ok
    jmp .ok
.to_not_number:
    mov rax, V(to)
    cmp rax, [t_char]
    jne .check_ok
    mov rdi, V(from)                  ; a char converts from an integer
    call type_is_int
    test al, al
    jz .check_ok
.ok:
    mov dword V(ok), 1
.check_ok:
    cmp dword V(ok), 0
    jne .allowed
    mov rax, V(from)
    cmp rax, [t_string]
    jne .plain_message
    mov rdi, V(to)
    call type_is_number
    test al, al
    jz .plain_message
    mov rdi, V(to)                    ; "`T(...)` does not read text; use `parse_float(...)`/`parse_int(...)`..."
    call type_is_float
    LSTR r8, "int"
    LSTR rdx, "float"
    test al, al
    cmovne r8, rdx
    mov rdi, V(to)
    mov V(lit), r8
    call type_str
    mov rcx, rax
    mov r8, V(lit)
    ERR_AT VA(loc), "`%s(...)` does not read text", 10, "help: use `parse_%s(...)`, which gives `none` when the text is not a number"
    jmp .error
.plain_message:
    mov rdi, V(from)
    call type_str
    mov V(lit), rax
    mov rdi, V(to)
    call type_str
    mov r8, rax
    mov rcx, V(lit)
    ERR_AT VA(loc), "a `%s` cannot be converted to `%s`"
    jmp .error
.allowed:
    mov rdi, V(ctx)                   ; a literal that fits is simply of the new type
    mov rsi, V(a)
    mov rdx, V(to)
    call try_coerce
    mov V(lit), rax
    test rax, rax
    jz .not_literal
    mov rcx, V(a)
    mov edx, [rcx+CExpr.kind]
    cmp edx, CE_INT
    je .literal_kind
    cmp edx, CE_FLOAT
    jne .not_literal
.literal_kind:
    mov rcx, V(to)
    cmp [rax+CExpr.type], rcx
    jne .not_literal
    jmp .ret
.not_literal:
    mov rax, V(a)
    cmp dword [rax+CExpr.kind], CE_INT
    jne .make_conv
    mov rdi, V(from)
    call type_is_int
    test al, al
    jz .make_conv
    mov rdi, V(to)
    call type_is_int
    test al, al
    jz .make_conv
    mov rdi, V(to)                    ; "%lld does not fit in `%s`"
    call type_str
    mov r8, rax
    mov rax, V(a)
    mov rcx, [rax+CExpr.ival]
    ERR_AT VA(loc), "%lld does not fit in `%s`"
    jmp .error
.make_conv:
    mov edi, CE_CONV
    mov rsi, V(to)
    LOC_RDX VA(loc)
    call ce_new
    mov rcx, V(a)
    mov [rax+CExpr.a], rcx
    mov byte [rax+CExpr.checked], 1
    jmp .ret
.error:
    CE_ERROR VA(loc)
.ret:
    LEAVE


section .note.GNU-stack noexec
