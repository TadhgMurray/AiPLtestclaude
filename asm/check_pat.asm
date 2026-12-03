; check_pat.asm: the checker's pattern code (replaces src/check_pat.c; declarations in
; src/check.h). It checks a `case` pattern against the type of the value being matched
; (lower_pat), turns it into tests and variable bindings (gen_pat), and decides whether
; a set of arms covers every value and whether each arm can be reached (the pattern
; matrix: useful, witness).
;
; The C version also has an empty loop over earlier alternatives in check_arms; it
; changes nothing that can be observed, so it is not written here.
;
; Everything but check_arms and bind_pattern is local to this file. Local helpers use the
; System V convention unless their comment says otherwise. "rbx = ctx" in a comment
; means that register holds that C variable. Stack frames: rsp is 16-byte aligned at
; every call; with `push rbp` and five callee-saved registers pushed (six pushes) a
; function takes `sub rsp, N` with N = 8 mod 16.

%include "layouts.inc"
%include "macros.inc"
%include "check_pat_macros.inc"

default rel
bits 64

extern xalloc, xgrow, xstrndup
extern error_at, note_at, near_start, near_try, near_help, near_syms, near_members
extern sb_putc, sb_puts, sb_printf, sb_str
extern type_info, type_str, type_is_int, type_is_float, type_nominal, class_is_subclass
extern mod_lookup, mod_lookup_own, find_field
extern ce_new, ce_var, ce_int, ce_bool, ce_str, ce_intr, ce_bin, ce_cmp, ce_not, ce_and
extern ce_copy, ce_index, field_read, check_expr, check_cond
extern emit, cs_new, cs_let, cs_assign, declare_local, lookup_local, new_tmp, push_scope, pop_scope
extern check_body_stmts, flow_merge, narrow_from_cond, pop_narrows
extern strcmp, strncmp, memcmp, memcpy, qsort
extern t_error, t_bool, t_int, t_char, t_byte, t_string

global check_arms, bind_pattern

section .rodata
; messages of lower_pat
m_none_plain:   db "`none` can only match a value that may be none, but this is a plain `%s`", 0
m_float_exact:  db "a `float` cannot be matched against exact numbers", 10, "help: use a condition, as in `| x if (x < 1.0) => ...`", 0
m_pat_is_a:     db "this pattern is a %s, but the value being matched is `%s`", 0
m_range_empty:  db "this range is empty: its end must be greater than its start", 0
m_outside:      db "this pattern is outside what a `%s` can hold", 0
m_is_text:      db "this pattern is text, but the value being matched is `%s`", 0
m_is_truth:     db "this pattern is a truth value, but the value being matched is `%s`", 0
m_match_class:  db "to match a class, name a variable for it, as in `%s x`, or its fields, as in `%s{...}`", 0
m_not_enum:     db "`%s` is an enum case, but the value being matched is `%s`", 0
m_value_not:    db "the value being matched is `%s`, not `%s`", 0
m_no_case:      db "the enum `%s` has no case `%s`%s", 0
m_declared_here: db "`%s` is declared here", 0
m_carries_wr:   db "the case `%s` carries %d value%s; write `%s(%s)` to match it", 0
m_carries_but:  db "the case `%s` carries %d value%s, but the pattern has %d", 0
m_struct_pat:   db "`%s` is a struct or class pattern, but the value being matched is `%s`", 0
m_no_type:      db "there is no type named `%s`%s", 0
m_never:        db "a `%s` can never be a `%s`", 0
m_never_because: db "a `%s` can never be a `%s`, because `%s` is not derived from it", 0
m_no_field:     db "`%s` has no field named `%s`%s", 0
m_private:      db "the field `%s` is private to `%s`", 0
m_twice:        db "the field `%s` appears twice in the pattern", 0
m_is_tuple:     db "this pattern is a tuple, but the value being matched is `%s`", 0
m_tuple_parts:  db "this pattern has %d parts, but the value being matched has %d", 0
m_is_list:      db "this pattern is a list, but the value being matched is `%s`", 0
m_cannot_use:   db "this pattern cannot be used here", 0
; messages of check_arms and bind_pattern
m_unreachable:  db "this arm can never be reached", 10, "note: the arms above it already match everything it would", 0
m_arm_cond:     db "the arm's condition", 0
m_same_vars:    db "every alternative of an arm must name the same variables, with the same types", 0
m_not_cover:    db "%s do%s not cover every value", 10, "note: nothing matches: %s", 10, "help: add an arm for each, or end with `| _ => ...` to take everything else", 0
m_not_cover_any: db "%s do%s not cover every value", 10, "note: some values match none of the arms (an arm with an `if` covers only what its condition accepts)", 10, "help: end with `| _ => ...` to take everything else", 0
m_irrefutable:  db "this pattern does not match every value, so it cannot be used here", 10, "note: for example, it does not match `%s`", 10, "help: use `case`, which can say what to do with the rest", 0
; pieces of text
s_character:    db "character", 0
s_whole:        db "whole number", 0
s_underscore:   db "_", 0
s_empty:        db 0
s_s:            db "s", 0
s_es:           db "es", 0
s_us_dots:      db "_, ...", 0
s_the_cases:    db "the cases", 0
s_true:         db "true", 0
s_false:        db "false", 0
s_none:         db "none", 0
s_comma:        db ", ", 0
s_comma_dots:   db ", ...", 0
s_dots:         db "..", 0
s_comma_dd:     db ", ..", 0
f_field_val:    db "%s: %s", 0
f_char:         db "'%c'", 0
f_uchar:        db "'\u{%llx}'", 0
f_int:          db "%lld", 0

section .text

; ---------------------------------------------------------------------------
; Small helpers
; ---------------------------------------------------------------------------

; static void *vec_slot(VEC *v, size_t esize)      rdi = v, rsi = esize
;   What vec_push does before it stores: makes room for one more element (capacity 8,
;   then doubling, grown with xgrow) and counts it in v->len. Returns the address of
;   the new element, which is zeroed.   rbx = v, r12 = esize, r13d = the new capacity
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
    mov esi, [rbx+Vec_cap]
    imul rsi, r12                     ; esize * cap
    mov edx, r13d
    imul rdx, r12                     ; esize * ncap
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

; static TPat *tp_new(TPKind k, Type *t, Loc loc)
;   edi = k, rsi = t, rdx = loc.file | loc.line << 32, ecx = loc.col
;   A zeroed pattern test of that kind, type and location.
tp_new:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov ebx, edi                      ; rbx = k
    mov r12, rsi                      ; r12 = t
    mov r13, rdx                      ; r13 = loc (file, line)
    mov r14d, ecx                     ; r14d = loc.col
    mov edi, TPat_size
    call xalloc
    mov [rax+TPat.kind], ebx
    mov [rax+TPat.type], r12
    mov [rax+TPat.loc], r13
    mov [rax+TPat.loc+8], r14d
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static TPat *tp_wild(Type *t)       rdi = t
;   A wildcard with no location.
tp_wild:
    mov rsi, rdi
    mov edi, TP_WILD
    xor edx, edx
    xor ecx, ecx
    jmp tp_new

; static TPat *fail_pat(Type *t, Loc loc)      rdi = t, rsi = loc.file | loc.line << 32, edx = loc.col
;   What a pattern that has been reported lowers to: a wildcard marked failed.
fail_pat:
    sub rsp, 8
    mov ecx, edx                      ; tp_new(TP_WILD, t, loc)
    mov rdx, rsi
    mov rsi, rdi
    mov edi, TP_WILD
    call tp_new
    mov byte [rax+TPat.failed], 1
    add rsp, 8
    ret

; static TPat *fail_for(Type *t, Pat *p)       rdi = t, rsi = p
;   fail_pat(t, p->loc)
fail_for:
    mov edx, [rsi+Pat.loc+8]
    mov rsi, [rsi+Pat.loc]
    jmp fail_pat

; static bool inside_type(FnCtx *ctx, Type *owner)      rdi = ctx, rsi = owner
;   Is the code in a method of the type declaration `owner` belongs to (or in a lambda
;   inside one)?   rdx = owner->decl
inside_type:
    mov rdx, [rsi+Type.decl]
.loop:
    test rdi, rdi
    je .no
    mov rax, [rdi+FnCtx.this_type]
    test rax, rax
    je .next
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

; static void num_domain(Type *t, int64_t *lo, int64_t *hi, bool *bounded)
;   Local convention: rdi = t; returns rax = lo, rdx = hi, ecx = bounded.
;   The values of a number type, as [lo, hi).
num_domain:
    mov ecx, 1
    mov eax, [rdi+Type.kind]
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
    cmp eax, TY_CHAR
    je .char
    mov rax, 0x8000000000000000       ; INT64_MIN
    mov rdx, INT64_MAX_
    xor ecx, ecx                      ; not bounded
    ret
.i8:
    mov rax, -128
    mov edx, 128
    ret
.i16:
    mov rax, -32768
    mov edx, 32768
    ret
.i32:
    mov rax, -2147483648              ; INT32_MIN
    mov edx, 0x80000000               ; INT32_MAX + 1
    ret
.u8:
    xor eax, eax
    mov edx, 256
    ret
.u16:
    xor eax, eax
    mov edx, 65536
    ret
.u32:
    xor eax, eax
    mov rdx, 0x100000000              ; UINT32_MAX + 1
    ret
.char:
    xor eax, eax
    mov edx, 0x110000
    ret

; ---------------------------------------------------------------------------
; Patterns against types
; ---------------------------------------------------------------------------

; static TPat *lower_pat(FnCtx *ctx, Pat *p, Type *t, bool none_handled)
;   rdi = ctx, rsi = p, rdx = t, cl = none_handled
;   Checks pattern p against the type t of the value it is matched with (reporting what
;   does not fit) and gives its test form. A pattern that failed comes back as a
;   wildcard with `failed` set.
;   rbx = ctx, r12 = p, r13 = t, r14d = none_handled, r15 = the pattern being built
lower_pat:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    movzx r14d, cl
    cmp dword [r13+Type.kind], TY_ERROR
    je .fail
    mov eax, [r12+Pat.kind]
    cmp eax, P_AS
    je .as
    cmp eax, P_WILD
    je .wild
    cmp eax, P_BIND
    je .bind
    cmp eax, P_NONE
    je .none
    cmp dword [r13+Type.kind], TY_OPT
    je .present
    ; pick the checker for the kind of pattern
    lea r15, [lower_num]
    cmp eax, P_INT
    je .go
    cmp eax, P_CHAR
    je .go
    cmp eax, P_RANGE
    je .go
    lea r15, [lower_str]
    cmp eax, P_STR
    je .go
    lea r15, [lower_bool]
    cmp eax, P_BOOL
    je .go
    lea r15, [lower_case]
    cmp eax, P_CASE
    je .go
    lea r15, [lower_struct]
    cmp eax, P_STRUCT
    je .go
    cmp eax, P_CLASS
    je .go
    lea r15, [lower_tuple]
    cmp eax, P_TUPLE
    je .go
    lea r15, [lower_list]
    cmp eax, P_LIST
    je .go
    ; default: this pattern cannot be used here
    ERROR_AT r12+Pat.loc, m_cannot_use
    jmp .fail
.go:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call r15
    jmp .out

.as:                                  ; `inner as name`: the names go on the inner test
    mov rdi, rbx
    mov rsi, [r12+Pat.inner]
    mov rdx, r13
    mov ecx, r14d
    call lower_pat
    mov ecx, [rax+TPat.nnames]
    cmp ecx, 4
    jge .out
    mov rdx, [r12+Pat.name]
    mov [rax+rcx*8+TPat.names], rdx
    inc ecx
    mov [rax+TPat.nnames], ecx
    jmp .out

.wild:
    mov edi, TP_WILD
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    jmp .out

.bind:
    cmp dword [r13+Type.kind], TY_OPT
    jne .bind_plain
    test r14d, r14d
    je .bind_plain
    ; a name for a `T?` once `none` has an arm of its own: it names the present value
    mov edi, TP_SOME
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov r15, rax                      ; r15 = some
    mov dword [r15+TPat.nsubs], 1
    mov edi, 8
    call xalloc
    mov [r15+TPat.subs], rax
    mov edi, TP_WILD                  ; subs[0] = a wildcard of t->elem that gets the name
    mov rsi, [r13+Type.elem]
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov rdx, [r15+TPat.subs]
    mov [rdx], rax
    mov rcx, [r12+Pat.name]
    mov [rax+TPat.names], rcx
    mov dword [rax+TPat.nnames], 1
    mov rax, r15
    jmp .out
.bind_plain:
    mov edi, TP_WILD
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov rcx, [r12+Pat.name]
    mov [rax+TPat.names], rcx
    mov dword [rax+TPat.nnames], 1
    jmp .out

.none:
    cmp dword [r13+Type.kind], TY_OPT
    je .none_ok
    mov rdi, r13
    call type_str
    mov rcx, rax
    ERROR_AT r12+Pat.loc, m_none_plain
    jmp .fail
.none_ok:
    mov edi, TP_NONE
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    jmp .out

.present:                             ; any other pattern on a T? matches a present value
    mov edi, TP_SOME
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov r15, rax
    mov dword [r15+TPat.nsubs], 1
    mov edi, 8
    call xalloc
    mov [r15+TPat.subs], rax
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+Type.elem]
    xor ecx, ecx
    call lower_pat
    mov rdx, [r15+TPat.subs]
    mov [rdx], rax
    mov cl, [rax+TPat.failed]
    mov [r15+TPat.failed], cl
    mov rax, r15
    jmp .out

.fail:
    mov rdi, r13
    mov rsi, r12
    call fail_for
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static TPat *lower_num(FnCtx *ctx, Pat *p, Type *t)      P_INT, P_CHAR and P_RANGE
;   rdi = ctx, rsi = p, rdx = t
;   r12 = p, r13 = t, r14 = the TP_NUM, r15d = bounded, [rbp-48] = dlo, [rbp-56] = dhi
lower_num:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 24
    mov r12, rsi
    mov r13, rdx
    cmp byte [r12+Pat.is_char], 0
    je .whole
    mov rax, [t_char]                 ; a character pattern needs char or byte
    cmp r13, rax
    je .type_ok
    mov rax, [t_byte]
    cmp r13, rax
    je .type_ok
    jmp .type_bad
.whole:
    mov rdi, r13                      ; a number pattern needs a whole-number type
    call type_is_int
    test al, al
    jne .type_ok
.type_bad:
    mov rdi, r13
    call type_is_float
    test al, al
    je .not_float
    ERROR_AT r12+Pat.loc, m_float_exact
    jmp .fail
.not_float:
    mov rdi, r13
    call type_str
    mov r8, rax
    lea rcx, [s_whole]
    cmp byte [r12+Pat.is_char], 0
    je .word
    lea rcx, [s_character]
.word:
    ERROR_AT r12+Pat.loc, m_pat_is_a
    jmp .fail
.type_ok:
    mov rdi, r13
    call num_domain
    mov [rbp-48], rax
    mov [rbp-56], rdx
    mov r15d, ecx
    mov edi, TP_NUM
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov r14, rax
    mov rax, [r12+Pat.lo]
    mov [r14+TPat.lo], rax
    cmp dword [r12+Pat.kind], P_RANGE
    jne .single
    mov rdx, [r12+Pat.hi]
    mov [r14+TPat.hi], rdx
    cmp rdx, rax                      ; hi <= lo: nothing is in the range
    jg .bounds
    ERROR_AT r12+Pat.loc, m_range_empty
    jmp .fail
.single:
    mov rcx, INT64_MAX_
    cmp rax, rcx                      ; the largest value is a case of its own (tag 1)
    jne .plus_one
    mov [r14+TPat.hi], rcx
    mov [r14+TPat.lo], rcx
    mov dword [r14+TPat.tag], 1
    jmp .bounds
.plus_one:
    inc rax
    mov [r14+TPat.hi], rax
.bounds:
    test r15d, r15d
    je .done
    mov rax, [r14+TPat.lo]
    cmp rax, [rbp-48]
    jl .outside
    mov rax, [r14+TPat.hi]
    cmp rax, [rbp-56]
    jg .outside
.done:
    mov rax, r14
    jmp .out
.outside:
    mov rdi, r13
    call type_str
    mov rcx, rax
    ERROR_AT r12+Pat.loc, m_outside
.fail:
    mov rdi, r13
    mov rsi, r12
    call fail_for
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static TPat *lower_str(FnCtx *ctx, Pat *p, Type *t)      P_STR
;   rdi = ctx, rsi = p, rdx = t.   r12 = p, r13 = t
lower_str:
    push rbx
    push r12
    push r13
    mov r12, rsi
    mov r13, rdx
    cmp r13, [t_string]
    je .ok
    mov rdi, r13
    call type_str
    mov rcx, rax
    ERROR_AT r12+Pat.loc, m_is_text
    mov rdi, r13
    mov rsi, r12
    call fail_for
    jmp .out
.ok:
    mov edi, TP_STR
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov rcx, [r12+Pat.str]
    mov [rax+TPat.str], rcx
    mov ecx, [r12+Pat.slen]
    mov [rax+TPat.slen], ecx
.out:
    pop r13
    pop r12
    pop rbx
    ret

; static TPat *lower_bool(FnCtx *ctx, Pat *p, Type *t)     P_BOOL
;   rdi = ctx, rsi = p, rdx = t.   r12 = p, r13 = t
lower_bool:
    push rbx
    push r12
    push r13
    mov r12, rsi
    mov r13, rdx
    cmp r13, [t_bool]
    je .ok
    mov rdi, r13
    call type_str
    mov rcx, rax
    ERROR_AT r12+Pat.loc, m_is_truth
    mov rdi, r13
    mov rsi, r12
    call fail_for
    jmp .out
.ok:
    mov edi, TP_BOOL
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    movzx ecx, byte [r12+Pat.bval]
    mov [rax+TPat.tag], ecx
.out:
    pop r13
    pop r12
    pop rbx
    ret

; static TPat *lower_case(FnCtx *ctx, Pat *p, Type *t)     P_CASE: an enum case
;   rdi = ctx, rsi = p, rdx = t
;   rbx = ctx, r12 = p, r13 = t, r14 = t->decl, r15 = the TP_ENUM
;   [rbp-48] = the Case of t's TypeInfo, [rbp-56] = its index, [rbp-64] = i
lower_case:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 40
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp dword [r13+Type.kind], TY_ENUM
    je .is_enum
    cmp dword [r13+Type.kind], TY_CLASS
    jne .not_class
    mov rcx, [r12+Pat.name]
    mov r8, rcx
    ERROR_AT r12+Pat.loc, m_match_class
    jmp .fail
.not_class:
    mov rdi, r13
    call type_str
    mov r8, rax
    mov rcx, [r12+Pat.name]
    ERROR_AT r12+Pat.loc, m_not_enum
    jmp .fail
.is_enum:
    mov r14, [r13+Type.decl]
    mov rax, [r12+Pat.qual]           ; a qualifier must be the enum or its module
    test rax, rax
    je .find
    cmp rax, [r14+TypeDecl.name]
    je .find
    mov rdi, [rbx+FnCtx.mod]
    mov rsi, rax
    call mod_lookup
    test rax, rax
    je .bad_qual
    cmp dword [rax+Sym.kind], SYM_MODULE
    jne .bad_qual
    mov rcx, [rax+Sym.module]
    cmp rcx, [r14+TypeDecl.module]
    je .find
.bad_qual:
    mov rdi, r13
    call type_str
    mov rcx, rax
    mov r8, [r12+Pat.qual]
    ERROR_AT r12+Pat.loc, m_value_not
    jmp .fail
.find:
    xor ecx, ecx                      ; the last case of that name
    mov r15d, -1
    mov rdx, [r14+TypeDecl.cases]
    mov rsi, [r12+Pat.name]
.search:
    cmp ecx, [r14+TypeDecl.ncases]
    jge .searched
    movsxd rax, ecx
    imul rax, rax, CaseDecl_size
    cmp [rdx+rax+CaseDecl.name], rsi
    jne .search_next
    mov r15d, ecx
.search_next:
    inc ecx
    jmp .search
.searched:
    test r15d, r15d
    jns .have_case
    mov rdi, [r12+Pat.name]           ; no such case: the closest of the enum's cases is offered
    call near_start
    xor r15d, r15d
.near_loop:
    cmp r15d, [r14+TypeDecl.ncases]
    jge .near_done
    movsxd rax, r15d
    imul rax, rax, CaseDecl_size
    add rax, [r14+TypeDecl.cases]
    mov rdi, [rax+CaseDecl.name]
    call near_try
    inc r15d
    jmp .near_loop
.near_done:
    call near_help
    mov r9, rax
    mov rcx, [r14+TypeDecl.name]
    mov r8, [r12+Pat.name]
    ERROR_AT r12+Pat.loc, m_no_case
    mov rdi, [r14+TypeDecl.loc]       ; note_at(d->loc, "`%s` is declared here", d->name)
    mov esi, [r14+TypeDecl.loc+8]
    lea rdx, [m_declared_here]
    mov rcx, [r14+TypeDecl.name]
    xor eax, eax
    call note_at
    jmp .fail
.have_case:
    mov [rbp-56], r15d
    mov rdi, r13
    call type_info
    movsxd rdx, dword [rbp-56]
    imul rdx, rdx, Case_size
    add rdx, [rax+TypeInfo.cases]
    mov [rbp-48], rdx                 ; c = &ti->cases[idx]
    mov ecx, [rdx+Case.nfields]
    cmp ecx, [r12+Pat.nsubs]
    je .arity_ok
    lea r9, [s_s]                     ; plural = c->nfields == 1 ? "" : "s"
    cmp ecx, 1
    jne .plural
    lea r9, [s_empty]
.plural:
    mov r8d, ecx                      ; r8d = c->nfields
    mov rcx, [r12+Pat.name]
    test r8d, r8d
    je .carries_but
    cmp byte [r12+Pat.bval], 0
    jne .carries_but
    lea rax, [s_underscore]           ; write `name(_)` or `name(_, ...)`
    cmp r8d, 1
    je .one_field
    lea rax, [s_us_dots]
.one_field:
    sub rsp, 16
    mov rdx, [r12+Pat.name]
    mov [rsp], rdx
    mov [rsp+8], rax
    ERROR_AT r12+Pat.loc, m_carries_wr
    add rsp, 16
    jmp .fail
.carries_but:
    sub rsp, 16
    mov eax, [r12+Pat.nsubs]
    mov [rsp], rax
    ERROR_AT r12+Pat.loc, m_carries_but
    add rsp, 16
    jmp .fail
.arity_ok:
    mov edi, TP_ENUM
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov r15, rax
    mov eax, [rbp-56]
    mov [r15+TPat.tag], eax
    mov rdx, [rbp-48]
    mov eax, [rdx+Case.nfields]
    mov [r15+TPat.nsubs], eax
    lea rdi, [rax*8+8]
    call xalloc
    mov [r15+TPat.subs], rax
    mov dword [rbp-64], 0
.sub_loop:
    mov eax, [rbp-64]
    cmp eax, [r15+TPat.nsubs]
    jge .sub_done
    mov rdx, [r12+Pat.subs]           ; lower_pat(ctx, p->subs[i], c->fields[i].type, false)
    mov rsi, [rdx+rax*8]
    mov rcx, [rbp-48]
    mov rcx, [rcx+Case.fields]
    imul rax, rax, Field_size
    mov rdx, [rcx+rax+Field.type]
    mov rdi, rbx
    xor ecx, ecx
    call lower_pat
    mov rdx, [r15+TPat.subs]
    mov ecx, [rbp-64]
    mov [rdx+rcx*8], rax
    cmp byte [rax+TPat.failed], 0
    je .sub_next
    mov byte [r15+TPat.failed], 1
.sub_next:
    inc dword [rbp-64]
    jmp .sub_loop
.sub_done:
    mov rax, r15
    jmp .out
.fail:
    mov rdi, r13
    mov rsi, r12
    call fail_for
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static TPat *lower_struct(FnCtx *ctx, Pat *p, Type *t)   P_STRUCT and P_CLASS
;   rdi = ctx, rsi = p, rdx = t
;   rbx = ctx, r12 = p, r13 = t, r14 = target type, r15 = the TP_STRUCT / TP_CLASS
;   [rbp-48] = type_info(target), [rbp-56] = i, [rbp-64] = field index, [rbp-72] = Field *
lower_struct:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 40
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [r13+Type.kind]
    cmp eax, TY_STRUCT
    je .kind_ok
    cmp eax, TY_CLASS
    je .kind_ok
    mov rdi, r13
    call type_str
    mov r8, rax
    mov rcx, [r12+Pat.name]
    ERROR_AT r12+Pat.loc, m_struct_pat
    jmp .fail
.kind_ok:
    mov r14, r13                      ; target = t
    mov rax, [r13+Type.decl]
    mov rcx, [r12+Pat.name]
    cmp rcx, [rax+TypeDecl.name]
    jne .derived
    cmp qword [r12+Pat.qual], 0
    je .have_target
.derived:                             ; a class derived from the static type, or a qualified name
    cmp qword [r12+Pat.qual], 0
    je .unqualified
    mov rdi, [rbx+FnCtx.mod]
    mov rsi, [r12+Pat.qual]
    call mod_lookup
    test rax, rax
    je .no_sym
    cmp dword [rax+Sym.kind], SYM_MODULE
    jne .no_sym
    mov rdi, [rax+Sym.module]
    mov rsi, [r12+Pat.name]
    call mod_lookup_own
    jmp .have_sym
.no_sym:
    xor eax, eax
    jmp .have_sym
.unqualified:
    mov rdi, [rbx+FnCtx.mod]
    mov rsi, [r12+Pat.name]
    call mod_lookup
.have_sym:
    test rax, rax
    je .no_such_type
    cmp dword [rax+Sym.kind], SYM_TYPE
    jne .no_such_type
    mov rax, [rax+Sym.type]           ; rax = s->type, a TypeDecl
    cmp rax, [r13+Type.decl]
    je .have_target
    cmp dword [rax+TypeDecl.kind], D_CLASS
    jne .never
    cmp dword [r13+Type.kind], TY_CLASS
    jne .never
    cmp dword [rax+TypeDecl.ntparams], 0
    jne .never
    mov rdi, rax
    xor esi, esi
    xor edx, edx
    call type_nominal
    mov r14, rax
    mov rdi, r14
    mov rsi, r13
    call class_is_subclass
    test al, al
    jne .have_target
    mov rdi, r13
    call type_str
    mov rcx, rax
    mov r8, [r12+Pat.name]
    mov r9, r8
    ERROR_AT r12+Pat.loc, m_never_because
    jmp .fail
.never:
    mov rdi, r13
    call type_str
    mov rcx, rax
    mov r8, [r12+Pat.name]
    ERROR_AT r12+Pat.loc, m_never
    jmp .fail
.no_such_type:
    mov rdi, [r12+Pat.name]           ; the closest type of the module is offered
    call near_start
    mov rdi, [rbx+FnCtx.mod]
    mov esi, 2
    xor edx, edx
    call near_syms
    call near_help
    mov r8, rax
    mov rcx, [r12+Pat.name]
    ERROR_AT r12+Pat.loc, m_no_type
    jmp .fail
.have_target:
    mov rdi, r14
    call type_info
    mov [rbp-48], rax
    mov edi, TP_STRUCT                ; a TP_CLASS when target is not t itself
    mov eax, TP_CLASS
    cmp r14, r13
    cmovne edi, eax
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov r15, rax
    mov [r15+TPat.cls], r14
    mov rcx, [rbp-48]
    mov eax, [rcx+TypeInfo.nfields]
    mov [r15+TPat.nsubs], eax
    lea rdi, [rax*8+8]
    call xalloc
    mov [r15+TPat.subs], rax
    mov dword [rbp-56], 0             ; subs[i] = tp_wild(ti->fields[i].type)
.wild_loop:
    mov eax, [rbp-56]
    cmp eax, [r15+TPat.nsubs]
    jge .wild_done
    mov rcx, [rbp-48]
    mov rcx, [rcx+TypeInfo.fields]
    imul rdx, rax, Field_size
    mov rdi, [rcx+rdx+Field.type]
    call tp_wild
    mov rdx, [r15+TPat.subs]
    mov ecx, [rbp-56]
    mov [rdx+rcx*8], rax
    inc dword [rbp-56]
    jmp .wild_loop
.wild_done:
    cmp dword [r12+Pat.kind], P_CLASS
    jne .fields
    mov rdi, [r12+Pat.str]            ; `Name x` or `Name _`
    lea rsi, [s_underscore]
    ccall strcmp
    test eax, eax
    je .class_nonames
    mov ecx, [r15+TPat.nnames]
    mov rdx, [r12+Pat.str]
    mov [r15+rcx*8+TPat.names], rdx
    inc ecx
    mov [r15+TPat.nnames], ecx
.class_nonames:
    cmp r14, r13
    jne .ret_s
    mov dword [r15+TPat.kind], TP_WILD    ; the static class itself: anything matches
    mov dword [r15+TPat.nsubs], 0
.ret_s:
    mov rax, r15
    jmp .out
.fields:                              ; `Name{field: pattern, ...}`
    mov dword [rbp-56], 0
.field_loop:
    mov eax, [rbp-56]
    cmp eax, [r12+Pat.nsubs]
    jge .ret_s
    mov rdx, [r12+Pat.fields]         ; f = find_field(target, p->fields[i], &idx)
    mov rsi, [rdx+rax*8]
    mov rdi, r14
    lea rdx, [rbp-64]
    call find_field
    mov [rbp-72], rax
    test rax, rax
    jne .have_field
    movsxd rax, dword [rbp-56]        ; no such field: the closest field is offered
    mov rdx, [r12+Pat.fields]
    mov rdi, [rdx+rax*8]
    call near_start
    mov rdi, r14
    mov esi, 1
    call near_members
    call near_help
    mov [rbp-72], rax                 ; (f is null here; its slot holds the help text)
    mov rdi, r14
    call type_str
    mov rcx, rax
    mov r9, [rbp-72]
    movsxd rax, dword [rbp-56]
    mov rdx, [r12+Pat.fields]
    mov r8, [rdx+rax*8]
    mov rdx, [r12+Pat.subs]
    mov rax, [rdx+rax*8]
    ERROR_AT rax+Pat.loc, m_no_field
    mov byte [r15+TPat.failed], 1
    jmp .field_next
.have_field:
    cmp byte [rax+Field.is_private], 0
    je .visible
    mov rdi, rbx
    mov rsi, [rax+Field.owner]
    call inside_type
    test al, al
    jne .visible
    mov rax, [rbp-72]                 ; private to another type
    mov rdi, [rax+Field.owner]
    call type_str
    mov r8, rax
    mov rax, [rbp-72]
    mov rcx, [rax+Field.name]
    movsxd rax, dword [rbp-56]
    mov rdx, [r12+Pat.subs]
    mov rax, [rdx+rax*8]
    ERROR_AT rax+Pat.loc, m_private
    mov byte [r15+TPat.failed], 1
    jmp .field_next
.visible:
    mov rax, [r15+TPat.subs]          ; named twice: its slot already has a location
    movsxd rcx, dword [rbp-64]
    mov rdx, [rax+rcx*8]
    cmp dword [rdx+TPat.loc+4], 0
    je .fresh
    mov rax, [rbp-72]
    mov rcx, [rax+Field.name]
    movsxd rax, dword [rbp-56]
    mov rdx, [r12+Pat.subs]
    mov rax, [rdx+rax*8]
    ERROR_AT rax+Pat.loc, m_twice
    mov byte [r15+TPat.failed], 1
    jmp .field_next
.fresh:
    movsxd rax, dword [rbp-56]        ; subs[idx] = lower_pat(ctx, p->subs[i], f->type, false)
    mov rdx, [r12+Pat.subs]
    mov rsi, [rdx+rax*8]
    mov rax, [rbp-72]
    mov rdx, [rax+Field.type]
    mov rdi, rbx
    xor ecx, ecx
    call lower_pat
    mov rdx, [r15+TPat.subs]
    movsxd rcx, dword [rbp-64]
    mov [rdx+rcx*8], rax
    cmp dword [rax+TPat.loc+4], 0
    jne .has_loc
    movsxd rcx, dword [rbp-56]        ; no location of its own: the field pattern's
    mov rdx, [r12+Pat.subs]
    mov rdx, [rdx+rcx*8]
    mov rsi, [rdx+Pat.loc]
    mov [rax+TPat.loc], rsi
    mov esi, [rdx+Pat.loc+8]
    mov [rax+TPat.loc+8], esi
.has_loc:
    cmp byte [rax+TPat.failed], 0
    je .field_next
    mov byte [r15+TPat.failed], 1
.field_next:
    inc dword [rbp-56]
    jmp .field_loop
.fail:
    mov rdi, r13
    mov rsi, r12
    call fail_for
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static TPat *lower_tuple(FnCtx *ctx, Pat *p, Type *t)    P_TUPLE
;   rdi = ctx, rsi = p, rdx = t
;   rbx = ctx, r12 = p, r13 = t, r14d = i, r15 = the TP_TUPLE
lower_tuple:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp dword [r13+Type.kind], TY_TUPLE
    je .is_tuple
    mov rdi, r13
    call type_str
    mov rcx, rax
    ERROR_AT r12+Pat.loc, m_is_tuple
    jmp .fail
.is_tuple:
    mov eax, [r12+Pat.nsubs]
    cmp eax, [r13+Type.nargs]
    je .arity_ok
    mov rcx, rax
    mov r8d, [r13+Type.nargs]
    ERROR_AT r12+Pat.loc, m_tuple_parts
    jmp .fail
.arity_ok:
    mov edi, TP_TUPLE
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov r15, rax
    mov eax, [r13+Type.nargs]
    mov [r15+TPat.nsubs], eax
    lea rdi, [rax*8+8]
    call xalloc
    mov [r15+TPat.subs], rax
    xor r14d, r14d
.loop:
    cmp r14d, [r15+TPat.nsubs]
    jge .done
    mov rdx, [r12+Pat.subs]           ; lower_pat(ctx, p->subs[i], t->args[i], false)
    mov rsi, [rdx+r14*8]
    mov rdx, [r13+Type.args]
    mov rdx, [rdx+r14*8]
    mov rdi, rbx
    xor ecx, ecx
    call lower_pat
    mov rdx, [r15+TPat.subs]
    mov [rdx+r14*8], rax
    cmp byte [rax+TPat.failed], 0
    je .next
    mov byte [r15+TPat.failed], 1
.next:
    inc r14d
    jmp .loop
.done:
    mov rax, r15
    jmp .out
.fail:
    mov rdi, r13
    mov rsi, r12
    call fail_for
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static TPat *lower_list(FnCtx *ctx, Pat *p, Type *t)     P_LIST
;   rdi = ctx, rsi = p, rdx = t
;   rbx = ctx, r12 = p, r13 = t, r14d = i, r15 = the TP_LIST
lower_list:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    cmp dword [r13+Type.kind], TY_LIST
    je .is_list
    mov rdi, r13
    call type_str
    mov rcx, rax
    ERROR_AT r12+Pat.loc, m_is_list
    mov rdi, r13
    mov rsi, r12
    call fail_for
    jmp .out
.is_list:
    mov edi, TP_LIST
    mov rsi, r13
    LOC_TO_RDX_RCX r12+Pat.loc
    call tp_new
    mov r15, rax
    mov ecx, [r12+Pat.rest]           ; `..` at position rest, or -1
    test ecx, ecx
    setns byte [r15+TPat.var_len]
    mov eax, [r12+Pat.nsubs]
    test ecx, ecx
    cmovns eax, ecx                   ; prefix = rest >= 0 ? rest : nsubs
    mov [r15+TPat.prefix], eax
    mov rax, [r12+Pat.rest_name]
    mov [r15+TPat.rest_name], rax
    mov eax, [r12+Pat.nsubs]
    mov [r15+TPat.nsubs], eax
    lea rdi, [rax*8+8]
    call xalloc
    mov [r15+TPat.subs], rax
    xor r14d, r14d
.loop:
    cmp r14d, [r15+TPat.nsubs]
    jge .done
    mov rdx, [r12+Pat.subs]           ; lower_pat(ctx, p->subs[i], t->elem, false)
    mov rsi, [rdx+r14*8]
    mov rdx, [r13+Type.elem]
    mov rdi, rbx
    xor ecx, ecx
    call lower_pat
    mov rdx, [r15+TPat.subs]
    mov [rdx+r14*8], rax
    cmp byte [rax+TPat.failed], 0
    je .next
    mov byte [r15+TPat.failed], 1
.next:
    inc r14d
    jmp .loop
.done:
    mov rax, r15
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret


; ---------------------------------------------------------------------------
; Patterns to tests and bindings
; ---------------------------------------------------------------------------

; static void cond_and(CExpr **cond, CExpr *e)      rdi = cond, rsi = e
;   *cond = ce_and(*cond, e)
cond_and:
    push rbx
    mov rbx, rdi
    mov rdi, [rbx]
    call ce_and
    mov [rbx], rax
    pop rbx
    ret

; static void bind_push(Binds *binds, name, CExpr *value, Type *type, Loc *loc)
;   rdi = binds (VEC(Bind)), rsi = name, rdx = value, rcx = type, r8 = address of the Loc
;   Appends Bind { name, value, type, *loc }.
bind_push:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15, r8
    mov esi, Bind_size
    call vec_slot
    mov [rax+Bind.name], r12
    mov [rax+Bind.value], r13
    mov [rax+Bind.type], r14
    mov rcx, [r15]
    mov [rax+Bind.loc], rcx
    mov ecx, [r15+8]
    mov [rax+Bind.loc+8], ecx
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static CExpr *mk_unary(CEKind kind, Type *type, CExpr *subj, Loc *loc)
;   edi = kind, rsi = type, rdx = subj, rcx = address of the Loc
;   A new expression of that kind and type whose operand `a` is a copy of subj.
mk_unary:
    push rbx
    push r12
    push r13
    mov rbx, rdx
    mov r12, rcx
    mov rdx, [r12]
    mov ecx, [r12+8]
    call ce_new
    mov r13, rax
    mov rdi, rbx
    call ce_copy
    mov [r13+CExpr.a], rax
    mov rax, r13
    pop r13
    pop r12
    pop rbx
    ret

; static CExpr *tuple_part(CExpr *subj, int k, Type *t, Loc loc)
;   rdi = subj, esi = k, rdx = t, rcx = address of the Loc
;   Component k of a tuple value: the argument itself when subj is a tuple being built.
tuple_part:
    cmp dword [rdi+CExpr.kind], CE_TUPLE
    jne .get
    mov rax, [rdi+CExpr.args]
    mov esi, esi
    mov rdi, [rax+rsi*8]
    jmp ce_copy
.get:
    push rbx
    mov ebx, esi
    mov rsi, rdx                      ; mk_unary(CE_TUPLE_GET, t, subj, loc)
    mov rdx, rdi
    mov edi, CE_TUPLE_GET
    call mk_unary
    mov [rax+CExpr.index], ebx
    pop rbx
    ret

; static CExpr *mk_len(CExpr *subj, Loc *loc)      rdi = subj, rsi = address of the Loc
;   The length of a list value: the intrinsic I_LEN of a copy of subj.
mk_len:
    push rbx
    push r12
    push r13
    mov r12, rsi
    call ce_copy
    mov r13, rax
    mov edi, I_LEN
    mov rsi, [t_int]
    LOC_TO_RDX_RCX r12
    mov r8d, 1
    mov r9, r13
    xor eax, eax
    call ce_intr
    pop r13
    pop r12
    pop rbx
    ret

; static CExpr *mk_len_cmp(int op, CExpr *subj, int n, Loc *loc)
;   edi = op, rsi = subj, edx = n, rcx = address of the Loc
;   len(subj) <op> n
mk_len_cmp:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov ebx, edi
    mov r12, rsi
    mov r13d, edx
    mov r14, rcx
    mov rdi, r12
    mov rsi, r14
    call mk_len
    mov [rsp], rax
    movsxd rdi, r13d
    mov rsi, [t_int]
    LOC_TO_RDX_RCX r14
    call ce_int
    mov edi, ebx
    mov rsi, [rsp]
    mov rdx, rax
    LOC_TO_RCX_R8 r14
    call ce_cmp
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static CExpr *cmp_int(int op, CExpr *subj, int64_t v, Loc *loc)
;   edi = op, rsi = subj, rdx = v, rcx = address of the Loc
;   (copy of subj) <op> v, with v of subj's type
cmp_int:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov ebx, edi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov rdi, r12
    call ce_copy
    mov [rsp], rax
    mov rdi, r13
    mov rsi, [r12+CExpr.type]
    LOC_TO_RDX_RCX r14
    call ce_int
    mov edi, ebx
    mov rsi, [rsp]
    mov rdx, rax
    LOC_TO_RCX_R8 r14
    call ce_cmp
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static void gen_sub(TPat *p, int i, CExpr *e, CExpr **cond, Binds *binds)
;   rdi = p, esi = i, rdx = e, rcx = cond, r8 = binds
;   gen_pat(p->subs[i], e, cond, binds)
gen_sub:
    mov rax, [rdi+TPat.subs]
    mov esi, esi
    mov rdi, [rax+rsi*8]
    mov rsi, rdx
    mov rdx, rcx
    mov rcx, r8
    jmp gen_pat

; static bool has_names(TPat *p)      rdi = p
;   Does the pattern name anything (a variable or a list rest)?
has_names:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    cmp dword [rbx+TPat.nnames], 0
    jne .yes
    cmp qword [rbx+TPat.rest_name], 0
    jne .yes
    xor r12d, r12d
.loop:
    cmp r12d, [rbx+TPat.nsubs]
    jge .no
    mov rax, [rbx+TPat.subs]
    mov rdi, [rax+r12*8]
    call has_names
    test al, al
    jne .yes
    inc r12d
    jmp .loop
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static bool is_irrefutable_quick(TPat *p)      rdi = p
;   A wildcard, or a tuple or struct of such: needs no test at all.
is_irrefutable_quick:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov eax, [rbx+TPat.kind]
    cmp eax, TP_WILD
    je .yes
    cmp eax, TP_TUPLE
    je .parts
    cmp eax, TP_STRUCT
    jne .no
.parts:
    xor r12d, r12d
.loop:
    cmp r12d, [rbx+TPat.nsubs]
    jge .yes
    mov rax, [rbx+TPat.subs]
    mov rdi, [rax+r12*8]
    call is_irrefutable_quick
    test al, al
    je .no
    inc r12d
    jmp .loop
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void gen_pat(TPat *p, CExpr *subj, CExpr **cond, Binds *binds)
;   rdi = p, rsi = subj, rdx = cond, rcx = binds
;   Adds to *cond the tests that make subj match p, and to binds the variables it names.
;   rbx = p, r12 = subj, r13 = cond, r14 = binds, r15 = self (what the names are bound
;   to: subj, or its downcast for a class pattern)
;   [rbp-64] = loc (the pattern's, else subj's), [rbp-48] = i, [rbp-72] = a CExpr,
;   [rbp-80] = a TypeInfo, [rbp-88] = n, [rbp-96] = from-the-end flag
gen_pat:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 56
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    lea rax, [rbx+TPat.loc]           ; loc = p->loc.line ? p->loc : subj->loc
    cmp dword [rbx+TPat.loc+4], 0
    jne .have_loc
    lea rax, [r12+CExpr.loc]
.have_loc:
    mov rcx, [rax]
    mov [rbp-64], rcx
    mov ecx, [rax+8]
    mov [rbp-56], ecx
    mov r15, r12
    mov eax, [rbx+TPat.kind]
    lea rcx, [gen_table]
    jmp [rcx+rax*8]

.bool:                                ; cond &&= subj, or !subj
    mov rdi, r12
    call ce_copy
    cmp dword [rbx+TPat.tag], 0
    jne .bool_and
    mov rdi, rax
    call ce_not
.bool_and:
    mov rdi, r13
    mov rsi, rax
    call cond_and
    jmp .names

.num:
    cmp dword [rbx+TPat.tag], 1
    je .num_one
    mov rax, [rbx+TPat.lo]
    inc rax
    cmp rax, [rbx+TPat.hi]
    je .num_one
    mov edi, OP_GE                    ; subj >= lo && subj <= hi - 1
    mov rsi, r12
    mov rdx, [rbx+TPat.lo]
    lea rcx, [rbp-64]
    call cmp_int
    mov rdi, r13
    mov rsi, rax
    call cond_and
    mov edi, OP_LE
    mov rsi, r12
    mov rdx, [rbx+TPat.hi]
    dec rdx
    lea rcx, [rbp-64]
    call cmp_int
    mov rdi, r13
    mov rsi, rax
    call cond_and
    jmp .names
.num_one:
    mov edi, OP_EQ
    mov rsi, r12
    mov rdx, [rbx+TPat.lo]
    lea rcx, [rbp-64]
    call cmp_int
    mov rdi, r13
    mov rsi, rax
    call cond_and
    jmp .names

.str:
    mov rdi, r12
    call ce_copy
    mov [rbp-72], rax
    mov rdi, [rbx+TPat.str]
    mov esi, [rbx+TPat.slen]
    LOC_TO_RDX_RCX rbp-64
    call ce_str
    mov edi, OP_EQ
    mov rsi, [rbp-72]
    mov rdx, rax
    LOC_TO_RCX_R8 rbp-64
    call ce_cmp
    mov rdi, r13
    mov rsi, rax
    call cond_and
    jmp .names

.none:                                ; cond &&= !has(subj)
    mov edi, CE_OPT_HAS
    mov rsi, [t_bool]
    mov rdx, r12
    lea rcx, [rbp-64]
    call mk_unary
    mov rdi, rax
    call ce_not
    mov rdi, r13
    mov rsi, rax
    call cond_and
    jmp .names

.some:                                ; cond &&= has(subj), then the present value against subs[0]
    mov edi, CE_OPT_HAS
    mov rsi, [t_bool]
    mov rdx, r12
    lea rcx, [rbp-64]
    call mk_unary
    mov rdi, r13
    mov rsi, rax
    call cond_and
    mov edi, CE_OPT_GET
    mov rsi, [rbx+TPat.type]
    mov rsi, [rsi+Type.elem]
    mov rdx, r12
    lea rcx, [rbp-64]
    call mk_unary
    mov rdi, rbx
    xor esi, esi
    mov rdx, rax
    mov rcx, r13
    mov r8, r14
    call gen_sub
    jmp .names

.enum:                                ; the tag (when there is more than one case), then the payload
    mov rdi, [rbx+TPat.type]
    call type_info
    mov [rbp-80], rax
    cmp dword [rax+TypeInfo.ncases], 1
    jle .enum_subs
    mov edi, CE_ENUM_TAG
    mov rsi, [t_int]
    mov rdx, r12
    lea rcx, [rbp-64]
    call mk_unary
    mov [rbp-72], rax
    movsxd rdi, dword [rbx+TPat.tag]
    mov rsi, [t_int]
    LOC_TO_RDX_RCX rbp-64
    call ce_int
    mov edi, OP_EQ
    mov rsi, [rbp-72]
    mov rdx, rax
    LOC_TO_RCX_R8 rbp-64
    call ce_cmp
    mov rdi, r13
    mov rsi, rax
    call cond_and
.enum_subs:
    mov dword [rbp-48], 0
.enum_loop:
    mov eax, [rbp-48]
    cmp eax, [rbx+TPat.nsubs]
    jge .names
    mov rdx, [rbx+TPat.subs]
    mov rdx, [rdx+rax*8]
    SKIP_IF_PLAIN_WILD rdx, .enum_next
    mov rcx, [rbp-80]                 ; type of ti->cases[tag].fields[i]
    mov rcx, [rcx+TypeInfo.cases]
    movsxd rsi, dword [rbx+TPat.tag]
    imul rsi, rsi, Case_size
    mov rcx, [rcx+rsi+Case.fields]
    imul rax, rax, Field_size
    mov rsi, [rcx+rax+Field.type]
    mov edi, CE_ENUM_GET
    mov rdx, r12
    lea rcx, [rbp-64]
    call mk_unary
    mov ecx, [rbx+TPat.tag]
    mov [rax+CExpr.index], ecx
    mov ecx, [rbp-48]
    mov [rax+CExpr.index2], ecx
    mov rdi, rbx
    mov esi, [rbp-48]
    mov rdx, rax
    mov rcx, r13
    mov r8, r14
    call gen_sub
.enum_next:
    inc dword [rbp-48]
    jmp .enum_loop

.tuple:
    mov dword [rbp-48], 0
.tuple_loop:
    mov eax, [rbp-48]
    cmp eax, [rbx+TPat.nsubs]
    jge .names
    mov rdx, [rbx+TPat.subs]
    mov rdx, [rdx+rax*8]
    SKIP_IF_PLAIN_WILD rdx, .tuple_next
    mov rcx, [rbx+TPat.type]          ; tuple_part(subj, i, p->type->args[i], loc)
    mov rcx, [rcx+Type.args]
    mov rdx, [rcx+rax*8]
    mov rdi, r12
    mov esi, eax
    lea rcx, [rbp-64]
    call tuple_part
    mov rdi, rbx
    mov esi, [rbp-48]
    mov rdx, rax
    mov rcx, r13
    mov r8, r14
    call gen_sub
.tuple_next:
    inc dword [rbp-48]
    jmp .tuple_loop

.class:                               ; `is` test, then the fields of the downcast value
    mov edi, CE_IS
    mov rsi, [t_bool]
    mov rdx, r12
    lea rcx, [rbp-64]
    call mk_unary
    mov rcx, [rbx+TPat.cls]
    mov [rax+CExpr.type2], rcx
    mov rdi, r13
    mov rsi, rax
    call cond_and
    mov edi, CE_DOWNCAST
    mov rsi, [rbx+TPat.cls]
    mov rdx, r12
    lea rcx, [rbp-64]
    call mk_unary
    mov r15, rax
.struct:                              ; the fields of self
    mov rdi, [rbx+TPat.cls]
    call type_info
    mov [rbp-80], rax
    mov dword [rbp-48], 0
.struct_loop:
    mov eax, [rbp-48]
    cmp eax, [rbx+TPat.nsubs]
    jge .names
    mov rdx, [rbx+TPat.subs]
    mov rdx, [rdx+rax*8]
    SKIP_IF_PLAIN_WILD rdx, .struct_next
    mov rdi, r15                      ; field_read(ce_copy(self), i, ti->fields[i].type, loc)
    call ce_copy
    mov rdi, rax
    mov esi, [rbp-48]
    mov rcx, [rbp-80]
    mov rcx, [rcx+TypeInfo.fields]
    imul rax, rsi, Field_size
    mov rdx, [rcx+rax+Field.type]
    LOC_TO_RCX_R8 rbp-64
    call field_read
    mov rdi, rbx
    mov esi, [rbp-48]
    mov rdx, rax
    mov rcx, r13
    mov r8, r14
    call gen_sub
.struct_next:
    inc dword [rbp-48]
    jmp .struct_loop

.list:                                ; length test, then the elements, then the rest
    mov eax, [rbx+TPat.nsubs]
    mov [rbp-88], eax
    mov edi, OP_EQ
    cmp byte [rbx+TPat.var_len], 0
    je .list_len
    test eax, eax
    je .list_items
    mov edi, OP_GE
.list_len:
    mov rsi, r12
    mov edx, [rbp-88]
    lea rcx, [rbp-64]
    call mk_len_cmp
    mov rdi, r13
    mov rsi, rax
    call cond_and
.list_items:
    mov dword [rbp-48], 0
.list_loop:
    mov eax, [rbp-48]
    cmp eax, [rbp-88]
    jge .list_rest
    mov rdx, [rbx+TPat.subs]
    mov rdx, [rdx+rax*8]
    SKIP_IF_PLAIN_WILD rdx, .list_next
    mov rdi, r12
    call ce_copy
    mov [rbp-72], rax
    mov eax, [rbp-48]
    cmp eax, [rbx+TPat.prefix]
    jl .from_start
    mov ecx, [rbp-88]                 ; counted from the end: index n - i
    sub ecx, eax
    movsxd rdi, ecx
    mov dword [rbp-96], 1
    jmp .make_index
.from_start:
    movsxd rdi, eax
    mov dword [rbp-96], 0
.make_index:
    mov rsi, [t_int]
    LOC_TO_RDX_RCX rbp-64
    call ce_int
    mov rdi, [rbp-72]
    mov rsi, rax
    mov rdx, [rbx+TPat.type]
    mov rdx, [rdx+Type.elem]
    xor ecx, ecx
    LOC_TO_R8_R9 rbp-64
    call ce_index
    cmp dword [rbp-96], 0
    je .index_done
    mov dword [rax+CExpr.index2], 1
.index_done:
    mov rdi, rbx
    mov esi, [rbp-48]
    mov rdx, rax
    mov rcx, r13
    mov r8, r14
    call gen_sub
.list_next:
    inc dword [rbp-48]
    jmp .list_loop
.list_rest:                           ; `..rest` binds the slice [prefix, len - suffix)
    cmp qword [rbx+TPat.rest_name], 0
    je .names
    mov edi, CE_SLICE
    mov rsi, [rbx+TPat.type]
    LOC_TO_RDX_RCX rbp-64
    call ce_new
    mov [rbp-72], rax
    mov rdi, r12
    call ce_copy
    mov rcx, [rbp-72]
    mov [rcx+CExpr.a], rax
    movsxd rdi, dword [rbx+TPat.prefix]
    mov rsi, [t_int]
    LOC_TO_RDX_RCX rbp-64
    call ce_int
    mov rcx, [rbp-72]
    mov [rcx+CExpr.b], rax
    mov rdi, r12
    lea rsi, [rbp-64]
    call mk_len
    mov [rbp-80], rax
    mov eax, [rbp-88]                 ; suffix = n - prefix
    sub eax, [rbx+TPat.prefix]
    movsxd rdi, eax
    mov rsi, [t_int]
    LOC_TO_RDX_RCX rbp-64
    call ce_int
    mov edi, OP_SUB
    mov rsi, [rbp-80]
    mov rdx, rax
    mov rcx, [t_int]
    LOC_TO_R8_R9 rbp-64
    call ce_bin
    mov byte [rax+CExpr.checked], 0
    mov rcx, [rbp-72]
    mov [rcx+CExpr.c], rax
    mov byte [rcx+CExpr.checked], 0
    mov rdi, r14
    mov rsi, [rbx+TPat.rest_name]
    mov rdx, rcx
    mov rcx, [rbx+TPat.type]
    lea r8, [rbp-64]
    call bind_push

.names:                               ; every name of the pattern is bound to self
    mov dword [rbp-48], 0
.names_loop:
    mov eax, [rbp-48]
    cmp eax, [rbx+TPat.nnames]
    jge .out
    mov rdi, r15
    call ce_copy
    mov rdx, rax
    mov eax, [rbp-48]
    mov rsi, [rbx+rax*8+TPat.names]
    mov rdi, r14
    mov rcx, [r15+CExpr.type]
    lea r8, [rbp-64]
    call bind_push
    inc dword [rbp-48]
    jmp .names_loop
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

section .rodata
align 8
gen_table:                            ; indexed by TPKind
    dq gen_pat.names                  ; TP_WILD
    dq gen_pat.bool                   ; TP_BOOL
    dq gen_pat.enum                   ; TP_ENUM
    dq gen_pat.none                   ; TP_NONE
    dq gen_pat.some                   ; TP_SOME
    dq gen_pat.tuple                  ; TP_TUPLE
    dq gen_pat.struct                 ; TP_STRUCT
    dq gen_pat.list                   ; TP_LIST
    dq gen_pat.num                    ; TP_NUM
    dq gen_pat.str                    ; TP_STR
    dq gen_pat.class                  ; TP_CLASS
section .text


; ---------------------------------------------------------------------------
; Do the arms cover everything?
;
; The pattern matrix: rows of pattern tests, one column per value still to be
; examined (Matrix { TPat ***rows; int nrows; int ncols; }, 16 bytes, so a Matrix
; returned by value comes back in rax:rdx). A Ctor is one way a value of the first
; column can be built; specializing the matrix to it replaces that column by the
; constructor's arguments.
; ---------------------------------------------------------------------------

; static Type *ctor_arg_type(Ctor *c, int i)      rdi = c, esi = i
;   The type of argument i of constructor c.
ctor_arg_type:
    mov eax, [rdi+Ctor.kind]
    cmp eax, CK_ENUM
    je .enum
    cmp eax, CK_SOME
    je .elem
    cmp eax, CK_LIST
    je .elem
    cmp eax, CK_TUPLE
    je .tuple
    cmp eax, CK_STRUCT
    je .struct
    cmp eax, CK_CLASS
    je .class
    mov rax, [t_error]
    ret
.elem:
    mov rax, [rdi+Ctor.type]
    mov rax, [rax+Type.elem]
    ret
.tuple:
    mov rax, [rdi+Ctor.type]
    mov rax, [rax+Type.args]
    mov esi, esi
    mov rax, [rax+rsi*8]
    ret
.struct:
    mov rdi, [rdi+Ctor.type]
    jmp .fields
.class:
    mov rdi, [rdi+Ctor.cls]
.fields:                              ; type_info(rdi)->fields[i].type
    push rbx
    mov ebx, esi
    call type_info
    mov rax, [rax+TypeInfo.fields]
    imul rcx, rbx, Field_size
    mov rax, [rax+rcx+Field.type]
    pop rbx
    ret
.enum:                                ; type_info(c->type)->cases[c->tag].fields[i].type
    push rbx
    push r12
    sub rsp, 8
    mov ebx, esi
    movsxd r12, dword [rdi+Ctor.tag]
    mov rdi, [rdi+Ctor.type]
    call type_info
    mov rax, [rax+TypeInfo.cases]
    imul r12, r12, Case_size
    mov rax, [rax+r12+Case.fields]
    imul rcx, rbx, Field_size
    mov rax, [rax+rcx+Field.type]
    add rsp, 8
    pop r12
    pop rbx
    ret

; static bool pat_for_ctor(TPat *p, Ctor *c, TPat **out)      rdi = p, rsi = c, rdx = out
;   Does pattern p match the values built with c? If so, out[0 .. c->arity) get its
;   sub-patterns for c's arguments.
;   rbx = p, r12 = c, r13 = out, r14d = i (or n), r15d = suffix, [rbp-48] = i
pat_for_ctor:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [rbx+TPat.kind]
    cmp eax, TP_WILD
    jne .not_wild
    xor r14d, r14d                    ; a wildcard matches everything, with wildcards inside
.wild_loop:
    cmp r14d, [r12+Ctor.arity]
    jge .true
    mov rdi, r12
    mov esi, r14d
    call ctor_arg_type
    mov rdi, rax
    call tp_wild
    mov [r13+r14*8], rax
    inc r14d
    jmp .wild_loop
.not_wild:
    mov ecx, [r12+Ctor.kind]
    cmp ecx, CK_BOOL
    je .bool
    cmp ecx, CK_NONE
    je .none
    cmp ecx, CK_SOME
    je .some
    cmp ecx, CK_ENUM
    je .enum
    cmp ecx, CK_TUPLE
    je .tuple
    cmp ecx, CK_STRUCT
    je .tuple
    cmp ecx, CK_LIST
    je .list
    cmp ecx, CK_NUM
    je .num
    cmp ecx, CK_STR
    je .str
    cmp ecx, CK_CLASS
    je .class
    jmp .false

.bool:
    cmp eax, TP_BOOL
    jne .false
    mov ecx, [rbx+TPat.tag]
    cmp ecx, [r12+Ctor.tag]
    jne .false
    jmp .true
.none:
    cmp eax, TP_NONE
    jne .false
    jmp .true
.some:
    cmp eax, TP_SOME
    jne .false
    mov rax, [rbx+TPat.subs]
    mov rax, [rax]
    mov [r13], rax
    jmp .true
.enum:
    cmp eax, TP_ENUM
    jne .false
    mov ecx, [rbx+TPat.tag]
    cmp ecx, [r12+Ctor.tag]
    jne .false
    jmp .copy_subs
.tuple:                               ; a tuple or struct constructor takes either kind
    cmp eax, TP_TUPLE
    je .copy_subs
    cmp eax, TP_STRUCT
    jne .false
.copy_subs:                           ; out[i] = p->subs[i] for the constructor's arguments
    xor ecx, ecx
    mov rdx, [rbx+TPat.subs]
.copy_loop:
    cmp ecx, [r12+Ctor.arity]
    jge .true
    mov rax, [rdx+rcx*8]
    mov [r13+rcx*8], rax
    inc ecx
    jmp .copy_loop

.list:
    cmp eax, TP_LIST
    jne .false
    mov r14d, [r12+Ctor.tag]          ; n, the length the constructor stands for
    cmp byte [rbx+TPat.var_len], 0
    jne .list_var
    cmp byte [r12+Ctor.at_least], 0   ; a fixed-length pattern matches that length exactly
    jne .false
    cmp r14d, [rbx+TPat.nsubs]
    jne .false
    xor ecx, ecx
    mov rdx, [rbx+TPat.subs]
.fixed_loop:
    cmp ecx, r14d
    jge .true
    mov rax, [rdx+rcx*8]
    mov [r13+rcx*8], rax
    inc ecx
    jmp .fixed_loop
.list_var:                            ; `[a, .., b]`: prefix, wildcards in the middle, suffix
    cmp r14d, [rbx+TPat.nsubs]
    jl .false
    mov r15d, [rbx+TPat.nsubs]        ; suffix = nsubs - prefix
    sub r15d, [rbx+TPat.prefix]
    xor ecx, ecx
    mov rdx, [rbx+TPat.subs]
.prefix_loop:
    cmp ecx, [rbx+TPat.prefix]
    jge .prefix_done
    mov rax, [rdx+rcx*8]
    mov [r13+rcx*8], rax
    inc ecx
    jmp .prefix_loop
.prefix_done:
    mov [rbp-48], ecx                 ; i = prefix
.middle_loop:
    mov eax, r14d
    sub eax, r15d                     ; n - suffix
    cmp [rbp-48], eax
    jge .suffix
    mov rdi, [r12+Ctor.type]
    mov rdi, [rdi+Type.elem]
    call tp_wild
    movsxd rcx, dword [rbp-48]
    mov [r13+rcx*8], rax
    inc dword [rbp-48]
    jmp .middle_loop
.suffix:
    xor ecx, ecx                      ; out[n - suffix + i] = subs[prefix + i]
    mov rdx, [rbx+TPat.subs]
.suffix_loop:
    cmp ecx, r15d
    jge .true
    mov eax, [rbx+TPat.prefix]
    add eax, ecx
    mov rsi, [rdx+rax*8]
    mov eax, r14d
    sub eax, r15d
    add eax, ecx
    mov [r13+rax*8], rsi
    inc ecx
    jmp .suffix_loop

.num:                                 ; the range [c->lo, c->hi) lies inside the pattern's
    cmp eax, TP_NUM
    jne .false
    cmp dword [rbx+TPat.tag], 1
    jne .num_range
    mov rax, INT64_MAX_               ; the largest value, a case of its own
    cmp [r12+Ctor.lo], rax
    sete al
    jmp .out
.num_range:
    mov rax, [rbx+TPat.lo]
    cmp rax, [r12+Ctor.lo]
    jg .false
    mov rax, [r12+Ctor.hi]
    cmp rax, [rbx+TPat.hi]
    jg .false
    jmp .true

.str:
    cmp eax, TP_STR
    jne .false
    mov edx, [rbx+TPat.slen]
    cmp edx, [r12+Ctor.slen]
    jne .false
    mov rdi, [rbx+TPat.str]
    mov rsi, [r12+Ctor.str]
    movsxd rdx, edx
    ccall memcmp
    test eax, eax
    sete al
    jmp .out

.class:                               ; a test for c's class or one of its ancestors accepts it
    cmp eax, TP_CLASS
    je .class_ok
    cmp eax, TP_STRUCT
    jne .false
.class_ok:
    mov rdi, [r12+Ctor.cls]
    mov rsi, [rbx+TPat.cls]
    call class_is_subclass
    test al, al
    je .false
    mov dword [rbp-48], 0
.class_loop:
    mov eax, [rbp-48]
    cmp eax, [r12+Ctor.arity]
    jge .true
    cmp eax, [rbx+TPat.nsubs]
    jge .class_wild
    mov rdx, [rbx+TPat.subs]
    mov rax, [rdx+rax*8]
    jmp .class_store
.class_wild:
    mov rdi, r12
    mov esi, eax
    call ctor_arg_type
    mov rdi, rax
    call tp_wild
.class_store:
    movsxd rcx, dword [rbp-48]
    mov [r13+rcx*8], rax
    inc dword [rbp-48]
    jmp .class_loop

.true:
    mov eax, 1
    jmp .out
.false:
    xor eax, eax
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static Matrix specialize(Matrix *m, Ctor *c)      rdi = m, rsi = c; returns rax:rdx
;   The rows of m that can match values built with c, with the first column replaced by
;   c's arguments.
;   rbx = m, r12 = c, r13 = the new rows, r14d = i, r15 = the new row
;   [rbp-48] = new nrows, [rbp-44] = new ncols (together the second half of the result)
specialize:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx+Matrix.ncols]       ; ncols = m->ncols - 1 + c->arity
    dec eax
    add eax, [r12+Ctor.arity]
    mov [rbp-44], eax
    mov dword [rbp-48], 0
    mov eax, [rbx+Matrix.nrows]
    lea rdi, [rax*8+8]
    call xalloc
    mov r13, rax
    xor r14d, r14d
.loop:
    cmp r14d, [rbx+Matrix.nrows]
    jge .done
    mov eax, [rbp-44]
    lea rdi, [rax*8+8]
    call xalloc
    mov r15, rax
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+r14*8]
    mov rdi, [rax]                    ; rows[i][0]
    mov rsi, r12
    mov rdx, r15
    call pat_for_ctor
    test al, al
    je .next
    mov ecx, 1                        ; row[arity + k - 1] = rows[i][k]
.copy:
    cmp ecx, [rbx+Matrix.ncols]
    jge .copied
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+r14*8]
    mov rdx, [rax+rcx*8]
    mov eax, [r12+Ctor.arity]
    add eax, ecx
    dec eax
    mov [r15+rax*8], rdx
    inc ecx
    jmp .copy
.copied:
    movsxd rax, dword [rbp-48]
    mov [r13+rax*8], r15
    inc dword [rbp-48]
.next:
    inc r14d
    jmp .loop
.done:
    mov rax, r13
    mov rdx, [rbp-48]
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static Matrix default_matrix(Matrix *m)      rdi = m; returns rax:rdx
;   The rows whose first pattern is a wildcard, without that column.
;   rbx = m, r12 = the new rows, r13d = their count, r14d = i
default_matrix:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov eax, [rbx+Matrix.nrows]
    lea rdi, [rax*8+8]
    call xalloc
    mov r12, rax
    xor r13d, r13d
    xor r14d, r14d
.loop:
    cmp r14d, [rbx+Matrix.nrows]
    jge .done
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+r14*8]              ; rows[i]
    mov rdx, [rax]
    cmp dword [rdx+TPat.kind], TP_WILD
    jne .next
    add rax, 8                        ; rows[i] + 1
    mov [r12+r13*8], rax
    inc r13d
.next:
    inc r14d
    jmp .loop
.done:
    mov eax, [rbx+Matrix.ncols]
    dec eax
    shl rax, 32
    mov edx, r13d
    or rdx, rax
    mov rax, r12
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static int cmp_i64(const void *a, const void *b)      rdi = a, rsi = b
cmp_i64:
    mov rax, [rdi]
    mov rdx, [rsi]
    cmp rax, rdx
    jl .less
    setg al
    movzx eax, al
    ret
.less:
    mov eax, -1
    ret

; static Ctor *ctor_add(VEC(Ctor) *cs, CtorKind kind, Type *type, int tag)
;   rdi = cs, esi = kind, rdx = type, ecx = tag
;   Appends a constructor (all other fields zero) and returns it.
ctor_add:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov ebx, esi
    mov r12, rdx
    mov r13d, ecx
    mov esi, Ctor_size
    call vec_slot
    mov [rax+Ctor.kind], ebx
    mov [rax+Ctor.type], r12
    mov [rax+Ctor.tag], r13d
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static Ctor *column_ctors(Matrix *m, TPat *q0, Type *t, int *n, bool *complete)
;   rdi = m, rsi = q0, rdx = t, rcx = n, r8 = complete
;   The constructors worth trying for the first column, whose values have type t.
;   *complete says whether they cover every value.
;   rbx = m, r12 = q0, r13 = t, r14 = n, r15 = complete
;   [rbp-48] = the VEC(Ctor) being built (data, len, cap), [rbp-56] = i,
;   [rbp-52] = bounded, [rbp-72] = VEC(int64_t) pts, [rbp-80] = dlo, [rbp-88] = dhi,
;   [rbp-96] = a TypeInfo / L / a pattern, [rbp-104] = has_max
column_ctors:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 72
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15, r8
    mov qword [rbp-48], 0
    mov qword [rbp-40], 0
    mov byte [r15], 0
    mov eax, [r13+Type.kind]
    cmp eax, TY_BOOL
    je .bool
    cmp eax, TY_ENUM
    je .enum
    cmp eax, TY_OPT
    je .opt
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_STRUCT
    je .struct
    cmp eax, TY_LIST
    je .list
    cmp eax, TY_CLASS
    je .class
    cmp eax, TY_STRING
    je .string
    jmp .numbers

.bool:                                ; false and true
    mov dword [rbp-56], 0
.bool_loop:
    lea rdi, [rbp-48]
    mov esi, CK_BOOL
    mov rdx, r13
    mov ecx, [rbp-56]
    call ctor_add
    inc dword [rbp-56]
    cmp dword [rbp-56], 2
    jl .bool_loop
    mov byte [r15], 1
    jmp .done

.enum:                                ; one constructor per case
    mov rdi, r13
    call type_info
    mov [rbp-96], rax
    mov dword [rbp-56], 0
.enum_loop:
    mov rax, [rbp-96]
    mov ecx, [rbp-56]
    cmp ecx, [rax+TypeInfo.ncases]
    jge .enum_done
    lea rdi, [rbp-48]
    mov esi, CK_ENUM
    mov rdx, r13
    call ctor_add
    mov rdx, [rbp-96]
    mov rdx, [rdx+TypeInfo.cases]
    movsxd rcx, dword [rbp-56]
    imul rcx, rcx, Case_size
    mov ecx, [rdx+rcx+Case.nfields]
    mov [rax+Ctor.arity], ecx
    inc dword [rbp-56]
    jmp .enum_loop
.enum_done:
    mov byte [r15], 1
    jmp .done

.opt:                                 ; none and some(value)
    lea rdi, [rbp-48]
    mov esi, CK_NONE
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    lea rdi, [rbp-48]
    mov esi, CK_SOME
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    mov dword [rax+Ctor.arity], 1
    mov byte [r15], 1
    jmp .done

.tuple:
    lea rdi, [rbp-48]
    mov esi, CK_TUPLE
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    mov ecx, [r13+Type.nargs]
    mov [rax+Ctor.arity], ecx
    mov byte [r15], 1
    jmp .done

.struct:
    mov rdi, r13
    call type_info
    mov eax, [rax+TypeInfo.nfields]
    mov [rbp-56], eax
    lea rdi, [rbp-48]
    mov esi, CK_STRUCT
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    mov ecx, [rbp-56]
    mov [rax+Ctor.arity], ecx
    mov byte [r15], 1
    jmp .done

.list:                                ; the lengths 0 .. L, and L + 1 or more, L being the longest pattern
    mov dword [rbp-96], 0
    xor ecx, ecx
.list_scan:
    cmp ecx, [rbx+Matrix.nrows]
    jge .list_q0
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+rcx*8]
    mov rax, [rax]
    cmp dword [rax+TPat.kind], TP_LIST
    jne .list_scan_next
    mov edx, [rax+TPat.nsubs]
    cmp edx, [rbp-96]
    jle .list_scan_next
    mov [rbp-96], edx
.list_scan_next:
    inc ecx
    jmp .list_scan
.list_q0:
    test r12, r12
    je .list_ctors
    cmp dword [r12+TPat.kind], TP_LIST
    jne .list_ctors
    mov edx, [r12+TPat.nsubs]
    cmp edx, [rbp-96]
    jle .list_ctors
    mov [rbp-96], edx
.list_ctors:
    mov dword [rbp-56], 0
.list_loop:
    mov eax, [rbp-96]
    inc eax                           ; L + 1
    cmp [rbp-56], eax
    jg .list_done
    lea rdi, [rbp-48]
    mov esi, CK_LIST
    mov rdx, r13
    mov ecx, [rbp-56]
    call ctor_add
    mov ecx, [rbp-56]
    mov [rax+Ctor.arity], ecx
    mov edx, [rbp-96]
    inc edx
    cmp ecx, edx
    sete byte [rax+Ctor.at_least]
    inc dword [rbp-56]
    jmp .list_loop
.list_done:
    mov byte [r15], 1
    jmp .done

.class:                               ; only the classes that are tested for
    mov dword [rbp-56], 0
.class_loop:
    mov ecx, [rbp-56]
    cmp ecx, [rbx+Matrix.nrows]
    jge .class_scanned
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+rcx*8]
    mov rax, [rax]
    cmp dword [rax+TPat.kind], TP_CLASS
    jne .class_next
    mov rdi, [rax+TPat.cls]
    mov [rbp-96], rdi
    call type_info
    mov eax, [rax+TypeInfo.nfields]
    mov [rbp-104], eax
    lea rdi, [rbp-48]
    mov esi, CK_CLASS
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    mov rcx, [rbp-96]
    mov [rax+Ctor.cls], rcx
    mov ecx, [rbp-104]
    mov [rax+Ctor.arity], ecx
.class_next:
    inc dword [rbp-56]
    jmp .class_loop
.class_scanned:
    test r12, r12                     ; the static class itself, when a struct pattern is used
    je .class_rows
    cmp dword [r12+TPat.kind], TP_STRUCT
    je .class_self
.class_rows:
    xor ecx, ecx
.class_has:
    cmp ecx, [rbx+Matrix.nrows]
    jge .done
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+rcx*8]
    mov rax, [rax]
    cmp dword [rax+TPat.kind], TP_STRUCT
    je .class_self
    inc ecx
    jmp .class_has
.class_self:
    mov rdi, r13
    call type_info
    mov eax, [rax+TypeInfo.nfields]
    mov [rbp-104], eax
    lea rdi, [rbp-48]
    mov esi, CK_CLASS
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    mov [rax+Ctor.cls], r13
    mov ecx, [rbp-104]
    mov [rax+Ctor.arity], ecx
    mov byte [r15], 1                 ; every value is at least an instance of the static class
    jmp .done

.string:                              ; the strings that are tested for
    mov dword [rbp-56], 0
.string_loop:
    mov ecx, [rbp-56]
    cmp ecx, [rbx+Matrix.nrows]
    jge .done
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+rcx*8]
    mov rax, [rax]
    cmp dword [rax+TPat.kind], TP_STR
    jne .string_next
    mov [rbp-96], rax
    lea rdi, [rbp-48]
    mov esi, CK_STR
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    mov rcx, [rbp-96]
    mov rdx, [rcx+TPat.str]
    mov [rax+Ctor.str], rdx
    mov edx, [rcx+TPat.slen]
    mov [rax+Ctor.slen], edx
.string_next:
    inc dword [rbp-56]
    jmp .string_loop

.numbers:                             ; whole numbers and chars: the intervals between the cut points
    mov rdi, r13
    call type_is_int
    test al, al
    jne .domain
    mov rax, [t_char]
    cmp r13, rax
    jne .done
.domain:
    mov rdi, r13
    call num_domain
    mov [rbp-80], rax
    mov [rbp-88], rdx
    mov [rbp-52], ecx
    mov qword [rbp-72], 0
    mov qword [rbp-64], 0
    mov qword [rbp-104], 0            ; has_max
    mov dword [rbp-56], 0
.pts_loop:                            ; for i in 0 .. nrows: the patterns of the rows, then q0
    mov ecx, [rbp-56]
    cmp ecx, [rbx+Matrix.nrows]
    jg .pts_done
    mov rax, r12
    jge .have_p
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+rcx*8]
    mov rax, [rax]
.have_p:
    test rax, rax
    je .pts_next
    cmp dword [rax+TPat.kind], TP_NUM
    jne .pts_next
    cmp dword [rax+TPat.tag], 1
    jne .pts_push
    mov qword [rbp-104], 1
    jmp .pts_next
.pts_push:
    mov [rbp-96], rax
    lea rdi, [rbp-72]
    mov esi, 8
    call vec_slot
    mov rcx, [rbp-96]
    mov rdx, [rcx+TPat.lo]
    mov [rax], rdx
    lea rdi, [rbp-72]
    mov esi, 8
    call vec_slot
    mov rcx, [rbp-96]
    mov rdx, [rcx+TPat.hi]
    mov [rax], rdx
.pts_next:
    inc dword [rbp-56]
    jmp .pts_loop
.pts_done:
    cmp dword [rbp-52], 0
    je .sort
    lea rdi, [rbp-72]                 ; the ends of the whole domain
    mov esi, 8
    call vec_slot
    mov rdx, [rbp-80]
    mov [rax], rdx
    lea rdi, [rbp-72]
    mov esi, 8
    call vec_slot
    mov rdx, [rbp-88]
    mov [rax], rdx
.sort:
    cmp dword [rbp-64], 0
    je .intervals
    mov rdi, [rbp-72]
    movsxd rsi, dword [rbp-64]
    mov edx, 8
    lea rcx, [cmp_i64]
    ccall qsort
.intervals:                           ; [pts[i], pts[i+1]) for neighbouring different points
    mov dword [rbp-56], 0
.interval_loop:
    mov eax, [rbp-56]
    inc eax
    cmp eax, [rbp-64]
    jge .intervals_done
    mov rdx, [rbp-72]
    movsxd rcx, dword [rbp-56]
    mov rax, [rdx+rcx*8]
    cmp rax, [rdx+rcx*8+8]
    je .interval_next
    lea rdi, [rbp-48]
    mov esi, CK_NUM
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    mov rdx, [rbp-72]
    movsxd rcx, dword [rbp-56]
    mov rsi, [rdx+rcx*8]
    mov [rax+Ctor.lo], rsi
    mov rsi, [rdx+rcx*8+8]
    mov [rax+Ctor.hi], rsi
.interval_next:
    inc dword [rbp-56]
    jmp .interval_loop
.intervals_done:
    cmp qword [rbp-104], 0            ; the largest value of the type as a point of its own
    je .numbers_done
    lea rdi, [rbp-48]
    mov esi, CK_NUM
    mov rdx, r13
    xor ecx, ecx
    call ctor_add
    mov rcx, INT64_MAX_
    mov [rax+Ctor.lo], rcx
    mov [rax+Ctor.hi], rcx
.numbers_done:
    mov eax, [rbp-52]                 ; complete when the domain is bounded
    mov [r15], al
.done:
    mov eax, [rbp-40]
    mov [r14], eax
    mov rax, [rbp-48]
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static Type *column_type(Matrix *m, TPat *q0)      rdi = m, rsi = q0
column_type:
    test rsi, rsi
    je .rows
    mov rax, [rsi+TPat.type]
    ret
.rows:
    cmp dword [rdi+Matrix.nrows], 0
    je .none
    mov rax, [rdi+Matrix.rows]
    mov rax, [rax]
    mov rax, [rax]
    mov rax, [rax+TPat.type]
    ret
.none:
    mov rax, [t_error]
    ret

; static bool useful_step(Matrix *m, TPat **q, Ctor *c, TPat **args, int depth)
;   rdi = m, rsi = q, rdx = c, rcx = args, r8d = depth
;   With the first column specialized to c: is q's first pattern replaced by args
;   (c's arguments) followed by the rest of q useful?
;   rbx = m, r12 = q, r13 = c, r14 = args, r15d = depth
;   [rbp-64] = the specialized Matrix, [rbp-48] = the new q
useful_step:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 24
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov r15d, r8d
    mov rdi, rbx
    mov rsi, r13
    call specialize
    mov [rbp-64], rax
    mov [rbp-56], rdx
    mov eax, [rbp-52]                 ; nq = room for the new number of columns
    lea rdi, [rax*8+8]
    call xalloc
    mov [rbp-48], rax
    xor ecx, ecx                      ; nq[k] = args[k]
.args:
    cmp ecx, [r13+Ctor.arity]
    jge .rest_start
    mov rdx, [r14+rcx*8]
    mov [rax+rcx*8], rdx
    inc ecx
    jmp .args
.rest_start:
    mov ecx, 1                        ; nq[arity + k - 1] = q[k]
.rest:
    cmp ecx, [rbx+Matrix.ncols]
    jge .go
    mov rdx, [r12+rcx*8]
    mov esi, [r13+Ctor.arity]
    add esi, ecx
    dec esi
    mov [rax+rsi*8], rdx
    inc ecx
    jmp .rest
.go:
    lea rdi, [rbp-64]
    mov rsi, rax
    lea edx, [r15+1]
    call useful
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static bool useful(Matrix *m, TPat **q, int depth)      rdi = m, rsi = q, edx = depth
;   Is there a value that the row q matches and no row of m matches?
;   rbx = m, r12 = q, r13d = depth, r14 = q0, r15 = the constructors (cs)
;   [rbp-48] = n, [rbp-44] = complete, [rbp-52] = any, [rbp-56] = i,
;   [rbp-72] = a Matrix, [rbp-80] = the current constructor, [rbp-168] = a Ctor of
;   its own, [rsp .. rsp+2048) = TPat *args[256]
useful:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 2184
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    cmp dword [rbx+Matrix.nrows], 0
    jne .rows
    mov eax, 1                        ; nothing matches
    jmp .ret
.rows:
    cmp dword [rbx+Matrix.ncols], 0
    jne .cols
    xor eax, eax                      ; a row without columns matches everything
    jmp .ret
.cols:
    cmp r13d, 200                     ; too deep: assume useful
    jle .go
    mov eax, 1
    jmp .ret
.go:
    mov r14, [r12]                    ; q0
    mov rdx, [r14+TPat.type]
    mov rdi, rbx
    mov rsi, r14
    lea rcx, [rbp-48]
    lea r8, [rbp-44]
    call column_ctors
    mov r15, rax
    cmp dword [r14+TPat.kind], TP_WILD
    jne .concrete

    ; q0 is a wildcard: useful when the default matrix is, or when some constructor is
    xor ecx, ecx                      ; all_wild
.all_wild:
    cmp ecx, [rbx+Matrix.nrows]
    jge .default
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+rcx*8]
    mov rax, [rax]
    cmp dword [rax+TPat.kind], TP_WILD
    jne .some_ctor
    inc ecx
    jmp .all_wild
.some_ctor:
    cmp byte [rbp-44], 0              ; complete?
    jne .each_ctor
.default:
    mov rdi, rbx
    call default_matrix
    mov [rbp-72], rax
    mov [rbp-64], rdx
    lea rdi, [rbp-72]
    lea rsi, [r12+8]
    lea edx, [r13+1]
    call useful
    jmp .ret
.each_ctor:
    mov dword [rbp-56], 0
.w_loop:
    mov eax, [rbp-56]
    cmp eax, [rbp-48]
    jge .ret_false
    imul rax, rax, Ctor_size
    add rax, r15
    mov [rbp-80], rax
    cmp dword [rax+Ctor.arity], 200
    jg .ret_true
    mov rdi, r14                      ; args = what a wildcard stands for in c
    mov rsi, rax
    mov rdx, rsp
    call pat_for_ctor
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [rbp-80]
    mov rcx, rsp
    lea r8d, [r13]
    call useful_step
    test al, al
    jne .ret_true
    inc dword [rbp-56]
    jmp .w_loop

.concrete:                            ; q0 has a shape: try the constructors it fits
    mov byte [rbp-52], 0
    mov dword [rbp-56], 0
.c_loop:
    mov eax, [rbp-56]
    cmp eax, [rbp-48]
    jge .c_end
    imul rax, rax, Ctor_size
    add rax, r15
    mov [rbp-80], rax
    cmp dword [rax+Ctor.arity], 200
    jg .ret_true
    mov rdi, r14
    mov rsi, rax
    mov rdx, rsp
    call pat_for_ctor
    test al, al
    je .c_next
    mov byte [rbp-52], 1
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [rbp-80]
    mov rcx, rsp
    mov r8d, r13d
    call useful_step
    test al, al
    jne .ret_true
.c_next:
    inc dword [rbp-56]
    jmp .c_loop
.c_end:
    cmp byte [rbp-52], 0
    jne .ret_false
    mov eax, [r14+TPat.kind]          ; no constructor fits: a new string, class or number
    cmp eax, TP_STR
    je .own_ctor
    cmp eax, TP_CLASS
    je .own_ctor
    cmp eax, TP_NUM
    jne .ret_true
.own_ctor:
    lea rdi, [rbp-168]                ; Ctor c = {0}
    xor eax, eax
    mov ecx, Ctor_size/8
    rep stosq
    mov rax, [r14+TPat.type]
    mov [rbp-168+Ctor.type], rax
    mov eax, [r14+TPat.kind]
    cmp eax, TP_STR
    je .own_str
    cmp eax, TP_CLASS
    je .own_class
    mov dword [rbp-168+Ctor.kind], CK_NUM
    mov rax, [r14+TPat.lo]
    mov [rbp-168+Ctor.lo], rax
    mov rax, [r14+TPat.hi]
    mov [rbp-168+Ctor.hi], rax
    jmp .own_ready
.own_str:
    mov dword [rbp-168+Ctor.kind], CK_STR
    mov rax, [r14+TPat.str]
    mov [rbp-168+Ctor.str], rax
    mov eax, [r14+TPat.slen]
    mov [rbp-168+Ctor.slen], eax
    jmp .own_ready
.own_class:
    mov dword [rbp-168+Ctor.kind], CK_CLASS
    mov rdi, [r14+TPat.cls]
    mov [rbp-168+Ctor.cls], rdi
    call type_info
    mov eax, [rax+TypeInfo.nfields]
    mov [rbp-168+Ctor.arity], eax
.own_ready:
    mov rdi, r14
    lea rsi, [rbp-168]
    mov rdx, rsp
    call pat_for_ctor
    test al, al
    je .ret_true
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [rbp-168]
    mov rcx, rsp
    mov r8d, r13d
    call useful_step
    movzx eax, al
    jmp .ret
.ret_true:
    mov eax, 1
    jmp .ret
.ret_false:
    xor eax, eax
.ret:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static char *ctor_text(Ctor *c, char **args)      rdi = c, rsi = args
;   The text of constructor c as a pattern, with args as the text of its arguments.
;   rbx = c, r12 = args, r13d = i, [rbp-72] = SB b, [rbp-80] = the type_info, [rbp-88]
;   = "no field written yet" flag, [rbp-96] = the struct or class type
ctor_text:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 72
    mov rbx, rdi
    mov r12, rsi
    mov qword [rbp-72], 0             ; SB b = {0}
    mov qword [rbp-64], 0
    mov qword [rbp-56], 0
    mov eax, [rbx+Ctor.kind]
    cmp eax, CK_BOOL
    je .bool
    cmp eax, CK_NONE
    je .none
    cmp eax, CK_SOME
    je .some
    cmp eax, CK_ENUM
    je .enum
    cmp eax, CK_TUPLE
    je .tuple
    cmp eax, CK_STRUCT
    je .struct
    cmp eax, CK_CLASS
    je .struct
    cmp eax, CK_LIST
    je .list
    cmp eax, CK_NUM
    je .num
    lea rax, [s_underscore]           ; CK_STR
    jmp .ret
.bool:
    lea rax, [s_false]
    cmp dword [rbx+Ctor.tag], 0
    je .ret
    lea rax, [s_true]
    jmp .ret
.none:
    lea rax, [s_none]
    jmp .ret
.some:
    mov rax, [r12]
    jmp .ret
.enum:                                ; Name or Name(a, b)
    mov rdi, [rbx+Ctor.type]
    call type_info
    movsxd rcx, dword [rbx+Ctor.tag]
    imul rcx, rcx, Case_size
    mov rax, [rax+TypeInfo.cases]
    mov rsi, [rax+rcx+Case.name]
    lea rdi, [rbp-72]
    call sb_puts
    cmp dword [rbx+Ctor.arity], 0
    je .finish
    lea rdi, [rbp-72]
    mov esi, '('
    call sb_putc
    call .args_list
    lea rdi, [rbp-72]
    mov esi, ')'
    call sb_putc
    jmp .finish
.tuple:                               ; (a, b)
    lea rdi, [rbp-72]
    mov esi, '('
    call sb_putc
    call .args_list
    lea rdi, [rbp-72]
    mov esi, ')'
    call sb_putc
    jmp .finish
.struct:                              ; Name{field: a, field: b}, leaving out the wildcards
    mov rax, [rbx+Ctor.type]
    cmp dword [rbx+Ctor.kind], CK_STRUCT
    je .have_st
    mov rax, [rbx+Ctor.cls]
.have_st:
    mov [rbp-96], rax
    mov rdi, rax
    call type_info
    mov [rbp-80], rax
    mov rax, [rbp-96]
    mov rax, [rax+Type.decl]
    mov rsi, [rax+TypeDecl.name]
    lea rdi, [rbp-72]
    call sb_puts
    lea rdi, [rbp-72]
    mov esi, '{'
    call sb_putc
    mov dword [rbp-88], 1             ; first = true
    xor r13d, r13d
.field_loop:
    cmp r13d, [rbx+Ctor.arity]
    jge .field_done
    mov rdi, [r12+r13*8]
    lea rsi, [s_underscore]
    ccall strcmp
    test eax, eax
    je .field_next
    cmp dword [rbp-88], 0
    jne .first
    lea rdi, [rbp-72]
    lea rsi, [s_comma]
    call sb_puts
.first:
    mov dword [rbp-88], 0
    mov rax, [rbp-80]
    mov rax, [rax+TypeInfo.fields]
    imul rcx, r13, Field_size
    mov rdx, [rax+rcx+Field.name]
    mov rcx, [r12+r13*8]
    lea rdi, [rbp-72]
    lea rsi, [f_field_val]
    xor eax, eax
    call sb_printf
.field_next:
    inc r13d
    jmp .field_loop
.field_done:
    lea rdi, [rbp-72]
    mov esi, '}'
    call sb_putc
    jmp .finish
.list:                                ; [a, b] or [a, b, ..]
    lea rdi, [rbp-72]
    mov esi, '['
    call sb_putc
    call .args_list
    cmp byte [rbx+Ctor.at_least], 0
    je .list_close
    lea rsi, [s_dots]
    cmp dword [rbx+Ctor.arity], 0
    je .dots
    lea rsi, [s_comma_dd]
.dots:
    lea rdi, [rbp-72]
    call sb_puts
.list_close:
    lea rdi, [rbp-72]
    mov esi, ']'
    call sb_putc
    jmp .finish
.num:
    mov rsi, [rbx+Ctor.lo]
    mov rax, [t_char]
    cmp [rbx+Ctor.type], rax
    jne .plain_num
    lea rdi, [rbp-72]
    cmp rsi, 32
    jl .escaped
    cmp rsi, 127
    jge .escaped
    movsx edx, sil                    ; '%c' of the character
    lea rsi, [f_char]
    xor eax, eax
    call sb_printf
    jmp .finish
.escaped:
    mov rdx, rsi
    lea rsi, [f_uchar]
    xor eax, eax
    call sb_printf
    jmp .finish
.plain_num:
    mov rdx, rsi
    lea rdi, [rbp-72]
    lea rsi, [f_int]
    xor eax, eax
    call sb_printf
.finish:                              ; xstrndup(b.data ? b.data : "", b.len)
    mov rdi, [rbp-72]
    lea rax, [s_empty]
    test rdi, rdi
    cmovz rdi, rax
    mov rsi, [rbp-64]
    call xstrndup
.ret:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
; the comma-separated texts of the arguments, appended to b (a local subroutine: `call`ed
; from the code above with the frame of ctor_text; r13d is its loop counter)
.args_list:
    sub rsp, 8
    xor r13d, r13d
.args_loop:
    cmp r13d, [rbx+Ctor.arity]
    jge .args_end
    test r13d, r13d
    je .arg
    lea rdi, [rbp-72]
    lea rsi, [s_comma]
    call sb_puts
.arg:
    lea rdi, [rbp-72]
    mov rsi, [r12+r13*8]
    call sb_puts
    inc r13d
    jmp .args_loop
.args_end:
    add rsp, 8
    ret

; static char **witness(Matrix *m, int depth)      rdi = m, esi = depth
;   The texts of a row of patterns that no row of m matches, or NULL when the rows of m
;   cover every value.
;   rbx = m, r12d = depth, r13 = t, r14 = cs, r15 = a witness w
;   [rbp-48] = n, [rbp-44] = complete, [rbp-56] = i, [rbp-72] = a Matrix, [rbp-80] = r
witness:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 40
    mov rbx, rdi
    mov r12d, esi
    cmp dword [rbx+Matrix.nrows], 0
    jne .nonempty
    mov eax, [rbx+Matrix.ncols]       ; no rows: anything is a witness
    lea rdi, [rax*8+8]
    call xalloc
    xor ecx, ecx
.blank:
    cmp ecx, [rbx+Matrix.ncols]
    jge .ret
    lea rdx, [s_underscore]
    mov [rax+rcx*8], rdx
    inc ecx
    jmp .blank
.nonempty:
    cmp dword [rbx+Matrix.ncols], 0
    je .null
    cmp r12d, 200
    jg .null
    mov rdi, rbx
    xor esi, esi
    call column_type
    mov r13, rax
    mov rdi, rbx
    xor esi, esi
    mov rdx, r13
    lea rcx, [rbp-48]
    lea r8, [rbp-44]
    call column_ctors
    mov r14, rax
    xor ecx, ecx                      ; all_wild?
.all_wild:
    cmp ecx, [rbx+Matrix.nrows]
    jge .is_all_wild
    mov rax, [rbx+Matrix.rows]
    mov rax, [rax+rcx*8]
    mov rax, [rax]
    cmp dword [rax+TPat.kind], TP_WILD
    jne .not_all_wild
    inc ecx
    jmp .all_wild
.is_all_wild:
    mov byte [rbp-44], 0              ; complete = false, n = 0
    mov dword [rbp-48], 0
    jmp .default
.not_all_wild:
    cmp byte [rbp-44], 0
    jne .try_ctors
    cmp dword [rbp-48], 0             ; not complete: still worth it for numbers
    jle .default
    mov rdi, r13
    call type_is_int
    test al, al
    jne .try_ctors
    mov rax, [t_char]
    cmp r13, rax
    jne .default
.try_ctors:
    mov dword [rbp-56], 0
.ctor_loop:
    mov eax, [rbp-56]
    cmp eax, [rbp-48]
    jge .ctors_done
    imul rax, rax, Ctor_size
    add rax, r14
    mov r15, rax                      ; r15 = &cs[i]
    cmp dword [r15+Ctor.arity], 200
    jg .ctor_next
    mov rdi, rbx
    mov rsi, r15
    call specialize
    mov [rbp-72], rax
    mov [rbp-64], rdx
    lea rdi, [rbp-72]
    lea esi, [r12+1]
    call witness
    test rax, rax
    je .ctor_next
    mov [rbp-80], rax                 ; w
    mov rdi, r15
    mov rsi, rax
    call ctor_text
    mov r15, rax                      ; the text, for r[0]
    mov eax, [rbx+Matrix.ncols]
    lea rdi, [rax*8+8]
    call xalloc
    mov [rax], r15
    mov r15d, [rbp-56]                ; arity of cs[i]
    imul r15, r15, Ctor_size
    add r15, r14
    mov r15d, [r15+Ctor.arity]
    mov ecx, 1                        ; r[k] = w[arity + k - 1]
    mov rdx, [rbp-80]
.rest:
    cmp ecx, [rbx+Matrix.ncols]
    jge .ret
    lea esi, [r15+rcx-1]
    mov rsi, [rdx+rsi*8]
    mov [rax+rcx*8], rsi
    inc ecx
    jmp .rest
.ctor_next:
    inc dword [rbp-56]
    jmp .ctor_loop
.ctors_done:
    cmp byte [rbp-44], 0
    jne .null
.default:                             ; a wildcard in front of a witness for the default matrix
    mov rdi, rbx
    call default_matrix
    mov [rbp-72], rax
    mov [rbp-64], rdx
    lea rdi, [rbp-72]
    lea esi, [r12+1]
    call witness
    test rax, rax
    je .ret                           ; rax = NULL
    mov r15, rax
    mov eax, [rbx+Matrix.ncols]
    lea rdi, [rax*8+8]
    call xalloc
    lea rdx, [s_underscore]
    mov [rax], rdx
    mov ecx, 1                        ; r[k] = w[k - 1]
.rest_default:
    cmp ecx, [rbx+Matrix.ncols]
    jge .ret
    mov rdx, [r15+rcx*8-8]
    mov [rax+rcx*8], rdx
    inc ecx
    jmp .rest_default
.null:
    xor eax, eax
.ret:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret


; ---------------------------------------------------------------------------
; Arms
; ---------------------------------------------------------------------------

; What check_arms keeps between the arms (a stack structure of check_arms; the C version
; has these as local variables of the one big function).
%define AS_ctx           0          ; FnCtx *
%define AS_subject       8          ; CExpr *
%define AS_rows          16         ; Matrix rows: the patterns of the earlier arms, one
%define AS_nrows         24         ;   row (one column) for each alternative
%define AS_ncols         28
%define AS_rows_cap      32         ; int: room in AS_rows
%define AS_none_handled  36         ; bool: an earlier arm is `none`
%define AS_failed        37         ; bool: some pattern was reported
%define AS_any_arm       38         ; bool: an arm has been done (merged is valid)
%define AS_done          40         ; CVar *: the `an arm has run` variable
%define AS_f0            48         ; Flow on entry
%define AS_merged        120        ; Flow merged over the arms so far
%define AS_st            192        ; Type * of the subject
%define AS_size          208

; static CStmt *assign_bool(CVar *v, bool val, Loc *loc)      rdi = v, esi = val, rdx = loc
;   v = val;
assign_bool:
    push rbx
    push r12
    push r13
    mov r12d, esi
    mov r13, rdx
    mov rsi, [r13]
    mov edx, [r13+8]
    call ce_var
    mov rbx, rax
    mov edi, r12d
    mov rsi, [r13]
    mov edx, [r13+8]
    call ce_bool
    mov rdi, rbx
    mov rsi, rax
    mov rdx, [r13]
    mov ecx, [r13+8]
    call cs_assign
    pop r13
    pop r12
    pop rbx
    ret

; static void stmt_push(StmtVec *v, CStmt *s)      rdi = v, rsi = s
;   vec_push(*v, s)
stmt_push:
    push rbx
    mov rbx, rsi
    mov esi, 8
    call vec_slot
    mov [rax], rbx
    pop rbx
    ret

; static void declare_loosely(FnCtx *ctx, Pat *p)      rdi = ctx, rsi = p
;   The names of a pattern that was refused are still declared, with no known type, so
;   that the body of its arm is not filled with "there is no variable" errors it caused:
;   the pattern's own name (P_BIND, P_AS), then its rest name, then the patterns inside.
;   rbx = ctx, r12 = p, r13d = i, r14 = names[i]
declare_loosely:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 24
    mov rbx, rdi
    mov r12, rsi
    xor r13d, r13d
.name_loop:
    mov r14, [r12+Pat.rest_name]      ; names[1] = p->rest_name
    cmp r13d, 1
    je .have_name
    xor r14d, r14d                    ; names[0] = p->name for P_BIND and P_AS
    mov eax, [r12+Pat.kind]
    cmp eax, P_BIND
    je .own_name
    cmp eax, P_AS
    jne .have_name
.own_name:
    mov r14, [r12+Pat.name]
.have_name:
    test r14, r14
    je .name_next
    mov rdi, r14
    lea rsi, [s_underscore]
    ccall strcmp
    test eax, eax
    je .name_next
    mov rdi, rbx
    mov rsi, r14
    xor edx, edx
    call lookup_local
    test rax, rax
    jne .name_next
    mov rdi, rbx                      ; declare_local(ctx, name, t_error, p->loc, true, true)->used = true
    mov rsi, r14
    mov rdx, [t_error]
    mov rcx, [r12+Pat.loc]
    mov r8d, [r12+Pat.loc+8]
    mov r9d, 1
    mov qword [rsp], 1
    call declare_local
    mov byte [rax+CVar.used], 1
.name_next:
    inc r13d
    cmp r13d, 2
    jl .name_loop
    mov rsi, [r12+Pat.inner]
    test rsi, rsi
    je .subs
    mov rdi, rbx
    call declare_loosely
.subs:
    xor r13d, r13d
.sub_loop:
    cmp r13d, [r12+Pat.nsubs]
    jge .done
    mov rax, [r12+Pat.subs]
    mov rdi, rbx
    mov rsi, [rax+r13*8]
    call declare_loosely
    inc r13d
    jmp .sub_loop
.done:
    add rsp, 24
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static void arm_one(ArmState *as, Arm *arm)      rdi = as, rsi = arm
;   Checks one arm: lowers its patterns, reports an unreachable arm, and emits
;   `if (!done && <tests>) { <bindings>; [if (guard)] { done = true; <body> } }`.
;   rbx = as, r12 = arm, r13 = ctx, r14 = alts (the arm's lowered patterns), r15d = k / b
;   [rbp-48] = arm_failed, [rbp-44] = arm_useful, [rbp-64] = StmtVec inner,
;   [rbp-80] = StmtVec bodyv, [rbp-88] = the saved ctx->out, [rbp-96] = cond,
;   [rbp-104] = outer_if, [rbp-120] = Binds, [rbp-152] = a CVar / the guard's CExpr,
;   [rbp-156] = the narrowing mark
arm_one:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 168
    mov rbx, rdi
    mov r12, rsi
    mov r13, [rbx+AS_ctx]
    mov eax, [r12+Arm.npats]
    lea rdi, [rax*8+8]
    call xalloc
    mov r14, rax
    mov dword [rbp-48], 0
    mov dword [rbp-44], 0
    xor r15d, r15d
.lower_loop:
    cmp r15d, [r12+Arm.npats]
    jge .lowered
    mov rdx, [r12+Arm.pats]           ; alts[k] = lower_pat(ctx, arm->pats[k], st, none_handled)
    mov rsi, [rdx+r15*8]
    mov rdi, r13
    mov rdx, [rbx+AS_st]
    movzx ecx, byte [rbx+AS_none_handled]
    call lower_pat
    mov [r14+r15*8], rax
    cmp byte [rax+TPat.failed], 0
    je .check_useful
    mov dword [rbp-48], 1
    jmp .lower_next
.check_useful:
    lea rdi, [rbx+AS_rows]            ; is the alternative useful after the arms above?
    lea rsi, [r14+r15*8]
    xor edx, edx
    call useful
    test al, al
    je .lower_next
    mov dword [rbp-44], 1
.lower_next:
    inc r15d
    jmp .lower_loop
.lowered:
    cmp dword [rbp-48], 0
    je .reachable_check
    mov byte [rbx+AS_failed], 1
    jmp .begin
.reachable_check:
    cmp dword [rbp-44], 0
    jne .begin
    cmp byte [rbx+AS_failed], 0
    jne .begin
    ERROR_AT r12+Arm.loc, m_unreachable
.begin:
    lea rdi, [r13+FnCtx.flow]         ; ctx->flow = f0
    lea rsi, [rbx+AS_f0]
    mov ecx, Flow_size/8
    rep movsq
    mov rdi, r13
    call push_scope
    xor eax, eax                      ; inner = {0}, bodyv = {0}
    mov [rbp-64], rax
    mov [rbp-56], rax
    mov [rbp-80], rax
    mov [rbp-72], rax
    mov rax, [r13+FnCtx.out]
    mov [rbp-88], rax
    mov qword [rbp-96], 0             ; cond = NULL
    mov edi, CS_IF                    ; outer_if = cs_new(CS_IF, arm->loc)
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call cs_new
    mov [rbp-104], rax
    cmp dword [rbp-48], 0
    jne .failed_arm
    cmp dword [r12+Arm.npats], 1
    jne .several

    ; one pattern: its tests and bindings
    mov qword [rbp-120], 0
    mov qword [rbp-112], 0
    mov rdi, [r14]
    mov rsi, [rbx+AS_subject]
    lea rdx, [rbp-96]
    lea rcx, [rbp-120]
    call gen_pat
    lea rax, [rbp-64]
    mov [r13+FnCtx.out], rax          ; ctx->out = &inner
    mov dword [rbp-144], 0
.bind_loop:
    mov eax, [rbp-144]
    cmp eax, [rbp-112]
    jge .binds_done
    imul rax, rax, Bind_size
    add rax, [rbp-120]
    mov r15, rax                      ; r15 = &binds[b]
    mov rdi, r13                      ; v = declare_local(ctx, name, type, loc, true, true)
    mov rsi, [r15+Bind.name]
    mov rdx, [r15+Bind.type]
    mov rcx, [r15+Bind.loc]
    mov r8d, [r15+Bind.loc+8]
    mov r9d, 1
    sub rsp, 16
    mov qword [rsp], 1
    call declare_local
    add rsp, 16
    mov byte [rax+CVar.used], 1
    mov rdi, rax                      ; emit(ctx, cs_let(v, value, loc))
    mov rsi, [r15+Bind.value]
    mov rdx, [r15+Bind.loc]
    mov ecx, [r15+Bind.loc+8]
    call cs_let
    mov rdi, r13
    mov rsi, rax
    call emit
    inc dword [rbp-144]
    jmp .bind_loop
.binds_done:
    mov rdi, [rbx+AS_done]            ; outer_if->e = !done && cond
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call ce_var
    mov rdi, rax
    call ce_not
    mov rcx, [rbp-96]
    test rcx, rcx
    je .set_cond
    mov rdi, rax
    mov rsi, rcx
    call ce_and
.set_cond:
    mov rcx, [rbp-104]
    mov [rcx+CStmt.e], rax
    jmp .guard_and_body

.failed_arm:                          ; still check the body, so its own mistakes are reported
    lea rax, [rbp-64]
    mov [r13+FnCtx.out], rax
    xor r15d, r15d                    ; with the names of its patterns declared loosely
.loose_loop:
    cmp r15d, [r12+Arm.npats]
    jge .guard_and_body
    mov rax, [r12+Arm.pats]
    mov rdi, r13
    mov rsi, [rax+r15*8]
    call declare_loosely
    inc r15d
    jmp .loose_loop

.several:                             ; alternatives sharing one body
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    lea rcx, [rbp-64]
    lea r8, [rbp-80]
    mov r9, [rbp-104]
    call arm_multi
    jmp .arm_done

.guard_and_body:
    mov qword [rbp-152], 0            ; g = the guard checked as a condition
    cmp qword [r12+Arm.guard], 0
    je .guard_done
    cmp dword [rbp-48], 0
    jne .guard_of_failed
    mov rdi, r13
    mov rsi, [r12+Arm.guard]
    lea rdx, [m_arm_cond]
    call check_cond
    mov [rbp-152], rax
    jmp .guard_done
.guard_of_failed:                     ; the guard is checked loosely, for its own mistakes
    mov rdi, r13
    mov rsi, [r12+Arm.guard]
    xor edx, edx
    call check_expr
.guard_done:
    mov eax, [r13+FnCtx.narrows+Vec_len]
    mov [rbp-156], eax                ; mark
    cmp qword [r12+Arm.guard], 0
    je .no_narrow
    mov rdi, r13
    mov rsi, [r12+Arm.guard]
    mov edx, 1
    call narrow_from_cond
.no_narrow:
    mov rdi, [rbx+AS_done]            ; bodyv: done = true; <the body>
    mov esi, 1
    lea rdx, [r12+Arm.loc]
    call assign_bool
    lea rdi, [rbp-80]
    mov rsi, rax
    call stmt_push
    mov rdi, r13
    mov rsi, [r12+Arm.body]
    lea rdx, [rbp-80]
    call check_body_stmts
    mov rdi, r13
    mov esi, [rbp-156]
    call pop_narrows
    cmp qword [rbp-152], 0
    je .emit_plain
    mov edi, CS_IF                    ; if (guard) { bodyv }
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call cs_new
    mov rcx, [rbp-152]
    mov [rax+CStmt.e], rcx
    mov rcx, [rbp-80]
    mov [rax+CStmt.body], rcx
    mov ecx, [rbp-72]
    mov [rax+CStmt.nbody], ecx
    mov rdi, r13
    mov rsi, rax
    call emit
    jmp .after_body
.emit_plain:
    xor r15d, r15d
.plain_loop:
    cmp r15d, [rbp-72]
    jge .after_body
    mov rax, [rbp-80]
    mov rsi, [rax+r15*8]
    mov rdi, r13
    call emit
    inc r15d
    jmp .plain_loop
.after_body:
    mov rcx, [rbp-104]
    cmp qword [rcx+CStmt.e], 0
    jne .arm_done
    mov rdi, [rbx+AS_done]            ; outer_if->e = !done
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call ce_var
    mov rdi, rax
    call ce_not
    mov rcx, [rbp-104]
    mov [rcx+CStmt.e], rax

.arm_done:
    mov rdi, r13
    call pop_scope
    mov rax, [rbp-88]
    mov [r13+FnCtx.out], rax          ; ctx->out = save
    mov rcx, [rbp-104]
    mov rax, [rbp-64]
    mov [rcx+CStmt.body], rax
    mov eax, [rbp-56]
    mov [rcx+CStmt.nbody], eax
    mov rdi, r13
    mov rsi, rcx
    call emit
    cmp byte [rbx+AS_any_arm], 0      ; merged = any_arm ? flow_merge(merged, ctx->flow) : ctx->flow
    jne .merge
    lea rdi, [rbx+AS_merged]
    lea rsi, [r13+FnCtx.flow]
    mov ecx, Flow_size/8
    rep movsq
    jmp .merged
.merge:
    sub rsp, 2*Flow_size+0            ; the two Flow arguments, by value, on the stack
    mov rdi, rsp
    lea rsi, [rbx+AS_merged]
    mov ecx, Flow_size/8
    rep movsq
    lea rsi, [r13+FnCtx.flow]         ; rdi now follows the first copy
    mov ecx, Flow_size/8
    rep movsq
    lea rdi, [rbx+AS_merged]          ; the Flow result, through the hidden pointer
    call flow_merge
    add rsp, 2*Flow_size
.merged:
    mov byte [rbx+AS_any_arm], 1
    cmp qword [r12+Arm.guard], 0      ; an arm without guard counts for the arms below it
    jne .arm_end
    cmp dword [rbp-48], 0
    jne .arm_end
    xor r15d, r15d
.row_loop:
    cmp r15d, [r12+Arm.npats]
    jge .arm_end
    mov eax, [rbx+AS_nrows]
    cmp eax, [rbx+AS_rows_cap]
    jl .have_room
    mov eax, [rbx+AS_rows_cap]        ; double the room
    add eax, eax
    mov [rbx+AS_rows_cap], eax
    lea rdi, [rax*8]
    call xalloc
    mov rdi, rax
    mov rsi, [rbx+AS_rows]
    mov [rbx+AS_rows], rax
    movsxd rdx, dword [rbx+AS_nrows]
    shl rdx, 3
    ccall memcpy
.have_room:
    mov edi, 16                       ; a row of one column
    call xalloc
    mov rcx, [r14+r15*8]
    mov [rax], rcx
    movsxd rdx, dword [rbx+AS_nrows]
    mov rsi, [rbx+AS_rows]
    mov [rsi+rdx*8], rax
    inc dword [rbx+AS_nrows]
    cmp dword [rcx+TPat.kind], TP_NONE
    jne .row_next
    mov byte [rbx+AS_none_handled], 1
.row_next:
    inc r15d
    jmp .row_loop
.arm_end:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static void arm_multi(ArmState *as, Arm *arm, TPat **alts, StmtVec *inner, StmtVec *bodyv,
;                       CStmt *outer_if)
;   rdi = as, rsi = arm, rdx = alts, rcx = inner, r8 = bodyv, r9 = outer_if
;   The arm has several alternative patterns for one body: a flag m says that some
;   alternative matched, and every variable gets its value from the one that did.
;   rbx = as, r12 = arm, r13 = ctx, r14 = alts, r15 = inner
;   [rbp-48] = bodyv, [rbp-56] = outer_if, [rbp-80] = Binds first, [rbp-96] = Binds bk,
;   [rbp-112] = StmtVec hit, [rbp-120] = c0, [rbp-128] = ck, [rbp-136] = m,
;   [rbp-144] = vars, [rbp-152] = k, [rbp-156] = b, [rbp-160] = j, [rbp-176] = mif,
;   [rbp-184] = g, [rbp-188] = mark, [rbp-200] = a Bind
arm_multi:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 168
    mov rbx, rdi
    mov r12, rsi
    mov r14, rdx
    mov r15, rcx
    mov r13, [rbx+AS_ctx]
    mov [rbp-48], r8
    mov [rbp-56], r9
    mov qword [rbp-80], 0             ; first = {0}
    mov qword [rbp-72], 0
    mov qword [rbp-120], 0            ; c0 = NULL
    mov rdi, [r14]                    ; the first alternative says which variables there are
    mov rsi, [rbx+AS_subject]
    lea rdx, [rbp-120]
    lea rcx, [rbp-80]
    call gen_pat
    mov [r13+FnCtx.out], r15          ; ctx->out = &inner
    mov rdi, r13                      ; m = new_tmp(ctx, bool), initialised to false
    mov rsi, [t_bool]
    call new_tmp
    mov [rbp-136], rax
    xor edi, edi
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call ce_bool
    mov rdi, [rbp-136]
    mov rsi, rax
    mov rdx, [r12+Arm.loc]
    mov ecx, [r12+Arm.loc+8]
    call cs_let
    mov rdi, r13
    mov rsi, rax
    call emit
    mov eax, [rbp-72]                 ; vars = room for one CVar per variable
    lea rdi, [rax*8+8]
    call xalloc
    mov [rbp-144], rax
    mov dword [rbp-156], 0
.var_loop:                            ; declare each variable, without a value yet
    mov eax, [rbp-156]
    cmp eax, [rbp-72]
    jge .vars_done
    imul rax, rax, Bind_size
    add rax, [rbp-80]
    mov [rbp-200], rax
    mov rdi, r13
    mov rsi, [rax+Bind.name]
    mov rdx, [rax+Bind.type]
    mov rcx, [rax+Bind.loc]
    mov r8d, [rax+Bind.loc+8]
    mov r9d, 1
    sub rsp, 16
    mov qword [rsp], 1
    call declare_local
    add rsp, 16
    movsxd rcx, dword [rbp-156]
    mov rdx, [rbp-144]
    mov [rdx+rcx*8], rax
    mov byte [rax+CVar.used], 1
    mov rdi, rax                      ; emit(ctx, cs_let(var, NULL, loc))
    xor esi, esi
    mov rcx, [rbp-200]
    mov rdx, [rcx+Bind.loc]
    mov ecx, [rcx+Bind.loc+8]
    call cs_let
    mov rdi, r13
    mov rsi, rax
    call emit
    inc dword [rbp-156]
    jmp .var_loop
.vars_done:
    mov dword [rbp-152], 0
.alt_loop:
    mov eax, [rbp-152]
    cmp eax, [r12+Arm.npats]
    jge .alts_done
    mov qword [rbp-96], 0             ; bk = {0}, ck = NULL
    mov qword [rbp-88], 0
    mov qword [rbp-128], 0
    mov rdi, [r14+rax*8]
    mov rsi, [rbx+AS_subject]
    lea rdx, [rbp-128]
    lea rcx, [rbp-96]
    call gen_pat
    mov eax, [rbp-88]                 ; the same names, with the same types, as the first?
    cmp eax, [rbp-72]
    jne .not_same
    mov dword [rbp-156], 0
.same_b:
    mov eax, [rbp-156]
    cmp eax, [rbp-72]
    jge .is_same
    imul rax, rax, Bind_size
    add rax, [rbp-80]                 ; &first[b]
    mov rcx, [rax+Bind.name]
    mov rdx, [rax+Bind.type]
    xor esi, esi
.same_j:
    cmp esi, [rbp-88]
    jge .not_same                     ; the name is missing
    imul rdi, rsi, Bind_size
    add rdi, [rbp-96]
    cmp [rdi+Bind.name], rcx
    jne .same_next_j
    cmp [rdi+Bind.type], rdx
    jne .not_same                     ; found, with another type
    jmp .same_next_b
.same_next_j:
    inc esi
    jmp .same_j
.same_next_b:
    inc dword [rbp-156]
    jmp .same_b
.not_same:
    mov eax, [rbp-152]
    mov rdx, [r12+Arm.pats]
    mov rax, [rdx+rax*8]
    ERROR_AT rax+Pat.loc, m_same_vars
    jmp .alt_next
.is_same:
    mov qword [rbp-112], 0            ; hit = { m = true; var = value; ... }
    mov qword [rbp-104], 0
    mov rdi, [rbp-136]
    mov esi, 1
    lea rdx, [r12+Arm.loc]
    call assign_bool
    lea rdi, [rbp-112]
    mov rsi, rax
    call stmt_push
    mov dword [rbp-156], 0
.hit_b:
    mov eax, [rbp-156]
    cmp eax, [rbp-72]
    jge .hit_done
    mov dword [rbp-160], 0
.hit_j:
    mov eax, [rbp-160]
    cmp eax, [rbp-88]
    jge .hit_next_b
    imul rax, rax, Bind_size
    add rax, [rbp-96]                 ; &bk[j]
    movsxd rcx, dword [rbp-156]
    imul rcx, rcx, Bind_size
    add rcx, [rbp-80]
    mov rsi, [rcx+Bind.name]          ; first[b].name
    cmp [rax+Bind.name], rsi
    jne .hit_next_j
    mov [rbp-200], rax
    movsxd rcx, dword [rbp-156]
    mov rdx, [rbp-144]
    mov rdi, [rdx+rcx*8]              ; vars[b]
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call ce_var
    mov rcx, [rbp-200]
    mov rdi, rax
    mov rsi, [rcx+Bind.value]
    mov rdx, [r12+Arm.loc]
    mov ecx, [r12+Arm.loc+8]
    call cs_assign
    lea rdi, [rbp-112]
    mov rsi, rax
    call stmt_push
.hit_next_j:
    inc dword [rbp-160]
    jmp .hit_j
.hit_next_b:
    inc dword [rbp-156]
    jmp .hit_b
.hit_done:
    mov edi, CS_IF                    ; if (!m && ck) { hit }
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call cs_new
    mov [rbp-176], rax
    mov rdi, [rbp-136]
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call ce_var
    mov rdi, rax
    call ce_not
    mov rcx, [rbp-128]
    test rcx, rcx
    je .set_alt_cond
    mov rdi, rax
    mov rsi, rcx
    call ce_and
.set_alt_cond:
    mov rcx, [rbp-176]
    mov [rcx+CStmt.e], rax
    mov rax, [rbp-112]
    mov [rcx+CStmt.body], rax
    mov eax, [rbp-104]
    mov [rcx+CStmt.nbody], eax
    mov rdi, r13
    mov rsi, rcx
    call emit
.alt_next:
    inc dword [rbp-152]
    jmp .alt_loop
.alts_done:
    mov rdi, [rbx+AS_done]            ; outer_if->e = !done
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call ce_var
    mov rdi, rax
    call ce_not
    mov rcx, [rbp-56]
    mov [rcx+CStmt.e], rax
    mov edi, CS_IF                    ; mif = the `if (m ...)` that runs the shared body
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call cs_new
    mov [rbp-176], rax
    mov qword [rbp-184], 0            ; g = the guard
    cmp qword [r12+Arm.guard], 0
    je .no_guard
    mov rdi, r13
    mov rsi, [r12+Arm.guard]
    lea rdx, [m_arm_cond]
    call check_cond
    mov [rbp-184], rax
.no_guard:
    mov eax, [r13+FnCtx.narrows+Vec_len]
    mov [rbp-188], eax
    cmp qword [r12+Arm.guard], 0
    je .no_narrow
    mov rdi, r13
    mov rsi, [r12+Arm.guard]
    mov edx, 1
    call narrow_from_cond
.no_narrow:
    mov rdi, [rbx+AS_done]            ; bodyv: done = true; <the body>
    mov esi, 1
    lea rdx, [r12+Arm.loc]
    call assign_bool
    mov rdi, [rbp-48]
    mov rsi, rax
    call stmt_push
    mov rdi, r13
    mov rsi, [r12+Arm.body]
    mov rdx, [rbp-48]
    call check_body_stmts
    mov rdi, r13
    mov esi, [rbp-188]
    call pop_narrows
    mov rdi, [rbp-136]                ; mif->e = g ? m && g : m
    mov rsi, [r12+Arm.loc]
    mov edx, [r12+Arm.loc+8]
    call ce_var
    mov rcx, [rbp-184]
    test rcx, rcx
    je .set_mif
    mov rdi, rax
    mov rsi, rcx
    call ce_and
.set_mif:
    mov rcx, [rbp-176]
    mov [rcx+CStmt.e], rax
    mov rdx, [rbp-48]
    mov rax, [rdx]
    mov [rcx+CStmt.body], rax
    mov eax, [rdx+Vec_len]
    mov [rcx+CStmt.nbody], eax
    mov rdi, r13
    mov rsi, rcx
    call emit
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static void missing_report(FnCtx *ctx, Type *st, Matrix *rows, Loc *loc, const char *what)
;   rdi = ctx, rsi = st, rdx = rows, rcx = loc, r8 = what
;   Lists up to five values the arms do not match (each found witness is covered by a
;   made-up row, then the next one is looked for) and reports them at loc.
;   rbx = ctx, r12 = st, r13 = loc, r14 = what, r15 = a witness / the constructors
;   [rbp-64] = cur (a Matrix), [rbp-88] = SB missing, [rbp-92] = count, [rbp-96] = round,
;   [rbp-100] = n, [rbp-104] = complete, [rbp-108] = i, [rbp-120] = cover,
;   [rbp-128 .. -137] = Matrix s, [rbp-144] = the constructor, [rbp-152] = a TPat / array,
;   [rbp-156] = k
missing_report:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 120
    mov rbx, rdi
    mov r12, rsi
    mov r13, rcx
    mov r14, r8
    mov rax, [rdx]                    ; cur = rows
    mov [rbp-64], rax
    mov rax, [rdx+8]
    mov [rbp-56], rax
    mov qword [rbp-88], 0             ; SB missing = {0}
    mov qword [rbp-80], 0
    mov qword [rbp-72], 0
    mov dword [rbp-92], 0
    mov dword [rbp-96], 0
.round_loop:
    cmp dword [rbp-96], 6
    jge .rounds_done
    lea rdi, [rbp-64]
    xor esi, esi
    call witness
    test rax, rax
    je .rounds_done
    mov r15, rax
    cmp dword [rbp-92], 5
    jne .add_witness
    lea rdi, [rbp-88]                 ; a sixth one: just say there are more
    lea rsi, [s_comma_dots]
    call sb_puts
    jmp .rounds_done
.add_witness:
    cmp dword [rbp-92], 0
    je .first_witness
    lea rdi, [rbp-88]
    lea rsi, [s_comma]
    call sb_puts
.first_witness:
    lea rdi, [rbp-88]
    mov rsi, [r15]
    call sb_puts
    inc dword [rbp-92]
    mov qword [rbp-120], 0            ; cover = NULL
    lea rdi, [rbp-64]
    xor esi, esi
    mov rdx, r12
    lea rcx, [rbp-100]
    lea r8, [rbp-104]
    call column_ctors
    mov r15, rax
    mov dword [rbp-108], 0
.cover_loop:                          ; a constructor whose rows still leave a witness
    mov eax, [rbp-108]
    cmp eax, [rbp-100]
    jge .cover_done
    cmp qword [rbp-120], 0
    jne .cover_done
    imul rax, rax, Ctor_size
    add rax, r15
    mov [rbp-144], rax
    lea rdi, [rbp-64]
    mov rsi, rax
    call specialize
    mov [rbp-136], rax
    mov [rbp-128], rdx
    lea rdi, [rbp-136]
    xor esi, esi
    call witness
    test rax, rax
    je .cover_next
    mov rdi, r12
    call tp_wild
    mov [rbp-152], rax
    mov rdx, [rbp-144]
    mov ecx, [rdx+Ctor.kind]
    cmp ecx, CK_ENUM
    jne .not_enum
    mov dword [rax+TPat.kind], TP_ENUM
    mov ecx, [rdx+Ctor.tag]
    mov [rax+TPat.tag], ecx
    jmp .shape
.not_enum:
    cmp ecx, CK_BOOL
    jne .not_bool
    mov dword [rax+TPat.kind], TP_BOOL
    mov ecx, [rdx+Ctor.tag]
    mov [rax+TPat.tag], ecx
    jmp .shape
.not_bool:
    cmp ecx, CK_NONE
    jne .not_none
    mov dword [rax+TPat.kind], TP_NONE
    jmp .shape
.not_none:
    cmp ecx, CK_SOME
    jne .not_some
    mov dword [rax+TPat.kind], TP_SOME
    jmp .shape
.not_some:
    cmp ecx, CK_LIST
    jne .cover_next                   ; no test for this constructor: it cannot be covered
    mov dword [rax+TPat.kind], TP_LIST
    mov cl, [rdx+Ctor.at_least]
    mov [rax+TPat.var_len], cl
    mov ecx, [rdx+Ctor.tag]
    mov [rax+TPat.prefix], ecx
.shape:
    mov ecx, [rdx+Ctor.arity]         ; wildcards for its arguments
    mov [rax+TPat.nsubs], ecx
    lea rdi, [rcx*8+8]
    call xalloc
    mov rdx, [rbp-152]
    mov [rdx+TPat.subs], rax
    mov dword [rbp-156], 0
.arg_loop:
    mov eax, [rbp-156]
    mov rdx, [rbp-144]
    cmp eax, [rdx+Ctor.arity]
    jge .args_done
    mov rdi, rdx
    mov esi, eax
    call ctor_arg_type
    mov rdi, rax
    call tp_wild
    mov rdx, [rbp-152]
    mov rdx, [rdx+TPat.subs]
    movsxd rcx, dword [rbp-156]
    mov [rdx+rcx*8], rax
    inc dword [rbp-156]
    jmp .arg_loop
.args_done:
    mov rax, [rbp-152]
    mov [rbp-120], rax                ; cover = p
.cover_next:
    inc dword [rbp-108]
    jmp .cover_loop
.cover_done:
    cmp qword [rbp-120], 0
    je .rounds_done
    mov eax, [rbp-56]                 ; a copy of cur's rows with the cover row added
    lea rdi, [rax*8+16]
    call xalloc
    mov [rbp-152], rax
    mov rdi, rax
    mov rsi, [rbp-64]
    movsxd rdx, dword [rbp-56]
    shl rdx, 3
    ccall memcpy
    mov edi, 16
    call xalloc
    mov rcx, [rbp-120]
    mov [rax], rcx
    movsxd rdx, dword [rbp-56]
    mov rsi, [rbp-152]
    mov [rsi+rdx*8], rax
    mov [rbp-64], rsi
    inc dword [rbp-56]
    inc dword [rbp-96]
    jmp .round_loop
.rounds_done:
    cmp dword [rbp-92], 0
    je .out
    mov rdi, r14                      ; "the cases ..." read as a plural noun: "do"
    lea rsi, [s_the_cases]
    mov edx, 9
    ccall strncmp
    mov r15d, eax
    lea rdi, [rbp-88]                 ; the only missing example is `_`: nothing can be named
    call sb_str
    mov rdi, rax
    lea rsi, [s_underscore]
    ccall strcmp
    test eax, eax
    je .cover_any
    lea rdi, [rbp-88]
    call sb_str
    mov r9, rax
    lea r8, [s_es]
    test r15d, r15d
    jne .plural
    lea r8, [s_empty]
.plural:
    mov rcx, r14
    ERROR_AT r13, m_not_cover
    jmp .out
.cover_any:
    lea r8, [s_es]
    test r15d, r15d
    jne .plural_any
    lea r8, [s_empty]
.plural_any:
    mov rcx, r14
    ERROR_AT r13, m_not_cover_any
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; void check_arms(FnCtx *ctx, CExpr *subject, Arm *arms, int narms, Loc loc, const char *what)
;   rdi = ctx, rsi = subject, rdx = arms, ecx = narms, r8 = loc.file | loc.line << 32,
;   r9d = loc.col, [rbp+16] = what
;   Matches the evaluated subject against the arms: emits, for each arm, an `if` that
;   tests its pattern, binds its names and runs its body once; and reports arms that
;   cannot be reached and values that no arm covers.
;   rbx = the ArmState at [rbp-256], r12d = ai, r13 = ctx, r14d = narms, r15 = arms
;   [rbp-272] = loc, [rbp-280] = what
check_arms:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 248
    mov r13, rdi
    mov r15, rdx
    mov r14d, ecx
    mov [rbp-272], r8
    mov [rbp-264], r9d
    mov rax, [rbp+16]
    mov [rbp-280], rax
    lea rbx, [rbp-256]
    mov rdi, rbx                      ; the ArmState starts out zeroed
    xor eax, eax
    mov ecx, AS_size/8
    rep stosq
    mov [rbx+AS_ctx], r13
    mov [rbx+AS_subject], rsi
    mov rax, [rsi+CExpr.type]
    mov [rbx+AS_st], rax              ; st = subject->type
    mov dword [rbx+AS_ncols], 1       ; rows = { xalloc(narms * 4 + 4 pointers), 0, 1 }
    lea eax, [r14*4+4]
    mov [rbx+AS_rows_cap], eax
    lea rdi, [rax*8]
    call xalloc
    mov [rbx+AS_rows], rax
    mov rdi, r13                      ; done = a new bool temporary, false
    mov rsi, [t_bool]
    call new_tmp
    mov [rbx+AS_done], rax
    xor edi, edi
    mov rsi, [rbp-272]
    mov edx, [rbp-264]
    call ce_bool
    mov rdi, [rbx+AS_done]
    mov rsi, rax
    mov rdx, [rbp-272]
    mov ecx, [rbp-264]
    call cs_let
    mov rdi, r13
    mov rsi, rax
    call emit
    lea rdi, [rbx+AS_f0]              ; f0 = ctx->flow; merged = f0, dead
    lea rsi, [r13+FnCtx.flow]
    mov ecx, Flow_size/8
    rep movsq
    lea rdi, [rbx+AS_merged]
    lea rsi, [r13+FnCtx.flow]
    mov ecx, Flow_size/8
    rep movsq
    mov byte [rbx+AS_merged+Flow.dead], 1
    xor r12d, r12d
.arm_loop:
    cmp r12d, r14d
    jge .arms_done
    movsxd rax, r12d
    imul rax, rax, Arm_size
    lea rsi, [r15+rax]
    mov rdi, rbx
    call arm_one
    inc r12d
    jmp .arm_loop
.arms_done:
    lea rdi, [r13+FnCtx.flow]         ; ctx->flow = any_arm ? merged : f0
    lea rsi, [rbx+AS_merged]
    cmp byte [rbx+AS_any_arm], 0
    jne .copy_flow
    lea rsi, [rbx+AS_f0]
.copy_flow:
    mov ecx, Flow_size/8
    rep movsq
    cmp byte [rbx+AS_f0+Flow.dead], 0
    je .coverage
    mov byte [r13+FnCtx.flow+Flow.dead], 1
.coverage:
    cmp byte [rbx+AS_failed], 0       ; the cover check only when every pattern was fine
    jne .unreachable
    mov rdi, r13
    mov rsi, [rbx+AS_st]
    lea rdx, [rbx+AS_rows]
    lea rcx, [rbp-272]
    mov r8, [rbp-280]
    call missing_report
.unreachable:
    mov edi, CS_IF                    ; u = if (!done) unreachable
    mov rsi, [rbp-272]
    mov edx, [rbp-264]
    call cs_new
    mov r12, rax
    mov rdi, [rbx+AS_done]
    mov rsi, [rbp-272]
    mov edx, [rbp-264]
    call ce_var
    mov rdi, rax
    call ce_not
    mov [r12+CStmt.e], rax
    mov edi, 8
    call xalloc
    mov [r12+CStmt.body], rax
    mov edi, CS_UNREACHABLE
    mov rsi, [rbp-272]
    mov edx, [rbp-264]
    call cs_new
    mov rcx, [r12+CStmt.body]
    mov [rcx], rax
    mov dword [r12+CStmt.nbody], 1
    cmp byte [r13+FnCtx.flow+Flow.dead], 0
    je .emit_u
    mov edi, CS_UNREACHABLE           ; every arm leaves: nothing after the arms runs
    mov rsi, [rbp-272]
    mov edx, [rbp-264]
    call cs_new
    mov r12, rax
.emit_u:
    mov rdi, r13
    mov rsi, r12
    call emit
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; void bind_pattern(FnCtx *ctx, Pat *p, CExpr *value, bool fixed)
;   rdi = ctx, rsi = p, rdx = value, cl = fixed
;   A pattern that must always match, in a declaration or `for`: declares its names and
;   gives them their parts of the value.
;   rbx = ctx, r12 = p, r13 = value, r14d = fixed, r15 = the lowered pattern
;   [rbp-64] = Matrix, [rbp-80] = Binds, [rbp-88] = cond, [rbp-96] = b / a row
bind_pattern:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 72
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    movzx r14d, cl
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r13+CExpr.type]
    xor ecx, ecx
    call lower_pat
    mov r15, rax
    cmp byte [r15+TPat.failed], 0
    jne .out
    mov rdi, r15
    call is_irrefutable_quick
    test al, al
    jne .names
    mov edi, 16                       ; a one-row, one-column matrix: is there a witness?
    call xalloc
    mov [rax], r15
    mov [rbp-96], rax
    mov edi, 8
    call xalloc
    mov rcx, [rbp-96]
    mov [rax], rcx
    mov [rbp-64], rax
    mov dword [rbp-56], 1
    mov dword [rbp-52], 1
    lea rdi, [rbp-64]
    xor esi, esi
    call witness
    test rax, rax
    je .names
    mov rcx, [rax]
    ERROR_AT r12+Pat.loc, m_irrefutable   ; the names are declared all the same
.names:
    mov rdi, r15
    call has_names
    test al, al
    je .out
    mov qword [rbp-88], 0             ; cond = NULL, binds = {0}
    mov qword [rbp-80], 0
    mov qword [rbp-72], 0
    mov rdi, r15
    mov rsi, r13
    lea rdx, [rbp-88]
    lea rcx, [rbp-80]
    call gen_pat
    mov dword [rbp-96], 0
.bind_loop:
    mov eax, [rbp-96]
    cmp eax, [rbp-72]
    jge .out
    imul rax, rax, Bind_size
    add rax, [rbp-80]
    mov r15, rax                      ; &binds[b]
    mov rdi, rbx                      ; v = declare_local(ctx, name, type, loc, fixed, true)
    mov rsi, [r15+Bind.name]
    mov rdx, [r15+Bind.type]
    mov rcx, [r15+Bind.loc]
    mov r8d, [r15+Bind.loc+8]
    mov r9d, r14d
    sub rsp, 16
    mov qword [rsp], 1
    call declare_local
    add rsp, 16
    mov byte [rax+CVar.used], 1
    test r14d, r14d
    jne .emit
    mov byte [rax+CVar.mutated], 0
.emit:
    mov rdi, rax                      ; emit(ctx, cs_let(v, value, loc))
    mov rsi, [r15+Bind.value]
    mov rdx, [r15+Bind.loc]
    mov ecx, [r15+Bind.loc+8]
    call cs_let
    mov rdi, rbx
    mov rsi, rax
    call emit
    inc dword [rbp-96]
    jmp .bind_loop
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

section .note.GNU-stack noexec
