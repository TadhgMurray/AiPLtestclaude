; Recursive-descent parser for CSafe, written by hand in x86-64 assembly (NASM).
; It replaces src/parser.c as a whole: the one global entry point is
;     Module *parse_file(int file, const char *name, bool is_lib);
; and it builds the same syntax tree (src/ast.h), reports the same syntax errors at
; the same places, and does speculative parsing with setjmp/longjmp the same way.
;
; Conventions used throughout this file
; - System V AMD64 calling convention for every function, so each one could be
;   called from C with the signature given in its comment.
; - Every parsing function keeps `Parser *p` in rbx. FENTER (parser_macros.inc)
;   saves rbp, rbx, r12-r15 and keeps rsp 16-byte aligned; FLEAVE undoes it.
; - Locals live at [rsp + offset]; their offsets are given by %define names that
;   each function sets up for itself just before its code.
; - A Loc passed by value travels in two registers: the first holds file and line
;   (bytes 0-7), the second holds col (bytes 8-11).
; - perr reports a syntax error: when speculating (p->spec > 0) it longjmps to
;   p->spec_jmp, otherwise it prints the message and exits. Its format arguments
;   are passed in r8, r9, r10, r11 (see perr).

%include "layouts.inc"
%include "parser_macros.inc"

; While the file is being developed it can be linked with a partial C parser; the
; HYBRID switch then makes the internal functions visible to it.
%macro FUNC 1
%ifdef HYBRID
    global %1
%endif
%1:
%endmacro

extern lex, tok_name, decode_char
extern xalloc, xgrow, xstrndup, xfmt, intern
extern sb_putc, sb_puts, sb_printf, sb_str
extern src_text, src_path, error_at
extern _setjmp, longjmp, snprintf, exit, strcmp, strlen, memchr, memcpy, strtoull

global parse_file

section .rodata
empty_str:      db 0
s_underscore:   db "_", 0
s_plural:       db "s", 0
s_pct_s:        db "%s", 0
s_pct_star_s:   db "%.*s", 0

; Binary levels from loosest (index 0) to tightest, for the purely left-associative
; operators; each row holds up to five tokens and ends with 0.
align 4
bin_levels:
    dd T_PIPE, 0, 0, 0, 0
    dd T_CARET, 0, 0, 0, 0
    dd T_AMP, 0, 0, 0, 0
    dd T_SHL, T_SHR, 0, 0, 0
    dd T_PLUS, T_MINUS, T_PLUSW, T_MINUSW, 0
    dd T_STAR, T_SLASH, T_PERCENT, T_STARW, 0

section .text

; ======================================================================== basics

; _Noreturn void perr(Parser *p, Loc loc, const char *fmt, a1, a2, a3, a4)
;   rdi = p, rsi:rdx = loc, rcx = printf format, r8..r11 = up to four arguments.
; While speculating it longjmps to p->spec_jmp; otherwise it formats the message
; into a 512-byte buffer (as vsnprintf does in the C), reports it with
; error_at(loc, "%s", buf) and exits with status 1.
FUNC perr
    cmp dword [rdi + P.spec], 0
    jle .report
    mov rdi, [rdi + P.spec_jmp]
    mov esi, 1
    and rsp, -16
    call longjmp
.report:
    push rbp
    mov rbp, rsp
    and rsp, -16
    sub rsp, 528                    ; [rsp] = 7th argument of snprintf, buffer at rsp+16
    mov r12, rsi                    ; r12:r13 = loc (this function never returns)
    mov r13, rdx
    mov [rsp], r11
    mov rdx, rcx                    ; snprintf(buf, 512, fmt, a1, a2, a3, a4)
    mov rcx, r8
    mov r8, r9
    mov r9, r10
    lea rdi, [rsp + 16]
    mov esi, 512
    xor eax, eax
    call snprintf
    mov rdi, r12
    mov rsi, r13
    mov rdx, s_pct_s
    lea rcx, [rsp + 16]
    xor eax, eax
    call error_at
    mov edi, 1
    call exit

; bool accept(Parser *p, Tok k)
;   rdi = p, esi = k. Leaf. If the current token is k, steps over it and returns 1.
FUNC accept
    CUR rdi
    cmp [rax + Token.kind], esi
    jne .no
    inc dword [rdi + P.pos]
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; Token *expect(Parser *p, Tok k, const char *where)
;   rbx = p, r12d = k, r13 = where, r14 = current token, r15 = text of what was found
; Returns the token of kind k and steps over it, or reports what was expected.
FUNC expect
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    CUR rbx
    cmp [rax + Token.kind], r12d
    jne .bad
    movsxd rax, dword [rbx + P.pos]
    lea ecx, [rax + 1]
    mov [rbx + P.pos], ecx
    imul rax, rax, Token_size
    add rax, [rbx + P.toks]
    FLEAVE
.bad:
    mov r14, rax
    cmp r12d, T_SEMI
    jne .not_semi
    mov eax, [rbx + P.pos]
    test eax, eax
    jle .not_semi
    ; a missing semicolon is reported at the end of the previous token
    dec eax
    imul rax, rax, Token_size
    add rax, [rbx + P.toks]
    mov rsi, [rax + Token.loc]
    mov edx, [rax + Token.loc + 8]
    mov ecx, [rax + Token.len]
    test ecx, ecx
    jg .have_len
    mov ecx, 1
.have_len:
    add edx, ecx
    cmp dword [rax + Token.kind], T_STRING
    jne .semi_report
    add edx, 2
.semi_report:
    mov r8, r13
    PERR "expected `;` %s"
.not_semi:
    mov eax, [r14 + Token.kind]
    cmp eax, T_IDENT
    je .found_text
    cmp eax, T_TYPENAME
    je .found_text
    mov edi, eax
    call tok_name
    mov r15, rax
    jmp .have_found
.found_text:
    mov r15, [r14 + Token.text]
.have_found:
    mov edi, r12d
    call tok_name
    mov r8, rax                     ; tok_name(k)
    mov r9, r13                     ; where
    mov r10, r15                    ; found
    mov rsi, [r14 + Token.loc]
    mov edx, [r14 + Token.loc + 8]
    cmp r12d, K_AS
    jge .punct
    mov r11, empty_str
    mov eax, [r14 + Token.kind]
    cmp eax, K_AS
    jl .no_kw
    cmp eax, K_F64
    jg .no_kw
    STRLIT r11, ", which is a reserved word"
.no_kw:
    PERR "expected %s %s, but found `%s`%s"
.punct:
    PERR "expected `%s` %s, but found `%s`"

; void rewind_to(Parser *p, int pos, int nsplits)
;   rdi = p, esi = pos, edx = nsplits. Leaf. Undoes the `>>` splits made since the
; split log had nsplits entries, then goes back to token pos.
FUNC rewind_to
.loop:
    mov eax, [rdi + P.splits + V.len]
    cmp eax, edx
    jle .done
    dec eax
    mov [rdi + P.splits + V.len], eax
    mov rcx, [rdi + P.splits + V.data]
    movsxd rax, dword [rcx + rax*4]
    imul rax, rax, Token_size
    add rax, [rdi + P.toks]
    mov dword [rax + Token.kind], T_SHR
    jmp .loop
.done:
    mov [rdi + P.pos], esi
    ret

; bool is_ident(Parser *p, const char *word)
;   rbx = p. True if the current token is the plain name `word`.
FUNC is_ident
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    AT T_IDENT
    jne .no
    mov rdi, [rax + Token.text]
    mov rsi, r12
    call strcmp
    test eax, eax
    jnz .no
    mov eax, 1
    FLEAVE
.no:
    xor eax, eax
    FLEAVE

; void *vec_slot(Vec *v, int size)
;   rbx = v, r12d = element size, r13d = new capacity.
; Makes room for one more element exactly as vec_push in util.h does (capacity
; 8, then doubling, through xgrow) and returns the address of the new element,
; counting it in v->len.
FUNC vec_slot
    FENTER 0
    mov rbx, rdi
    mov r12d, esi
    mov eax, [rbx + V.len]
    cmp eax, [rbx + V.cap]
    jne .room
    mov r13d, [rbx + V.cap]
    add r13d, r13d
    jnz .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx + V.data]
    movsxd rsi, dword [rbx + V.cap]
    imul rsi, r12
    movsxd rdx, r13d
    imul rdx, r12
    call xgrow
    mov [rbx + V.data], rax
    mov [rbx + V.cap], r13d
.room:
    movsxd rax, dword [rbx + V.len]
    inc dword [rbx + V.len]
    imul rax, r12
    add rax, [rbx + V.data]
    FLEAVE

; void vec_push8(Vec *v, uint64_t x)   push an 8-byte element (a pointer)
FUNC vec_push8
    push rbx
    sub rsp, 16
    mov rbx, rsi
    mov esi, 8
    call vec_slot
    mov [rax], rbx
    add rsp, 16
    pop rbx
    ret

; void vec_push4(Vec *v, uint32_t x)   push an int
FUNC vec_push4
    push rbx
    sub rsp, 16
    mov ebx, esi
    mov esi, 4
    call vec_slot
    mov [rax], ebx
    add rsp, 16
    pop rbx
    ret

; void vec_push1(Vec *v, uint8_t x)    push a bool
FUNC vec_push1
    push rbx
    sub rsp, 16
    mov ebx, esi
    mov esi, 1
    call vec_slot
    mov [rax], bl
    add rsp, 16
    pop rbx
    ret

; void vec_push_n(Vec *v, const void *elem, int size)   push a copy of a struct
;   rbx = elem, r12 = size
FUNC vec_push_n
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rsi
    movsxd r12, edx
    mov esi, edx
    call vec_slot
    mov rdi, rax
    mov rsi, rbx
    mov rdx, r12
    call memcpy
    add rsp, 8
    pop r12
    pop rbx
    ret

; void *new_node(size_t size, int kind, Loc loc)
;   rdi = size, esi = kind, rdx:rcx = loc. A zeroed node with its kind (first int)
; and location (bytes 4..15) filled in: TypeExpr, Pat, Expr and Stmt all start so.
FUNC new_node
    push rbx
    push r12
    push r13
    mov ebx, esi
    mov r12, rdx
    mov r13d, ecx
    call xalloc
    mov [rax], ebx
    mov [rax + 4], r12
    mov [rax + 12], r13d
    pop r13
    pop r12
    pop rbx
    ret

; TypeExpr *mk_te(TEKind k, Loc loc)        edi = k, rsi:rdx = loc
FUNC mk_te
    sub rsp, 8
    mov rcx, rdx
    mov rdx, rsi
    mov esi, edi
    mov edi, TypeExpr_size
    call new_node
    add rsp, 8
    ret

; Pat *mk_pat(PKind k, Loc loc)             edi = k, rsi:rdx = loc; rest = -1
FUNC mk_pat
    sub rsp, 8
    mov rcx, rdx
    mov rdx, rsi
    mov esi, edi
    mov edi, Pat_size
    call new_node
    mov dword [rax + Pat.rest], -1
    add rsp, 8
    ret

; Expr *mk_expr(EKind k, Loc loc)           edi = k, rsi:rdx = loc
FUNC mk_expr
    sub rsp, 8
    mov rcx, rdx
    mov rdx, rsi
    mov esi, edi
    mov edi, Expr_size
    call new_node
    add rsp, 8
    ret

; Stmt *mk_stmt(SKind k, Loc loc)           edi = k, rsi:rdx = loc
FUNC mk_stmt
    sub rsp, 8
    mov rcx, rdx
    mov rdx, rsi
    mov esi, edi
    mov edi, Stmt_size
    call new_node
    add rsp, 8
    ret

; Expr *mk_binary(int op, Expr *a, Expr *b, Loc loc)
;   edi = op, rsi = a, rdx = b, rcx:r8 = loc; rbx = op, r12 = a, r13 = b
FUNC mk_binary
    FENTER 0
    mov ebx, edi
    mov r12, rsi
    mov r13, rdx
    mov edi, E_BINARY
    mov rsi, rcx
    mov rdx, r8
    call mk_expr
    mov [rax + Expr.op], ebx
    mov [rax + Expr.a], r12
    mov [rax + Expr.b], r13
    FLEAVE

; ======================================================================== types

; void expect_gt(Parser *p)
;   rbx = p. Closes a generic list: a `>`, or one half of a `>>` (the token is
; turned into `>` and its position logged so that rewind_to can undo it).
FUNC expect_gt
    FENTER 0
    mov rbx, rdi
    AT T_GT
    jne .not_gt
    NEXT
    FLEAVE
.not_gt:
    cmp dword [rax + Token.kind], T_SHR
    jne .bad
    movsxd rax, dword [rbx + P.pos]
    imul rax, rax, Token_size
    add rax, [rbx + P.toks]
    mov dword [rax + Token.kind], T_GT
    lea rdi, [rbx + P.splits]
    mov esi, [rbx + P.pos]
    call vec_push4
    FLEAVE
.bad:
    PERR_HERE "expected `>` to close the type list"

; void parse_type_args(Parser *p, TypeExpr ***out, int *n)
;   rbx = p, r12 = out, r13 = n; [rsp] = the Vec of types
FUNC parse_type_args
    FENTER V_size
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov qword [rsp + V.data], 0
    mov qword [rsp + V.len], 0
    EXPECT T_LT, "to start the type list"
.next:
    mov rdi, rbx
    call parse_type
    VPUSH rsp, rax
    ACCEPT T_COMMA
    jnz .next
    mov rdi, rbx
    call expect_gt
    mov rax, [rsp + V.data]
    mov [r12], rax
    mov eax, [rsp + V.len]
    mov [r13], eax
    FLEAVE

; bool is_basic_type_tok(Tok k)     edi = k. Leaf.
FUNC is_basic_type_tok
    mov eax, 1
    cmp edi, K_INT
    je .yes
    cmp edi, K_FLOAT
    je .yes
    cmp edi, K_BOOL
    je .yes
    cmp edi, K_BYTE
    je .yes
    cmp edi, K_CHAR
    je .yes
    cmp edi, K_STRING
    je .yes
    cmp edi, K_VOID
    je .yes
    cmp edi, K_I8
    jl .no
    cmp edi, K_F64
    jle .yes
.no:
    xor eax, eax
.yes:
    ret

; TypeExpr *parse_type_primary(Parser *p)
;   rbx = p, r12 = t (the first token), r13:r14 = its loc, r15 = node being built
;   [rsp + 0]  Vec parts       [rsp + 16] Vec inner      [rsp + 32] int save
;   [rsp + 40] TypeExpr *first
%define TP_PARTS  0
%define TP_INNER  16
%define TP_SAVE   32
%define TP_FIRST  40
FUNC parse_type_primary
    FENTER 48
    mov rbx, rdi
    CUR rbx
    mov r12, rax
    mov r13, [r12 + Token.loc]
    mov r14d, [r12 + Token.loc + 8]
    mov edi, [r12 + Token.kind]
    call is_basic_type_tok
    test eax, eax
    jz .not_basic
    ; int, float, bool, byte, char, string, void, i8 ... f64
    NEXT
    mov edi, TE_NAME
    mov rsi, r13
    mov edx, r14d
    call mk_te
    mov ecx, [r12 + Token.kind]
    mov [rax + TypeExpr.tok], ecx
    FLEAVE
.not_basic:
    mov eax, [r12 + Token.kind]
    cmp eax, K_MAP
    je .generic_kw
    cmp eax, K_SET
    je .generic_kw
    cmp eax, K_STREAM
    je .generic_kw
    cmp eax, K_PTR
    je .generic_kw
    jmp .not_generic_kw
.generic_kw:
    ; map<K, V>, set<T>, stream<T>, ptr<T>
    NEXT
    mov edi, TE_NAME
    mov rsi, r13
    mov edx, r14d
    call mk_te
    mov r15, rax
    mov ecx, [r12 + Token.kind]
    mov [r15 + TypeExpr.tok], ecx
    mov rdi, rbx
    lea rsi, [r15 + TypeExpr.args]
    lea rdx, [r15 + TypeExpr.nargs]
    call parse_type_args
    mov eax, 1                      ; want = map ? 2 : 1
    cmp dword [r12 + Token.kind], K_MAP
    jne .have_want
    mov eax, 2
.have_want:
    cmp [r15 + TypeExpr.nargs], eax
    je .generic_ok
    mov [rsp + TP_SAVE], eax
    mov edi, [r12 + Token.kind]
    call tok_name
    mov r8, rax
    movsxd r9, dword [rsp + TP_SAVE]
    mov r10, empty_str
    cmp r9d, 1
    je .one_type
    mov r10, s_plural
.one_type:
    mov rsi, r13
    mov edx, r14d
    PERR "`%s` takes %d type%s between `<` and `>`"
.generic_ok:
    mov rax, r15
    FLEAVE
.not_generic_kw:
    cmp eax, T_TYPENAME
    je .named
    cmp eax, T_IDENT
    jne .not_named
    PEEKKIND 1
    cmp eax, T_DOT
    jne .not_named
    PEEKKIND 2
    cmp eax, T_TYPENAME
    jne .not_named
.named:
    ; Name, Name<...>, module.Name, module.Name<...>
    mov edi, TE_NAME
    mov rsi, r13
    mov edx, r14d
    call mk_te
    mov r15, rax
    cmp dword [r12 + Token.kind], T_IDENT
    jne .unqualified
    mov rax, [r12 + Token.text]
    mov [r15 + TypeExpr.qual], rax
    add dword [rbx + P.pos], 2
.unqualified:
    CUR rbx
    mov rax, [rax + Token.text]
    mov [r15 + TypeExpr.name], rax
    NEXT
    AT T_LT
    jne .named_done
    mov rdi, rbx
    lea rsi, [r15 + TypeExpr.args]
    lea rdx, [r15 + TypeExpr.nargs]
    call parse_type_args
.named_done:
    mov rax, r15
    FLEAVE
.not_named:
    cmp dword [r12 + Token.kind], T_LPAREN
    jne .bad
    ; ( ... ): a tuple, a parenthesized type or a function type
    NEXT
    mov qword [rsp + TP_PARTS + V.data], 0
    mov qword [rsp + TP_PARTS + V.len], 0
    AT T_LPAREN
    jne .plain_first
    ; a nested list: either parameters of a function type, or a tuple type
    mov eax, [rbx + P.pos]
    mov [rsp + TP_SAVE], eax
    NEXT
    mov qword [rsp + TP_INNER + V.data], 0
    mov qword [rsp + TP_INNER + V.len], 0
    AT T_RPAREN
    je .inner_closed
.inner_next:
    mov rdi, rbx
    call parse_type
    VPUSH rsp + TP_INNER, rax
    ACCEPT T_COMMA
    jnz .inner_next
.inner_closed:
    EXPECT T_RPAREN, "to close the type list"
    AT T_ARROW
    jne .not_inner_fn
    NEXT
    mov edi, TE_FUNC
    mov rsi, r13
    mov edx, r14d
    call mk_te
    mov r15, rax
    mov rax, [rsp + TP_INNER + V.data]
    mov [r15 + TypeExpr.args], rax
    mov eax, [rsp + TP_INNER + V.len]
    mov [r15 + TypeExpr.nargs], eax
    mov rdi, rbx
    call parse_type
    mov [r15 + TypeExpr.ret], rax
    EXPECT T_RPAREN, "to close the function type"
    mov rax, r15
    FLEAVE
.not_inner_fn:
    mov eax, [rsp + TP_SAVE]
    mov [rbx + P.pos], eax
.plain_first:
    mov rdi, rbx
    call parse_type
    mov [rsp + TP_FIRST], rax
    AT T_ARROW
    jne .not_fn
    ; (T) => R
    NEXT
    mov edi, TE_FUNC
    mov rsi, r13
    mov edx, r14d
    call mk_te
    mov r15, rax
    mov edi, 8
    call xalloc
    mov [r15 + TypeExpr.args], rax
    mov rcx, [rsp + TP_FIRST]
    mov [rax], rcx
    mov dword [r15 + TypeExpr.nargs], 1
    mov rdi, rbx
    call parse_type
    mov [r15 + TypeExpr.ret], rax
    EXPECT T_RPAREN, "to close the function type"
    mov rax, r15
    FLEAVE
.not_fn:
    VPUSH rsp + TP_PARTS, [rsp + TP_FIRST]
.more_parts:
    ACCEPT T_COMMA
    jz .parts_done
    mov rdi, rbx
    call parse_type
    VPUSH rsp + TP_PARTS, rax
    jmp .more_parts
.parts_done:
    EXPECT T_RPAREN, "to close the type"
    cmp dword [rsp + TP_PARTS + V.len], 1
    jne .tuple
    mov rax, [rsp + TP_FIRST]
    FLEAVE
.tuple:
    mov edi, TE_TUPLE
    mov rsi, r13
    mov edx, r14d
    call mk_te
    mov rcx, [rsp + TP_PARTS + V.data]
    mov [rax + TypeExpr.args], rcx
    mov ecx, [rsp + TP_PARTS + V.len]
    mov [rax + TypeExpr.nargs], ecx
    FLEAVE
.bad:
    mov edi, [r12 + Token.kind]
    cmp edi, T_IDENT
    jne .bad_name
    mov r8, [r12 + Token.text]
    jmp .bad_report
.bad_name:
    call tok_name
    mov r8, rax
.bad_report:
    mov rsi, r13
    mov edx, r14d
    PERR "expected a type, but found `%s`"

; TypeExpr *parse_type(Parser *p)
;   rbx = p, r12 = the type so far. A primary type followed by `[]` and `?` suffixes.
FUNC parse_type
    FENTER 0
    mov rbx, rdi
    call parse_type_primary
    mov r12, rax
.suffix:
    AT T_LBRACKET
    jne .not_list
    PEEKKIND 1
    cmp eax, T_RBRACKET
    jne .not_list
    LOC_HERE
    add dword [rbx + P.pos], 2
    mov edi, TE_LIST
    call mk_te
    mov [rax + TypeExpr.elem], r12
    mov r12, rax
    jmp .suffix
.not_list:
    AT T_QUESTION
    jne .done
    LOC_HERE
    NEXT
    mov edi, TE_OPT
    call mk_te
    mov [rax + TypeExpr.elem], r12
    mov r12, rax
    jmp .suffix
.done:
    mov rax, r12
    FLEAVE

; TypeExpr *try_type(Parser *p)
;   rbx = p, r12d = save (position), r13d = slog (split log length),
;   r14 = previous spec_jmp, r15 = result; [rsp] = jmp_buf.
; Parses a type if one is there; otherwise consumes nothing and returns NULL.
; rbx, r12-r14 are set before setjmp and not changed after, so they are still
; right when longjmp comes back.
FUNC try_type
    FENTER JMPBUF_SIZE
    mov rbx, rdi
    mov r12d, [rbx + P.pos]
    mov r13d, [rbx + P.splits + V.len]
    mov r14, [rbx + P.spec_jmp]
    mov [rbx + P.spec_jmp], rsp
    inc dword [rbx + P.spec]
    mov rdi, rsp
    call _setjmp
    test eax, eax
    jnz .failed
    mov rdi, rbx
    call parse_type
    mov r15, rax
    jmp .after
.failed:
    xor r15d, r15d
.after:
    dec dword [rbx + P.spec]
    mov [rbx + P.spec_jmp], r14
    test r15, r15
    jnz .done
    mov rdi, rbx
    mov esi, r12d
    mov edx, r13d
    call rewind_to
.done:
    mov rax, r15
    FLEAVE

; bool try_targs(Parser *p, TypeExpr ***out, int *n, Tok f1, Tok f2, Tok f3)
;   `<types>` followed by one of f1, f2, f3; otherwise nothing is consumed.
;   rbx = p, r12 = out, r13 = n, r14d = save, r15d = slog (all set before setjmp)
;   [rsp] = jmp_buf; the rest of the state is in memory:
%define TT_PREV  JMPBUF_SIZE + 0       ; previous spec_jmp
%define TT_F1    JMPBUF_SIZE + 8
%define TT_F2    JMPBUF_SIZE + 12
%define TT_F3    JMPBUF_SIZE + 16
%define TT_OK    JMPBUF_SIZE + 20      ; set once the list has parsed
FUNC try_targs
    FENTER JMPBUF_SIZE + 24
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov [rsp + TT_F1], ecx
    mov [rsp + TT_F2], r8d
    mov [rsp + TT_F3], r9d
    mov dword [rsp + TT_OK], 0
    mov r14d, [rbx + P.pos]
    mov r15d, [rbx + P.splits + V.len]
    mov rax, [rbx + P.spec_jmp]
    mov [rsp + TT_PREV], rax
    mov [rbx + P.spec_jmp], rsp
    inc dword [rbx + P.spec]
    mov rdi, rsp
    call _setjmp
    test eax, eax
    jnz .after
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call parse_type_args
    mov dword [rsp + TT_OK], 1
.after:
    dec dword [rbx + P.spec]
    mov rax, [rsp + TT_PREV]
    mov [rbx + P.spec_jmp], rax
    cmp dword [rsp + TT_OK], 0
    je .undo
    CURKIND
    cmp eax, [rsp + TT_F1]
    je .yes
    cmp eax, [rsp + TT_F2]
    je .yes
    cmp eax, [rsp + TT_F3]
    je .yes
.undo:
    mov rdi, rbx
    mov esi, r14d
    mov edx, r15d
    call rewind_to
    mov qword [r12], 0
    mov dword [r13], 0
    xor eax, eax
    FLEAVE
.yes:
    mov eax, 1
    FLEAVE

; TypeExpr *try_decl_start(Parser *p)
;   rbx = p, r12d = save, r13d = slog, r14 = the type.
; A declaration starts with `type name` followed by `=` or `;`; otherwise nothing
; is consumed and NULL is returned.
FUNC try_decl_start
    FENTER 0
    mov rbx, rdi
    mov r12d, [rbx + P.pos]
    mov r13d, [rbx + P.splits + V.len]
    call try_type
    mov r14, rax
    test r14, r14
    jz .no
    AT T_IDENT
    jne .no
    PEEKKIND 1
    cmp eax, T_ASSIGN
    je .yes
    cmp eax, T_SEMI
    je .yes
.no:
    mov rdi, rbx
    mov esi, r12d
    mov edx, r13d
    call rewind_to
    xor eax, eax
    FLEAVE
.yes:
    mov rax, r14
    FLEAVE

; ======================================================================== patterns

; void utf8_put(SB *b, int64_t cp)
;   rbx = b, r12 = cp. Appends the UTF-8 encoding of cp.
FUNC utf8_put
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    cmp r12, 0x80
    jge .two
    mov rdi, rbx
    mov esi, r12d
    call sb_putc
    FLEAVE
.two:
    cmp r12, 0x800
    jge .three
    mov rsi, r12
    shr rsi, 6
    or esi, 0xC0
    mov rdi, rbx
    call sb_putc
    jmp .last
.three:
    cmp r12, 0x10000
    jge .four
    mov rsi, r12
    shr rsi, 12
    or esi, 0xE0
    mov rdi, rbx
    call sb_putc
    jmp .second_last
.four:
    mov rsi, r12
    shr rsi, 18
    or esi, 0xF0
    mov rdi, rbx
    call sb_putc
    mov rsi, r12
    shr rsi, 12
    and esi, 0x3F
    or esi, 0x80
    mov rdi, rbx
    call sb_putc
.second_last:
    mov rsi, r12
    shr rsi, 6
    and esi, 0x3F
    or esi, 0x80
    mov rdi, rbx
    call sb_putc
.last:
    mov esi, r12d
    and esi, 0x3F
    or esi, 0x80
    mov rdi, rbx
    call sb_putc
    FLEAVE

; const char *plain_string(Parser *p, Token *t, int *len)
;   Decodes a text literal that must not contain {expressions}.
;   rbx = p, r12 = t, r13 = len, r14 = s (next byte), r15 = end
;   [rsp + 0] SB b (24 bytes), [rsp + 24] int a, [rsp + 28] bool is_byte
%define PS_B     0
%define PS_A     24
%define PS_BYTE  28
FUNC plain_string
    FENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov qword [rsp + PS_B + SB.data], 0
    mov qword [rsp + PS_B + SB.len], 0
    mov qword [rsp + PS_B + SB.cap], 0
    mov r14, [r12 + Token.text]
    movsxd r15, dword [r12 + Token.len]
    add r15, r14
.loop:
    cmp r14, r15
    jae .done
    cmp byte [r14], '{'
    jne .no_brace
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    PERR "`{...}` cannot be used in text here; write `\{` for a brace"
.no_brace:
    mov dword [rsp + PS_A], 0
    mov byte [rsp + PS_BYTE], 0
    mov rdi, r14
    mov rsi, r15
    lea rdx, [rsp + PS_A]
    lea rcx, [rsp + PS_BYTE]
    call decode_char
    test rax, rax
    jns .valid
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    PERR "this text contains an escape that is not valid"
.valid:
    cmp byte [rsp + PS_BYTE], 0
    je .utf8
    lea rdi, [rsp + PS_B]
    mov esi, eax
    call sb_putc
    jmp .advance
.utf8:
    lea rdi, [rsp + PS_B]
    mov rsi, rax
    call utf8_put
.advance:
    movsxd rax, dword [rsp + PS_A]
    add r14, rax
    jmp .loop
.done:
    mov rax, [rsp + PS_B + SB.len]
    mov [r13], eax
    mov rdi, [rsp + PS_B + SB.data]
    test rdi, rdi
    jnz .have_data
    mov rdi, empty_str
.have_data:
    mov rsi, [rsp + PS_B + SB.len]
    call xstrndup
    FLEAVE

; bool pat_number(Parser *p, int64_t *out, bool *is_char)
;   rbx = p, r12 = out, r13 = is_char, r14d = neg, r15 = the magnitude.
; A character, or an integer with an optional `-` in front.
FUNC pat_number
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    xor r14d, r14d
    AT T_CHAR
    jne .not_char
    mov rcx, [rax + Token.ival]
    mov [r12], rcx
    mov byte [r13], 1
    NEXT
    mov eax, 1
    FLEAVE
.not_char:
    cmp dword [rax + Token.kind], T_MINUS
    jne .sign_done
    PEEKKIND 1
    cmp eax, T_INT
    jne .sign_done
    mov r14d, 1
    NEXT
.sign_done:
    AT T_INT
    je .int
    xor eax, eax
    FLEAVE
.int:
    mov r15, [rax + Token.ival]
    mov rax, 0x7FFFFFFFFFFFFFFF     ; INT64_MAX, or INT64_MAX + 1 after a minus
    add rax, r14
    cmp r15, rax
    jbe .fits
    PERR_HERE "this number is too large"
.fits:
    mov rax, r15
    test r14d, r14d
    jz .positive
    neg rax
.positive:
    mov [r12], rax
    mov byte [r13], 0
    NEXT
    mov eax, 1
    FLEAVE

; void parse_pattern_list(Parser *p, Pat *q)
;   After `(`: patterns separated by commas up to `)`, stored as q->subs/q->nsubs.
;   An empty list leaves them NULL/0. rbx = p, r12 = q, [rsp] = Vec.
;   (Shared by the three places in the C that read `Case(...)` sub-patterns.)
FUNC parse_pattern_list
    FENTER V_size
    mov rbx, rdi
    mov r12, rsi
    mov qword [rsp + V.data], 0
    mov qword [rsp + V.len], 0
    AT T_RPAREN
    je .closed
.next:
    mov rdi, rbx
    call parse_pattern
    VPUSH rsp, rax
    ACCEPT T_COMMA
    jnz .next
.closed:
    EXPECT T_RPAREN, "to close the pattern"
    mov rax, [rsp + V.data]
    mov [r12 + Pat.subs], rax
    mov eax, [rsp + V.len]
    mov [r12 + Pat.nsubs], eax
    FLEAVE

; Pat *parse_pattern_primary(Parser *p)
;   rbx = p, r12 = t (first token), r13:r14d = its loc, r15 = the pattern built
;   locals: see PP_* below
%define PP_V      0        ; Vec of sub-patterns
%define PP_F      16       ; Vec of field names
%define PP_LO     32       ; int64_t v
%define PP_HI     40       ; int64_t hi
%define PP_IC     48       ; bool is_char
%define PP_HC     49       ; bool hc
%define PP_NAME   56       ; const char *name
%define PP_QUAL   64       ; const char *qual
%define PP_TOK    72       ; Token *f (a field name)
FUNC parse_pattern_primary
    FENTER 80
    mov rbx, rdi
    CUR rbx
    mov r12, rax
    mov r13, [r12 + Token.loc]
    mov r14d, [r12 + Token.loc + 8]
    mov eax, [r12 + Token.kind]
    cmp eax, T_IDENT
    je .ident
    cmp eax, T_INT
    je .number
    cmp eax, T_MINUS
    je .number
    cmp eax, T_CHAR
    je .number
    cmp eax, T_STRING
    je .string
    cmp eax, K_TRUE
    je .bool
    cmp eax, K_FALSE
    je .bool
    cmp eax, K_NONE
    je .none
    cmp eax, T_TYPENAME
    je .typename
    cmp eax, T_LPAREN
    je .paren
    cmp eax, T_LBRACKET
    je .list
    mov edi, eax
    call tok_name
    mov r8, rax
    mov rsi, r13
    mov edx, r14d
    PERR "expected a pattern, but found `%s`"

.ident:
    PEEKKIND 1
    cmp eax, T_DOT
    jne .bind
    PEEKKIND 2
    cmp eax, T_TYPENAME
    jne .bind
    ; module.Case(...)
    mov edi, P_CASE
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov r15, rax
    mov rax, [r12 + Token.text]
    mov [r15 + Pat.qual], rax
    add dword [rbx + P.pos], 2
    CUR rbx
    mov rax, [rax + Token.text]
    mov [r15 + Pat.name], rax
    NEXT
    ACCEPT T_LPAREN
    jz .ret_q
    mov rdi, rbx
    mov rsi, r15
    call parse_pattern_list
    jmp .ret_q
.bind:
    NEXT
    mov rdi, [r12 + Token.text]
    mov rsi, s_underscore
    call strcmp
    test eax, eax
    jnz .named_bind
    mov edi, P_WILD
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    FLEAVE
.named_bind:
    mov edi, P_BIND
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov rcx, [r12 + Token.text]
    mov [rax + Pat.name], rcx
    FLEAVE

.number:
    mov rdi, rbx
    lea rsi, [rsp + PP_LO]
    lea rdx, [rsp + PP_IC]
    call pat_number
    test eax, eax
    jnz .have_number
    mov rsi, r13
    mov edx, r14d
    PERR "expected a pattern"
.have_number:
    AT T_DOTDOT
    jne .single_number
    NEXT
    mov rdi, rbx
    lea rsi, [rsp + PP_HI]
    lea rdx, [rsp + PP_HC]
    call pat_number
    test eax, eax
    jz .bad_range
    mov al, [rsp + PP_HC]
    cmp al, [rsp + PP_IC]
    je .range
.bad_range:
    PERR_HERE "a range pattern needs a number or character of the same kind on both sides of `..`"
.range:
    mov edi, P_RANGE
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov rcx, [rsp + PP_LO]
    mov [rax + Pat.lo], rcx
    mov rcx, [rsp + PP_HI]
    mov [rax + Pat.hi], rcx
    mov cl, [rsp + PP_IC]
    mov [rax + Pat.is_char], cl
    FLEAVE
.single_number:
    mov edi, P_INT
    cmp byte [rsp + PP_IC], 0
    je .int_kind
    mov edi, P_CHAR
.int_kind:
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov rcx, [rsp + PP_LO]
    mov [rax + Pat.lo], rcx
    mov cl, [rsp + PP_IC]
    mov [rax + Pat.is_char], cl
    FLEAVE

.string:
    NEXT
    mov edi, P_STR
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov r15, rax
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [r15 + Pat.slen]
    call plain_string
    mov [r15 + Pat.str], rax
    jmp .ret_q

.bool:
    NEXT
    mov edi, P_BOOL
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    cmp dword [r12 + Token.kind], K_TRUE
    sete byte [rax + Pat.bval]
    FLEAVE

.none:
    NEXT
    mov edi, P_NONE
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    FLEAVE

.typename:
    NEXT
    mov rax, [r12 + Token.text]
    mov [rsp + PP_NAME], rax
    mov qword [rsp + PP_QUAL], 0
    AT T_DOT
    jne .no_qual
    PEEKKIND 1
    cmp eax, T_TYPENAME
    jne .no_qual
    ; Enum.Case: the first name qualifies the second
    mov rax, [rsp + PP_NAME]
    mov [rsp + PP_QUAL], rax
    NEXT
    CUR rbx
    mov rax, [rax + Token.text]
    mov [rsp + PP_NAME], rax
    NEXT
.no_qual:
    AT T_LBRACE
    jne .not_struct
    ; Name { field, field: pattern, ... }
    NEXT
    mov edi, P_STRUCT
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov r15, rax
    mov rax, [rsp + PP_NAME]
    mov [r15 + Pat.name], rax
    mov rax, [rsp + PP_QUAL]
    mov [r15 + Pat.qual], rax
    mov qword [rsp + PP_V + V.data], 0
    mov qword [rsp + PP_V + V.len], 0
    mov qword [rsp + PP_F + V.data], 0
    mov qword [rsp + PP_F + V.len], 0
.field:
    AT T_RBRACE
    je .fields_done
    EXPECT T_IDENT, "as a field name in the pattern"
    mov [rsp + PP_TOK], rax
    ACCEPT T_COLON
    jz .field_shorthand
    mov rdi, rbx
    call parse_pattern
    mov r12, rax                    ; r12 (t) is no longer needed: the sub-pattern
    jmp .field_have
.field_shorthand:
    mov rcx, [rsp + PP_TOK]
    mov edi, P_BIND
    mov rsi, [rcx + Token.loc]
    mov edx, [rcx + Token.loc + 8]
    call mk_pat
    mov rcx, [rsp + PP_TOK]
    mov rcx, [rcx + Token.text]
    mov [rax + Pat.name], rcx
    mov r12, rax
.field_have:
    mov rax, [rsp + PP_TOK]
    VPUSH rsp + PP_F, [rax + Token.text]
    VPUSH rsp + PP_V, r12
    ACCEPT T_COMMA
    jnz .field
.fields_done:
    EXPECT T_RBRACE, "to close the pattern"
    mov rax, [rsp + PP_V + V.data]
    mov [r15 + Pat.subs], rax
    mov eax, [rsp + PP_V + V.len]
    mov [r15 + Pat.nsubs], eax
    mov rax, [rsp + PP_F + V.data]
    mov [r15 + Pat.fields], rax
    jmp .ret_q
.not_struct:
    cmp dword [rax + Token.kind], T_IDENT
    jne .case
    cmp qword [rsp + PP_QUAL], 0
    jne .case
    ; Class name: the variable receives the instance
    mov edi, P_CLASS
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov rcx, [rsp + PP_NAME]
    mov [rax + Pat.name], rcx
    mov r15, rax
    CUR rbx
    mov rax, [rax + Token.text]
    mov [r15 + Pat.str], rax
    NEXT
    jmp .ret_q
.case:
    mov edi, P_CASE
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov r15, rax
    mov rax, [rsp + PP_NAME]
    mov [r15 + Pat.name], rax
    mov rax, [rsp + PP_QUAL]
    mov [r15 + Pat.qual], rax
    ACCEPT T_LPAREN
    jz .ret_q
    mov rdi, rbx
    mov rsi, r15
    call parse_pattern_list
    mov byte [r15 + Pat.bval], 1    ; written with parentheses
    jmp .ret_q

.paren:
    ; (p) or a tuple (p, q, ...)
    NEXT
    mov qword [rsp + PP_V + V.data], 0
    mov qword [rsp + PP_V + V.len], 0
.paren_next:
    mov rdi, rbx
    call parse_pattern
    VPUSH rsp + PP_V, rax
    ACCEPT T_COMMA
    jnz .paren_next
    EXPECT T_RPAREN, "to close the pattern"
    mov rax, [rsp + PP_V + V.data]
    cmp dword [rsp + PP_V + V.len], 1
    jne .tuple
    mov rax, [rax]
    FLEAVE
.tuple:
    mov edi, P_TUPLE
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov rcx, [rsp + PP_V + V.data]
    mov [rax + Pat.subs], rcx
    mov ecx, [rsp + PP_V + V.len]
    mov [rax + Pat.nsubs], ecx
    FLEAVE

.list:
    ; [p, q, ..rest, r]
    NEXT
    mov edi, P_LIST
    mov rsi, r13
    mov edx, r14d
    call mk_pat
    mov r15, rax
    mov qword [rsp + PP_V + V.data], 0
    mov qword [rsp + PP_V + V.len], 0
.list_item:
    AT T_RBRACKET
    je .list_done
    cmp dword [rax + Token.kind], T_DOTDOT
    jne .list_pattern
    cmp dword [r15 + Pat.rest], 0
    jl .first_rest
    PERR_HERE "a list pattern can contain `..` only once"
.first_rest:
    NEXT
    mov eax, [rsp + PP_V + V.len]
    mov [r15 + Pat.rest], eax
    AT T_IDENT
    jne .list_sep
    mov r12, [rax + Token.text]
    mov rdi, r12
    mov rsi, s_underscore
    call strcmp
    test eax, eax
    jz .rest_unnamed
    mov [r15 + Pat.rest_name], r12
.rest_unnamed:
    NEXT
    jmp .list_sep
.list_pattern:
    mov rdi, rbx
    call parse_pattern
    VPUSH rsp + PP_V, rax
.list_sep:
    ACCEPT T_COMMA
    jnz .list_item
.list_done:
    EXPECT T_RBRACKET, "to close the list pattern"
    mov rax, [rsp + PP_V + V.data]
    mov [r15 + Pat.subs], rax
    mov eax, [rsp + PP_V + V.len]
    mov [r15 + Pat.nsubs], eax
.ret_q:
    mov rax, r15
    FLEAVE

; Pat *parse_pattern(Parser *p)
;   rbx = p, r12 = the pattern so far, r13 = the `as` node's name token.
;   A primary pattern followed by any number of `as name`.
FUNC parse_pattern
    FENTER 0
    mov rbx, rdi
    call parse_pattern_primary
    mov r12, rax
.as_loop:
    AT K_AS
    jne .done
    mov r14, [rax + Token.loc]
    mov r15d, [rax + Token.loc + 8]
    NEXT
    EXPECT T_IDENT, "after `as`"
    mov r13, rax
    mov edi, P_AS
    mov rsi, r14
    mov edx, r15d
    call mk_pat
    mov [rax + Pat.inner], r12
    mov rcx, [r13 + Token.text]
    mov [rax + Pat.name], rcx
    mov r12, rax
    jmp .as_loop
.done:
    mov rax, r12
    FLEAVE

; Pat *try_pattern_in(Parser *p)
;   A pattern directly followed by `in`; otherwise nothing is consumed (NULL).
;   rbx = p, r12d = save, r13d = slog, r14 = previous spec_jmp, r15 = the pattern;
;   [rsp] = jmp_buf. (Same shape as try_type.)
FUNC try_pattern_in
    FENTER JMPBUF_SIZE
    mov rbx, rdi
    mov r12d, [rbx + P.pos]
    mov r13d, [rbx + P.splits + V.len]
    mov r14, [rbx + P.spec_jmp]
    mov [rbx + P.spec_jmp], rsp
    inc dword [rbx + P.spec]
    mov rdi, rsp
    call _setjmp
    test eax, eax
    jnz .failed
    mov rdi, rbx
    call parse_pattern
    mov r15, rax
    jmp .after
.failed:
    xor r15d, r15d
.after:
    dec dword [rbx + P.spec]
    mov [rbx + P.spec_jmp], r14
    test r15, r15
    jz .undo
    AT K_IN
    jne .undo
    mov rax, r15
    FLEAVE
.undo:
    mov rdi, rbx
    mov esi, r12d
    mov edx, r13d
    call rewind_to
    xor eax, eax
    FLEAVE

; ForVars parse_forvars(Parser *p)
;   Returned in memory: rdi = the ForVars to fill (returned in rax), rsi = p.
;   rbx = p, r12 = out. `x in`, `k, v in`, or a pattern.
FUNC parse_forvars
    FENTER 0
    mov r12, rdi
    mov rbx, rsi
    xor eax, eax
    mov [r12 + ForVars.v1], rax
    mov [r12 + ForVars.v2], rax
    mov [r12 + ForVars.pat], rax
    mov [r12 + ForVars.loc], rax
    mov [r12 + ForVars.loc + 8], rax
    LOC_HERE
    mov [r12 + ForVars.loc], rsi
    mov [r12 + ForVars.loc + 8], edx
    AT T_IDENT
    jne .pattern
    PEEKKIND 1
    cmp eax, K_IN
    jne .two
    CUR rbx
    mov rax, [rax + Token.text]
    mov [r12 + ForVars.v1], rax
    NEXT
    jmp .done
.two:
    cmp eax, T_COMMA
    jne .pattern
    PEEKKIND 2
    cmp eax, T_IDENT
    jne .pattern
    PEEKKIND 3
    cmp eax, K_IN
    jne .pattern
    CUR rbx
    mov rax, [rax + Token.text]
    mov [r12 + ForVars.v1], rax
    PEEKN rbx, 2
    mov rax, [rax + Token.text]
    mov [r12 + ForVars.v2], rax
    add dword [rbx + P.pos], 3
    jmp .done
.pattern:
    mov rdi, rbx
    call parse_pattern
    mov [r12 + ForVars.pat], rax
.done:
    mov rax, r12
    FLEAVE

;@@PART2@@
