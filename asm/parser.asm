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
;   p->spec_jmp, otherwise it prints the message (vsay) and jumps to the innermost
;   recovery point, p->rec (pfail; see guarded). psoft reports and returns. Their
;   format arguments are passed in r8, r9, r10, r11 and rax (see perr).

%include "layouts.inc"
%include "parser_macros.inc"

; struct Parser, the fields for going on after a syntax error (see guarded); they
; follow the ones parser_macros.inc gives:
;   jmp_buf *rec, *member_rec, *top_rec; int quiet, resume, item_start;
;   bool eof_err; FuncDecl *cur_fn;
%define P.rec           64          ; the statement, arm, member or declaration being read
%define P.member_rec    72          ; the member of a type being read, if any
%define P.top_rec       80          ; the declaration of the file being read
%define P.quiet         88          ; 1 or 2: errors in the next members / declarations are not reported
%define P.resume        92          ; for a jump with the value 2: the token to go on at
%define P.item_start    96          ; the first token of the member or declaration being read
%define P.eof_err       100         ; an error at the end of the file was reported already
%define P.cur_fn        104         ; the function whose body is being read
%undef  P_size
%define P_size          112

; Members: the members of a type as they are read (member_item, parse_members)
;   TypeDecl *d; VEC(FieldDecl) fields; VEC(FuncDecl *) methods, ctors; VEC(Expr *) invs;
%define MS.d            0
%define MS.fields       8
%define MS.methods      24
%define MS.ctors        40
%define MS.invs         56
%define MS_size         72

; Tops: the declarations of a file as they are read (top_item, parse_file)
;   Module *m; ImportVec imports; VEC(FuncDecl *) funcs; VEC(TypeDecl *) types;
;   VEC(GlobalDecl *) globals;
%define TP.m            0
%define TP.imports      8
%define TP.funcs        24
%define TP.types        40
%define TP.globals      56
%define TP_size         72

extern lex, lex_errors, tok_name, decode_char
extern xalloc, xgrow, xstrndup, xfmt, intern
extern sb_putc, sb_puts, sb_printf, sb_str
extern src_text, src_path, error_at, note_at, span_note, near_start, near_try, near_help
extern _setjmp, longjmp, snprintf, exit, strcmp, strncmp, strstr, strchr, strlen, memchr, memcpy, strtoull

global parse_file

section .rodata
empty_str:      db 0
s_underscore:   db "_", 0
s_plural:       db "s", 0
s_pct_s:        db "%s", 0
s_pct_star_s:   db "%.*s", 0
s_pct_s_s:      db "%s%s", 0
s_expected_semi: db "expected `;` %s", 0
s_starts_here:  db "`%s` starts here", 0
s_type:         db "type", 0
s_method:       db "method", 0
s_function:     db "function", 0
s_ctor_of:      db "constructor of", 0

; habit_help: words that are habits from other languages, and what to write here.
hw_new:      db "new", 0
hw_let:      db "let", 0
hw_auto:     db "auto", 0
hw_const:    db "const", 0
hw_final:    db "final", 0
hw_def:      db "def", 0
hw_fn:       db "fn", 0
hw_func:     db "func", 0
hw_function: db "function", 0
hw_and:      db "and", 0
hw_or:       db "or", 0
hw_not:      db "not", 0
hw_elif:     db "elif", 0
hw_elsif:    db "elsif", 0
hw_elseif:   db "elseif", 0
hw_switch:   db "switch", 0
hw_match:    db "match", 0
hw_foreach:  db "foreach", 0
hh_new:      db "there is no `new`: a value is created with `Name{field: value}` or `Name(arguments)`", 0
hh_let:      db "a variable starts with its type, as in `int x = 5;`, or with `var` to take the type from the value", 0
hh_auto:     db "write `var` to take the type from the value, as in `var x = 5;`", 0
hh_fixed:    db "a variable that never changes is declared `fixed`, as in `fixed int x = 5;`", 0
hh_func:     db "a function starts with the type it returns, as in `int twice(int x) { return x * 2; }`", 0
hh_and:      db "`and` is written `&&`", 0
hh_or:       db "`or` is written `||`", 0
hh_not:      db "`not` is written `!`", 0
hh_elif:     db "write `else if`", 0
hh_case:     db "choosing between cases is written `case (value) { | pattern => ... }`", 0
hh_for:      db "going through a list is written `for x in xs { ... }`", 0
ht_int:      db "int", 0
ht_float:    db "float", 0
ht_bool:     db "bool", 0
ht_string:   db "string", 0
ht_char:     db "char", 0
ht_byte:     db "byte", 0
ht_void:     db "void", 0
ht_i8:       db "i8", 0
ht_i16:      db "i16", 0
ht_i32:      db "i32", 0
ht_i64:      db "i64", 0
ht_u8:       db "u8", 0
ht_u16:      db "u16", 0
ht_u32:      db "u32", 0
ht_u64:      db "u64", 0
ht_f32:      db "f32", 0
ht_f64:      db "f64", 0

; words[][2]: the word, and the help for it
align 8
habit_words:
    dq hw_new, hh_new
    dq hw_let, hh_let
    dq hw_auto, hh_auto
    dq hw_const, hh_fixed
    dq hw_final, hh_fixed
    dq hw_def, hh_func
    dq hw_fn, hh_func
    dq hw_func, hh_func
    dq hw_function, hh_func
    dq hw_and, hh_and
    dq hw_or, hh_or
    dq hw_not, hh_not
    dq hw_elif, hh_elif
    dq hw_elsif, hh_elif
    dq hw_elseif, hh_elif
    dq hw_switch, hh_case
    dq hw_match, hh_case
    dq hw_foreach, hh_for
HABIT_WORDS equ ($ - habit_words) / 16
; the built-in type names, ending with NULL
habit_types:
    dq ht_int, ht_float, ht_bool, ht_string, ht_char, ht_byte, ht_void
    dq ht_i8, ht_i16, ht_i32, ht_i64, ht_u8, ht_u16, ht_u32, ht_u64, ht_f32, ht_f64, 0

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

section .data
; static Loc said: the last syntax error that was reported
align 4
said:           dd -1, 0, 0

section .text

; ======================================================================== basics

; int paren_back(Parser *p, int depth)
;   rdi = p, esi = depth, eax = i. Leaf. Walks back from the token before the current
; one: a `)` adds one to depth, a `(` takes one off, and the walk stops at the `(`
; that brings depth to 0. Returns the index of that token, or -1 if there is none.
paren_back:
    mov eax, [rdi + P.pos]
    dec eax
    mov rdx, [rdi + P.toks]
.loop:
    test eax, eax
    js .done
    movsxd rcx, eax
    imul rcx, rcx, Token_size
    mov ecx, [rdx + rcx + Token.kind]
    cmp ecx, T_RPAREN
    jne .not_close
    inc esi
    jmp .next
.not_close:
    cmp ecx, T_LPAREN
    jne .next
    dec esi
    jz .done
.next:
    dec eax
    jmp .loop
.done:
    ret

; const char *habit_help(Parser *p, bool lost)
;   rbx = p, r12 = t (the token the parser stopped at), r13 = prev (the token before
;   it, or NULL), r14 = word, r15 = loop index.
; A mistake that is a habit from another language gets an extra line saying what to
; write here. Returns "" or a text that starts with a line break and "help: ".
; lost: the message is that something else was expected here, or that a word is not a
; type; only then can the word have been meant as a reserved word.
%define HH_LOST  0        ; bool lost
%define HH_AT    8        ; &p->toks[at_word]: the token `word` was taken from
habit_help:
    FENTER 16
    mov rbx, rdi
    mov [rsp + HH_LOST], sil
    CUR rbx
    mov r12, rax
    mov [rsp + HH_AT], rax
    xor r13d, r13d
    mov eax, [rbx + P.pos]
    test eax, eax
    jle .have_prev
    dec eax
    imul rax, rax, Token_size
    add rax, [rbx + P.toks]
    mov r13, rax
.have_prev:
    xor r14d, r14d
    cmp dword [r12 + Token.kind], T_IDENT
    jne .word_before
    xor r15d, r15d
.own_loop:
    mov rax, r15
    shl rax, 4
    mov rdi, [habit_words + rax]
    mov rsi, [r12 + Token.text]
    call strcmp
    test eax, eax
    jnz .own_next
    mov r14, [r12 + Token.text]
.own_next:
    inc r15
    cmp r15, HABIT_WORDS
    jb .own_loop
    test r14, r14
    jnz .lookup
.word_before:
    test r13, r13
    jz .lookup
    mov eax, [r13 + Token.kind]
    cmp eax, T_IDENT
    jne .not_name_before
    mov r14, [r13 + Token.text]
    mov [rsp + HH_AT], r13
    jmp .lookup
.not_name_before:
    cmp eax, T_RPAREN
    jne .lookup
    ; `name ( ... )` just before: the word may be something like `elif` or `switch`
    mov rdi, rbx
    xor esi, esi
    call paren_back
    test eax, eax
    jle .lookup
    dec eax
    imul rax, rax, Token_size
    add rax, [rbx + P.toks]
    cmp dword [rax + Token.kind], T_IDENT
    jne .lookup
    mov r14, [rax + Token.text]
    mov [rsp + HH_AT], rax
.lookup:
    test r14, r14
    jz .slip
    xor r15d, r15d
.lookup_loop:
    mov rax, r15
    shl rax, 4
    mov rdi, [habit_words + rax]
    mov rsi, r14
    call strcmp
    test eax, eax
    jnz .lookup_next
    shl r15, 4
    mov rsi, [habit_words + r15 + 8]
    STRLIT rdi, {10, "help: %s"}
    xor eax, eax
    call xfmt
    FLEAVE
.lookup_next:
    inc r15
    cmp r15, HABIT_WORDS
    jb .lookup_loop
.slip:
    test r14, r14
    jnz .have_word
    cmp dword [r12 + Token.kind], T_IDENT
    jne .incdec
    mov r14, [r12 + Token.text]
.have_word:
    cmp byte [rsp + HH_LOST], 0
    je .incdec
    ; a reserved word with a slip in it, where a statement or declaration starts:
    ; `retunr 7;`, `clas C {`
    mov rax, [rsp + HH_AT]
    cmp rax, [rbx + P.toks]
    jbe .starts                         ; no token before it
    mov ecx, [rax - Token_size + Token.kind]
    cmp ecx, T_SEMI
    je .starts
    cmp ecx, T_LBRACE
    je .starts
    cmp ecx, T_RBRACE
    je .starts
    mov ecx, [rax - Token_size + Token.loc + 4]
    cmp ecx, [rax + Token.loc + 4]      ; before->loc.line < its own line
    jge .incdec
.starts:
    ; a type first: `itn x` is `int x`, not `in x`
    mov rdi, r14
    call near_start
    xor r15d, r15d
.slip_types:
    mov rdi, [habit_types + r15*8]
    test rdi, rdi
    jz .slip_types_done
    call near_try
    inc r15
    jmp .slip_types
.slip_types_done:
    call near_help
    cmp byte [rax], 0
    jne .done
    mov rdi, r14
    call near_start
    mov r15d, K_AS
.slip_words:
    mov edi, r15d
    call tok_name
    mov rdi, rax
    call near_try
    inc r15d
    cmp r15d, K_F64
    jle .slip_words
    call near_help
    cmp byte [rax], 0
    jne .done
.incdec:
    mov eax, [r12 + Token.kind]
    cmp eax, T_INC
    je .is_incdec
    cmp eax, T_DEC
    jne .for_in
.is_incdec:
    mov edi, eax
    call tok_name
    mov rsi, rax
    STRLIT rdi, {10, "help: `%s` is a statement of its own and gives no value; write it on a line of its own"}
    xor eax, eax
    call xfmt
    FLEAVE
.for_in:
    cmp dword [r12 + Token.kind], T_RPAREN
    jne .two_names
    ; `for (x in xs)`
    mov rdi, rbx
    mov esi, 1
    call paren_back
    test eax, eax
    jle .two_names
    movsxd rcx, eax
    imul rcx, rcx, Token_size
    add rcx, [rbx + P.toks]             ; rcx = &toks[i]
    cmp dword [rcx - Token_size + Token.kind], K_FOR
    jne .two_names
    add eax, 2
    cmp eax, [rbx + P.pos]
    jge .two_names
    cmp dword [rcx + 2*Token_size + Token.kind], K_IN
    jne .two_names
    STRLIT rax, {10, "help: going through a list is written without parentheses: `for x in xs { ... }`"}
    FLEAVE
.two_names:
    cmp dword [r12 + Token.kind], T_IDENT
    jne .none
    test r13, r13
    jz .name_after
    cmp dword [r13 + Token.kind], T_IDENT
    je .first_name                      ; prev is the first of the two names
.name_after:
    PEEKKIND 1
    cmp eax, T_IDENT
    jne .none
    mov r13, r12                        ; t is the first of the two names
.first_name:
    ; two names in a row: the first was probably meant as a type
    mov rdi, [r13 + Token.text]
    call near_start
    xor r15d, r15d
.types_loop:
    mov rdi, [habit_types + r15*8]
    test rdi, rdi
    jz .types_done
    call near_try
    inc r15
    jmp .types_loop
.types_done:
    call near_help
    cmp byte [rax], 0
    jne .done
    mov rsi, [r13 + Token.text]
    STRLIT rdi, {10, "help: if `%s` is meant as a type: a type is built in, like `int`, or its name starts with a capital letter"}
    xor eax, eax
    call xfmt
.done:
    FLEAVE
.none:
    mov rax, empty_str
    FLEAVE

; void vsay(Parser *p, Loc loc, const char *fmt, const uint64_t args[5])
;   rdi = p, rsi:rdx = loc, rcx = printf format, r8 = its arguments (the va_list of
;   the C: five 8-byte values, of which the format uses the first few).
;   rbx = p, r12:r13d = loc, r14 = fmt, then lost; r15 = args; buffer at rsp+16.
; Reports a syntax error, unless it follows from one that was reported already: a
; second error on the same line or at the end of the file, or an error in the member
; or declaration after one that could not be read. Whether to keep quiet is decided
; before anything is formatted. Otherwise the message is formatted into a 512-byte
; buffer (as vsnprintf does in the C) and reported with error_at(loc, "%s%s", buf,
; help). help is "" when the message has a second line of its own, otherwise
; habit_help(p, lost), where lost (r14d) says that the message starts "expected " or
; holds " is not a type".
vsay:
    FENTER 528                      ; [rsp], [rsp+8] = 7th and 8th argument of snprintf
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov r14, rcx
    mov r15, r8
    CUR rbx
    cmp dword [rax + Token.kind], T_EOF
    jne .not_end
    movzx eax, byte [rbx + P.eof_err]
    mov byte [rbx + P.eof_err], 1
    test eax, eax
    jnz .quiet                      ; at the end, and an error was reported there
.not_end:
    cmp r12, [said]                 ; the same file and line as the last one
    je .quiet
    mov eax, [rbx + P.quiet]
    cmp eax, 2
    jne .not_top
    mov rcx, [rbx + P.rec]
    cmp rcx, [rbx + P.top_rec]
    je .quiet
    jmp .say
.not_top:
    cmp eax, 1
    jne .say
    mov rcx, [rbx + P.rec]
    cmp rcx, [rbx + P.member_rec]
    je .quiet
.say:
    mov [said], r12
    mov [said + Loc.col], r13d
    mov rax, [r15 + 24]             ; snprintf(buf, 512, fmt, a1, a2, a3, a4, a5)
    mov [rsp], rax
    mov rax, [r15 + 32]
    mov [rsp + 8], rax
    lea rdi, [rsp + 16]
    mov esi, 512
    mov rdx, r14
    mov rcx, [r15]
    mov r8, [r15 + 8]
    mov r9, [r15 + 16]
    xor eax, eax
    call snprintf
    mov r14d, 1
    lea rdi, [rsp + 16]
    STRLIT rsi, "expected "
    mov edx, 9
    call strncmp
    test eax, eax
    jz .have_lost
    lea rdi, [rsp + 16]
    STRLIT rsi, " is not a type"
    call strstr
    test rax, rax
    jnz .have_lost
    xor r14d, r14d
.have_lost:
    lea rdi, [rsp + 16]
    mov esi, 10
    call strchr
    mov r8, empty_str
    test rax, rax
    jnz .have_help
    mov rdi, rbx
    mov esi, r14d
    call habit_help
    mov r8, rax
.have_help:
    mov rdi, r12
    mov esi, r13d
    mov rdx, s_pct_s_s
    lea rcx, [rsp + 16]
    xor eax, eax
    call error_at
.quiet:
    FLEAVE

; _Noreturn void pfail(Parser *p)
;   rdi = p. Gives up on what is being read. While trying something out, that is
; all (a jump to p->spec_jmp); otherwise the parser goes on with the next statement,
; member or declaration: a jump to p->rec with the value 1 (see guarded). With no
; recovery point it exits with status 1.
pfail:
    sub rsp, 8
    cmp dword [rdi + P.spec], 0
    jle .recover
    mov rdi, [rdi + P.spec_jmp]
    mov esi, 1
    call longjmp
.recover:
    mov rdi, [rdi + P.rec]
    test rdi, rdi
    jz .exit
    mov esi, 1
    call longjmp
.exit:
    mov edi, 1
    call exit

; _Noreturn void perr(Parser *p, Loc loc, const char *fmt, a1, a2, a3, a4, a5)
;   rdi = p, rsi:rdx = loc, rcx = printf format, r8..r11 and rax = up to five
;   arguments (a caller whose format takes fewer leaves the others as they are).
; While speculating it longjmps to p->spec_jmp; otherwise it reports the message
; with vsay and gives up with pfail. It never returns, so it keeps p in rbx without
; saving it; [rsp] = the five arguments.
perr:
    cmp dword [rdi + P.spec], 0
    jle .report
    mov rdi, [rdi + P.spec_jmp]
    mov esi, 1
    and rsp, -16
    call longjmp
.report:
    and rsp, -16
    sub rsp, 48
    mov [rsp], r8
    mov [rsp + 8], r9
    mov [rsp + 16], r10
    mov [rsp + 24], r11
    mov [rsp + 32], rax
    mov rbx, rdi
    mov r8, rsp
    call vsay
    mov rdi, rbx
    call pfail

; void psoft(Parser *p, Loc loc, const char *fmt, a1, a2, a3, a4, a5)
;   The same registers as perr. A syntax error the parser can read past as if it
; were not there: it is reported with vsay, and psoft returns. [rsp] = the arguments.
psoft:
    sub rsp, 56
    mov [rsp], r8
    mov [rsp + 8], r9
    mov [rsp + 16], r10
    mov [rsp + 24], r11
    mov [rsp + 32], rax
    mov r8, rsp
    call vsay
    add rsp, 56
    ret

; bool accept(Parser *p, Tok k)
;   rdi = p, esi = k. Leaf. If the current token is k, steps over it and returns 1.
accept:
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
; Returns the token of kind k and steps over it, or reports what was expected. A
; missing `;` before a new line is reported and read past: the token before it is
; returned (r15 = that token meanwhile).
expect:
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
    ; what comes next starts on a new line, or is a `}` that ends its line: read on
    ; as if the `;` were there (not while trying something out)
    cmp dword [rbx + P.spec], 0
    jne .semi_hard
    cmp qword [rbx + P.rec], 0
    je .semi_hard
    mov ecx, [r14 + Token.kind]
    cmp ecx, T_EOF
    je .semi_soft
    mov r8d, [r14 + Token.loc + Loc.line]
    cmp r8d, [rax + Token.loc + Loc.line]
    jg .semi_soft
    cmp ecx, T_RBRACE
    jne .semi_hard
    cmp dword [r14 + Token_size + Token.kind], T_EOF
    je .semi_soft
    cmp [r14 + Token_size + Token.loc + Loc.line], r8d
    jle .semi_hard
.semi_soft:
    mov r15, rax                    ; prev
    mov r8, r13
    mov rcx, s_expected_semi
    mov rdi, rbx
    call psoft
    mov rax, r15
    FLEAVE
.semi_hard:
    mov r8, r13
    mov rcx, s_expected_semi
    mov rdi, rbx
    call perr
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
    cmp r12d, T_RPAREN
    jne .plain
    cmp dword [r14 + Token.kind], T_ASSIGN
    jne .plain
    mov r8, r13                     ; where
    STRLIT rcx, {"expected `)` %s, but found `=`", 10, "help: `=` gives a variable a value and is a statement of its own; to compare two values, write `==`"}
    mov rdi, rbx
    call perr
.plain:
    PERR "expected `%s` %s, but found `%s`"

; void rewind_to(Parser *p, int pos, int nsplits)
;   rdi = p, esi = pos, edx = nsplits. Leaf. Undoes the `>>` splits made since the
; split log had nsplits entries, then goes back to token pos.
rewind_to:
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

; bool before_value_brace(Tok k)    edi = k. Leaf.
;   Whether a `{` after this token holds a value (`Point{x: 1}`, `{"a": 1}`), not
; statements or arms.
before_value_brace:
    mov eax, 1
    cmp edi, T_TYPENAME
    je .yes
    cmp edi, T_GT
    je .yes
    cmp edi, T_ASSIGN
    je .yes
    cmp edi, T_LPAREN
    je .yes
    cmp edi, T_COMMA
    je .yes
    cmp edi, T_LBRACKET
    je .yes
    cmp edi, T_COLON
    je .yes
    cmp edi, K_RETURN
    je .yes
    xor eax, eax
.yes:
    ret

; void skip_item(Parser *p, int start, int level)
;   rbx = p, r12d = i (from start), r13d = level, r14 = p->toks, r15d = p->pos (where
;   the error was noticed); in the main loop rsi = t = &toks[i], ecx = next->kind,
;   r8d = past (at the error or after it), r9d = done (the next item cannot start
;   before the error), r10d = line_end.
; After a syntax error in the statement, arm, member or declaration that starts at
; token `start`: moves on to where the next one starts.
;   - after a `;` outside every bracket the item opened, or one that ends its line.
;     Inside a `{` the item opened before the error, only a `;` that ends its line
;     counts, and only if that `{` holds a value: then its `}` is what is missing;
;   - after the `}` that closes the last `{` the item opened, if that ends its line
;     and no `else` follows; a `{ ... }` that starts after the error is stepped over
;     whole. A `{` in the middle of a line that ends with `;` and does not close it
;     is taken for a slip;
;   - before a `}` that closes what the item is in (at level 2 nothing is around it:
;     after). Such a `}` starts or ends its line, or is on the line of its `{`; any
;     other is taken for a slip in the item and stepped over;
;   - at the end of the file.
%define SK_OPEN    0        ; int open: `{` of the item before the error that are not closed yet
%define SK_INNER   4        ; int inner: `{` after the error that are not closed yet
%define SK_PARENS  8        ; int parens: `(` and `[` that are not closed yet
%define SK_AROUND  12       ; int around: the line of the `{` the item is in
%define SK_VALUE   16       ; bool value: the last `{` the item opened before the error holds a value
skip_item:
    FENTER 24
    mov rbx, rdi
    mov r12d, esi
    mov r13d, edx
    mov r14, [rbx + P.toks]
    mov r15d, [rbx + P.pos]
    xor eax, eax
    mov [rsp + SK_OPEN], rax        ; open and inner
    mov [rsp + SK_PARENS], rax      ; parens and around
    mov [rsp + SK_VALUE], eax
    ; the `{` the item is in: ecx = j, edx = depth
    lea ecx, [r12 - 1]
    xor edx, edx
.around_loop:
    test ecx, ecx
    js .around_done
    movsxd rax, ecx
    imul rax, rax, Token_size
    mov esi, [r14 + rax + Token.kind]
    cmp esi, T_RBRACE
    jne .around_not_close
    inc edx
    jmp .around_next
.around_not_close:
    cmp esi, T_LBRACE
    jne .around_next
    mov esi, edx
    dec edx
    test esi, esi
    jnz .around_next
    mov eax, [r14 + rax + Token.loc + Loc.line]
    mov [rsp + SK_AROUND], eax
    jmp .around_done
.around_next:
    dec ecx
    jmp .around_loop
.around_done:
    ; the last `{` the item opened before the error: ecx = j, edx = depth
    lea ecx, [r15 - 1]
    xor edx, edx
.value_loop:
    cmp ecx, r12d
    jle .value_done
    cmp ecx, [rbx + P.ntoks]
    jge .value_done
    movsxd rax, ecx
    imul rax, rax, Token_size
    mov esi, [r14 + rax + Token.kind]
    cmp esi, T_RBRACE
    jne .value_not_close
    inc edx
    jmp .value_next
.value_not_close:
    cmp esi, T_LBRACE
    jne .value_next
    mov esi, edx
    dec edx
    test esi, esi
    jnz .value_next
    mov edi, [r14 + rax - Token_size + Token.kind]
    call before_value_brace
    mov [rsp + SK_VALUE], eax
    jmp .value_done
.value_next:
    dec ecx
    jmp .value_loop
.value_done:
.loop:
    movsxd rax, r12d
    imul rax, rax, Token_size
    lea rsi, [r14 + rax]
    mov eax, [rsi + Token.kind]
    cmp eax, T_EOF
    je .out
    xor r8d, r8d
    cmp r12d, r15d
    setge r8b
    xor r9d, r9d
    lea ecx, [r12 + 1]
    cmp ecx, r15d
    setge r9b
    mov r10d, 1
    mov ecx, [rsi + Token_size + Token.kind]
    cmp ecx, T_EOF
    je .have_line_end
    cmp ecx, T_RBRACE
    je .have_line_end
    mov edx, [rsi + Token_size + Token.loc + Loc.line]
    cmp edx, [rsi + Token.loc + Loc.line]
    jg .have_line_end
    xor r10d, r10d
.have_line_end:
    cmp eax, T_LPAREN
    je .open_paren
    cmp eax, T_LBRACKET
    je .open_paren
    cmp eax, T_RPAREN
    je .close_paren
    cmp eax, T_RBRACKET
    je .close_paren
    cmp eax, T_LBRACE
    je .lbrace
    cmp eax, T_RBRACE
    je .rbrace
    cmp eax, T_SEMI
    jne .next
    ; a `;`
    cmp dword [rsp + SK_INNER], 0
    jne .next
    test r9d, r9d
    jz .next
    cmp dword [rsp + SK_OPEN], 0
    jne .semi_inside
    test r10d, r10d
    jnz .after
    cmp dword [rsp + SK_PARENS], 0
    jle .after
    jmp .next
.semi_inside:
    cmp dword [rsp + SK_VALUE], 0
    je .next
    test r10d, r10d
    jnz .after
    jmp .next
.open_paren:
    inc dword [rsp + SK_PARENS]
    jmp .next
.close_paren:
    dec dword [rsp + SK_PARENS]
    jmp .next
.lbrace:
    test r8d, r8d
    jnz .lbrace_past
    inc dword [rsp + SK_OPEN]
    jmp .next
.lbrace_past:
    ; the braces on the rest of this line: rdi = &toks[j], edx = net, ecx = the line
    mov rdi, rsi
    xor edx, edx
    mov ecx, [rsi + Token.loc + Loc.line]
.net_loop:
    mov eax, [rdi + Token.kind]
    cmp eax, T_EOF
    je .net_done
    cmp [rdi + Token.loc + Loc.line], ecx
    jne .net_done
    cmp eax, T_LBRACE
    jne .net_not_open
    inc edx
    jmp .net_next
.net_not_open:
    cmp eax, T_RBRACE
    jne .net_next
    dec edx
.net_next:
    add rdi, Token_size
    jmp .net_loop
.net_done:
    test edx, edx
    jle .count_inner
    cmp dword [rdi - Token_size + Token.kind], T_SEMI
    je .next                        ; a `{` left open on a line that ends with `;`: a slip
.count_inner:
    inc dword [rsp + SK_INNER]
    jmp .next
.rbrace:
    cmp dword [rsp + SK_INNER], 0
    jle .rbrace_open
    dec dword [rsp + SK_INNER]
    jmp .rbrace_closed
.rbrace_open:
    cmp dword [rsp + SK_OPEN], 0
    jle .rbrace_around
    dec dword [rsp + SK_OPEN]
    jmp .rbrace_closed
.rbrace_around:
    ; a `}` the item did not open
    test r8d, r8d
    jz .next
    cmp r13d, 2
    je .after
    mov eax, [rsi + Token.loc + Loc.line]
    cmp eax, [rsp + SK_AROUND]
    je .out
    test r12d, r12d
    jz .out
    cmp [rsi - Token_size + Token.loc + Loc.line], eax
    jl .out
    cmp ecx, T_EOF
    je .out
    cmp [rsi + Token_size + Token.loc + Loc.line], eax
    jg .out
    jmp .next
.rbrace_closed:
    cmp dword [rsp + SK_INNER], 0
    jne .next
    cmp dword [rsp + SK_OPEN], 0
    jne .next
    test r9d, r9d
    jz .next
    test r10d, r10d
    jz .next
    cmp ecx, K_ELSE
    je .next
.after:
    inc r12d
    jmp .out
.next:
    inc r12d
    jmp .loop
.out:
    mov [rbx + P.pos], r12d
    FLEAVE

; void guarded(Parser *p, int level, ItemFn *item, void *arg)
;   rbx = p, r12d = level, r13 = item, r14 = arg, r15d = start (the first token of
;   the item); [rsp] = the jmp_buf, then what p held before. All of these are set
;   before _setjmp and not changed after it, so they are still right after a jump.
; Reads one statement, arm, member or declaration with item(p, arg). After a syntax
; error in it (a jump here with the value 1) the parser goes on with the next one,
; found by skip_item, so that one run reports more than one mistake; after a jump
; with the value 2 (a declaration was found where it cannot be) it goes on at
; p->resume. level: 0 a statement or an arm, 1 a member of a type, 2 a declaration
; of the file. While trying something out there is no recovery point: an error ends
; the try.
%define GD_REC      JMPBUF_SIZE + 0     ; jmp_buf *rec, as it was
%define GD_MREC     JMPBUF_SIZE + 8     ; jmp_buf *member_rec
%define GD_TREC     JMPBUF_SIZE + 16    ; jmp_buf *top_rec
%define GD_ISTART   JMPBUF_SIZE + 24    ; int item_start
%define GD_NSL      JMPBUF_SIZE + 28    ; bool no_struct_lit
guarded:
    FENTER JMPBUF_SIZE + 32
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov r14, rcx
    cmp dword [rbx + P.spec], 0
    jle .guard
    mov rsi, r14
    call r13
    FLEAVE
.guard:
    mov rax, [rbx + P.rec]
    mov [rsp + GD_REC], rax
    mov rax, [rbx + P.member_rec]
    mov [rsp + GD_MREC], rax
    mov rax, [rbx + P.top_rec]
    mov [rsp + GD_TREC], rax
    mov r15d, [rbx + P.pos]
    mov eax, [rbx + P.item_start]
    mov [rsp + GD_ISTART], eax
    mov al, [rbx + P.no_struct_lit]
    mov [rsp + GD_NSL], al
    mov [rbx + P.rec], rsp
    cmp r12d, 1
    jne .not_member
    mov [rbx + P.member_rec], rsp
.not_member:
    cmp r12d, 2
    jne .not_top
    mov [rbx + P.top_rec], rsp
.not_top:
    test r12d, r12d
    jz .set
    mov [rbx + P.item_start], r15d
.set:
    mov rdi, rsp
    call _setjmp
    test eax, eax
    jnz .jumped
    mov rdi, rbx
    mov rsi, r14
    call r13
    jmp .restore
.jumped:
    mov cl, [rsp + GD_NSL]
    mov [rbx + P.no_struct_lit], cl
    cmp eax, 2
    jne .skip
    ; a declaration was found where it cannot be: go on from it
    mov qword [rbx + P.cur_fn], 0
    mov eax, [rbx + P.resume]
    mov [rbx + P.pos], eax
    jmp .restore
.skip:
    test r12d, r12d
    jz .skip_now
    mov qword [rbx + P.cur_fn], 0
    mov [rbx + P.quiet], r12d
.skip_now:
    mov rdi, rbx
    mov esi, r15d
    mov edx, r12d
    call skip_item
.restore:
    mov rax, [rsp + GD_REC]
    mov [rbx + P.rec], rax
    mov rax, [rsp + GD_MREC]
    mov [rbx + P.member_rec], rax
    mov rax, [rsp + GD_TREC]
    mov [rbx + P.top_rec], rax
    mov eax, [rsp + GD_ISTART]
    mov [rbx + P.item_start], eax
    FLEAVE

; bool is_type_keyword(Tok k)       edi = k. Leaf. `struct`, `class`, `enum`, `interface`.
is_type_keyword:
    mov eax, 1
    cmp edi, K_STRUCT
    je .yes
    cmp edi, K_CLASS
    je .yes
    cmp edi, K_ENUM
    je .yes
    cmp edi, K_INTERFACE
    je .yes
    xor eax, eax
.yes:
    ret

; bool is_ident(Parser *p, const char *word)
;   rbx = p. True if the current token is the plain name `word`.
is_ident:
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
vec_slot:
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
vec_push8:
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
vec_push4:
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
vec_push1:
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
vec_push_n:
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
new_node:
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
mk_te:
    sub rsp, 8
    mov rcx, rdx
    mov rdx, rsi
    mov esi, edi
    mov edi, TypeExpr_size
    call new_node
    add rsp, 8
    ret

; Pat *mk_pat(PKind k, Loc loc)             edi = k, rsi:rdx = loc; rest = -1
mk_pat:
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
mk_expr:
    sub rsp, 8
    mov rcx, rdx
    mov rdx, rsi
    mov esi, edi
    mov edi, Expr_size
    call new_node
    add rsp, 8
    ret

; Expr *spanned(Parser *p, Expr *e, int first)
;   rdi = p, rsi = e, edx = first; rbx = e (the result).
; Tells the message printer how far the expression e reaches: from the token `first`
; to the last one read. A message about e then marks all of it, not only the word at
; e->loc. Nothing is noted while trying something out, for a single token, or for a
; lambda: its place is its first parameter, which gets messages of its own.
; span_note(e->loc, p->toks[first].loc, p->toks[p->pos - 1].loc) takes its three
; Locs in rdi:esi, rdx:ecx and r8:r9d.
spanned:
    push rbx
    mov rbx, rsi
    cmp dword [rdi + P.spec], 0
    jne .done
    mov eax, [rdi + P.pos]
    mov ecx, eax
    sub ecx, edx
    cmp ecx, 1
    jle .done
    cmp dword [rbx + Expr.kind], E_LAMBDA
    je .done
    mov r9, [rdi + P.toks]
    movsxd rdx, edx
    imul rdx, rdx, Token_size
    add rdx, r9                     ; &p->toks[first]
    dec eax
    movsxd rax, eax
    imul rax, rax, Token_size
    add rax, r9                     ; &p->toks[p->pos - 1]
    mov rdi, [rbx + Expr.loc]
    mov esi, [rbx + Expr.loc + 8]
    mov ecx, [rdx + Token.loc + 8]
    mov rdx, [rdx + Token.loc]
    mov r8, [rax + Token.loc]
    mov r9d, [rax + Token.loc + 8]
    call span_note
.done:
    mov rax, rbx
    pop rbx
    ret

; Stmt *mk_stmt(SKind k, Loc loc)           edi = k, rsi:rdx = loc
mk_stmt:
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
mk_binary:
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
expect_gt:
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
parse_type_args:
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
is_basic_type_tok:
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
parse_type_primary:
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
parse_type:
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
try_type:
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
try_targs:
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
try_decl_start:
    FENTER 0
    mov rbx, rdi
    mov r12d, [rbx + P.pos]
    mov r13d, [rbx + P.splits + V.len]
    call try_type
    mov r14, rax
    test r14, r14
    jz .no
    AT T_IDENT
    jne .not_ident
    PEEKKIND 1
    cmp eax, T_ASSIGN
    je .yes
    cmp eax, T_SEMI
    je .yes
    jmp .no
.not_ident:
    cmp dword [rax + Token.kind], T_TYPENAME
    jne .no
    PEEKKIND 1
    cmp eax, T_ASSIGN
    je .capital
    cmp eax, T_SEMI
    jne .no
.capital:
    CUR rbx
    mov r8, [rax + Token.text]
    PERR_HERE "the name `%s` must start with a lowercase letter; only types and enum cases are capitalized"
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
utf8_put:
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
plain_string:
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
pat_number:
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
parse_pattern_list:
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
parse_pattern_primary:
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
parse_pattern:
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
try_pattern_in:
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
parse_forvars:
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

; ======================================================================== expressions

; const char *skip_nested(const char *s, const char *end)
;   s is just past a `{` inside text; returns the matching `}` (or end). Strings
;   and characters inside are skipped, and so are `{...}` nested in strings.
;   rbx = s, r12 = end, r13d = depth
skip_nested:
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13d, 1
.loop:
    cmp rbx, r12
    jae .at_end
    mov al, [rbx]
    cmp al, '"'
    jne .not_string
    inc rbx
.string:
    cmp rbx, r12
    jae .string_end
    mov al, [rbx]
    cmp al, '"'
    je .string_end
    cmp al, '\'
    jne .string_brace
    inc rbx
    jmp .string_step
.string_brace:
    cmp al, '{'
    jne .string_step
    lea rdi, [rbx + 1]
    mov rsi, r12
    call skip_nested
    mov rbx, rax
.string_step:
    inc rbx
    jmp .string
.string_end:
    inc rbx
    jmp .loop
.not_string:
    cmp al, "'"
    jne .not_char
    inc rbx
.char:
    cmp rbx, r12
    jae .char_end
    mov al, [rbx]
    cmp al, "'"
    je .char_end
    cmp al, '\'
    jne .char_step
    inc rbx
.char_step:
    inc rbx
    jmp .char
.char_end:
    inc rbx
    jmp .loop
.not_char:
    cmp al, '{'
    jne .not_open
    inc r13d
.not_open:
    cmp al, '}'
    jne .next
    dec r13d
    jnz .next
    mov rax, rbx
    FLEAVE
.next:
    inc rbx
    jmp .loop
.at_end:
    mov rax, r12
    FLEAVE

; void push_text_part(Vec *parts, const char *data, size_t len)
;   Appends the StrPart { false, xstrndup(data, len), len, NULL, NULL }.
;   rbx = parts, r12 = data, r13 = len; [rsp] = the StrPart
push_text_part:
    FENTER StrPart_size
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rdi, r12
    mov rsi, r13
    call xstrndup
    mov byte [rsp + StrPart.is_expr], 0
    mov [rsp + StrPart.text], rax
    mov [rsp + StrPart.len], r13d
    mov qword [rsp + StrPart.e], 0
    mov qword [rsp + StrPart.fmt], 0
    mov rdi, rbx
    mov rsi, rsp
    mov edx, StrPart_size
    call vec_push_n
    FLEAVE

; Expr *parse_string(Parser *p, Token *t)
;   A text literal: its text pieces and its {expressions}, each expression parsed
;   by a parser of its own over the tokens of the part between the braces.
;   rbx = p, r12 = t, r13 = s (next byte), r14 = end, r15 = the E_STR node
%define PSR_PARTS   0       ; Vec of StrPart
%define PSR_LIT     16      ; SB with the literal text so far
%define PSR_COL     40      ; int col: the column of s
%define PSR_A       44      ; int a
%define PSR_BYTE    48      ; bool is_byte
%define PSR_CLOSE   56      ; const char *close
%define PSR_SUB     64      ; Parser sp_ (112 bytes)
%define PSR_PART    176     ; StrPart part (40 bytes)
%define PSR_LEXB    216     ; int lex_before
parse_string:
    FENTER 224
    mov rbx, rdi
    mov r12, rsi
    mov edi, E_STR
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    call mk_expr
    mov r15, rax
    xor eax, eax
    mov [rsp + PSR_PARTS + V.data], rax
    mov [rsp + PSR_PARTS + V.len], rax
    mov [rsp + PSR_LIT + SB.data], rax
    mov [rsp + PSR_LIT + SB.len], rax
    mov [rsp + PSR_LIT + SB.cap], rax
    mov r13, [r12 + Token.text]
    movsxd r14, dword [r12 + Token.len]
    add r14, r13
    mov eax, [r12 + Token.loc + Loc.col]
    inc eax
    mov [rsp + PSR_COL], eax
.loop:
    cmp r13, r14
    jae .end
    cmp byte [r13], '{'
    jne .char
    ; ---- an expression in braces
    lea rdi, [r13 + 1]
    mov rsi, r14
    call skip_nested
    mov [rsp + PSR_CLOSE], rax
    cmp rax, r14
    jb .closed
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    PERR "`{` in text has no matching `}`; write `\{` for a brace"
.closed:
    cmp qword [rsp + PSR_LIT + SB.len], 0
    je .no_pending_text
    lea rdi, [rsp + PSR_PARTS]
    mov rsi, [rsp + PSR_LIT + SB.data]
    mov rdx, [rsp + PSR_LIT + SB.len]
    call push_text_part
    mov qword [rsp + PSR_LIT + SB.len], 0
.no_pending_text:
    mov eax, [lex_errors]
    mov [rsp + PSR_LEXB], eax
    ; sub = lex(t->loc.file, s + 1, close - s - 1, t->loc.line, col + 1)
    mov edi, [r12 + Token.loc + Loc.file]
    lea rsi, [r13 + 1]
    mov rdx, [rsp + PSR_CLOSE]
    sub rdx, r13
    dec rdx
    mov ecx, [r12 + Token.loc + Loc.line]
    mov r8d, [rsp + PSR_COL]
    inc r8d
    call lex
    mov ecx, [lex_errors]
    cmp ecx, [rsp + PSR_LEXB]
    je .lexed
    mov rdi, rbx                    ; reported by the lexer
    call pfail
.lexed:
    ; the sub-parser shares the speculation state and the recovery points, not the
    ; split log
    mov [rsp + PSR_SUB + P.toks], rax
    mov [rsp + PSR_SUB + P.ntoks], edx
    mov dword [rsp + PSR_SUB + P.pos], 0
    mov eax, [rbx + P.spec]
    mov [rsp + PSR_SUB + P.spec], eax
    mov rax, [rbx + P.spec_jmp]
    mov [rsp + PSR_SUB + P.spec_jmp], rax
    xor eax, eax
    mov [rsp + PSR_SUB + P.splits + V.data], rax
    mov [rsp + PSR_SUB + P.splits + V.len], rax
    mov [rsp + PSR_SUB + P.no_struct_lit], rax
    mov [rsp + PSR_SUB + P.resume], eax
    mov [rsp + PSR_SUB + P.item_start], rax     ; and eof_err
    mov [rsp + PSR_SUB + P.cur_fn], rax
    mov rax, [rbx + P.mod]
    mov [rsp + PSR_SUB + P.mod], rax
    mov rax, [rbx + P.rec]
    mov [rsp + PSR_SUB + P.rec], rax
    mov rax, [rbx + P.member_rec]
    mov [rsp + PSR_SUB + P.member_rec], rax
    mov rax, [rbx + P.top_rec]
    mov [rsp + PSR_SUB + P.top_rec], rax
    mov eax, [rbx + P.quiet]
    mov [rsp + PSR_SUB + P.quiet], eax
    cmp edx, 1
    jg .not_empty
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    PERR "`{}` in text is empty; write `\{` for a brace"
.not_empty:
    xor eax, eax
    mov byte [rsp + PSR_PART + StrPart.is_expr], 1
    mov [rsp + PSR_PART + StrPart.text], rax
    mov [rsp + PSR_PART + StrPart.len], eax
    mov [rsp + PSR_PART + StrPart.e], rax
    mov [rsp + PSR_PART + StrPart.fmt], rax
    lea rdi, [rsp + PSR_SUB]
    call parse_expr
    mov [rsp + PSR_PART + StrPart.e], rax
    ; the token after the expression: `:` and a format, or the end
    movsxd rax, dword [rsp + PSR_SUB + P.pos]
    imul rax, rax, Token_size
    add rax, [rsp + PSR_SUB + P.toks]
    mov ecx, [rax + Token.kind]
    cmp ecx, T_COLON
    jne .no_format
    mov rsi, [rax + Token.text]     ; rsi = f, rdx = fe; spaces around are dropped
    inc rsi
    mov rdx, [rsp + PSR_CLOSE]
.skip_lead:
    cmp rsi, rdx
    jae .trim_tail
    cmp byte [rsi], ' '
    jne .trim_tail
    inc rsi
    jmp .skip_lead
.trim_tail:
    cmp rdx, rsi
    jbe .have_format
    cmp byte [rdx - 1], ' '
    jne .have_format
    dec rdx
    jmp .trim_tail
.have_format:
    mov rdi, rsi
    sub rdx, rsi
    mov rsi, rdx
    call xstrndup
    mov [rsp + PSR_PART + StrPart.fmt], rax
    jmp .push_part
.no_format:
    cmp ecx, T_EOF
    je .push_part
    mov [rsp + PSR_A], ecx
    mov r13, [rax + Token.loc]      ; s is reloaded below, so r13/r14 may be used
    mov r14d, [rax + Token.loc + 8]
    mov edi, ecx
    call tok_name
    mov r8, rax
    mov rsi, r13
    mov edx, r14d
    PERR "unexpected `%s` inside `{...}` in text"
.push_part:
    lea rdi, [rsp + PSR_PARTS]
    lea rsi, [rsp + PSR_PART]
    mov edx, StrPart_size
    call vec_push_n
    ; count the columns up to and including the `}` (UTF-8 lead bytes only)
    mov rcx, [rsp + PSR_CLOSE]
    mov eax, [rsp + PSR_COL]
.count:
    cmp r13, rcx
    ja .counted
    movzx edx, byte [r13]
    and edx, 0xC0
    cmp edx, 0x80
    je .continuation
    inc eax
.continuation:
    inc r13
    jmp .count
.counted:
    mov [rsp + PSR_COL], eax
    mov r13, rcx
    inc r13                         ; s = close + 1
    jmp .loop
.char:
    ; ---- one character or escape
    mov dword [rsp + PSR_A], 0
    mov byte [rsp + PSR_BYTE], 0
    mov rdi, r13
    mov rsi, r14
    lea rdx, [rsp + PSR_A]
    lea rcx, [rsp + PSR_BYTE]
    call decode_char
    test rax, rax
    jns .valid
    mov rsi, [r12 + Token.loc]
    mov edx, [rsp + PSR_COL]
    PERR "this text contains an escape that is not valid"
.valid:
    cmp byte [rsp + PSR_BYTE], 0
    je .utf8
    lea rdi, [rsp + PSR_LIT]
    mov esi, eax
    call sb_putc
    jmp .advance
.utf8:
    lea rdi, [rsp + PSR_LIT]
    mov rsi, rax
    call utf8_put
.advance:
    ; col += 1 + (an escape ? a - 1 : 0); s += a
    mov ecx, [rsp + PSR_A]
    mov eax, [rsp + PSR_COL]
    inc eax
    cmp byte [r13], '\'
    jne .no_escape
    add eax, ecx
    dec eax
.no_escape:
    mov [rsp + PSR_COL], eax
    movsxd rcx, ecx
    add r13, rcx
    jmp .loop
.end:
    cmp qword [rsp + PSR_LIT + SB.len], 0
    jne .last_text
    cmp dword [rsp + PSR_PARTS + V.len], 0
    jne .finish
.last_text:
    lea rdi, [rsp + PSR_PARTS]
    mov rsi, [rsp + PSR_LIT + SB.data]
    test rsi, rsi
    jnz .have_lit
    mov rsi, empty_str
.have_lit:
    mov rdx, [rsp + PSR_LIT + SB.len]
    call push_text_part
.finish:
    mov rax, [rsp + PSR_PARTS + V.data]
    mov [r15 + Expr.parts], rax
    mov eax, [rsp + PSR_PARTS + V.len]
    mov [r15 + Expr.nparts], eax
    mov rax, r15
    FLEAVE

; bool lambda_ahead(Parser *p)
;   rdi = p. Leaf. `x =>`, or a parenthesized list whose `)` is followed by `=>`
;   before any `;`, `{`, `}` or the end.
;   rdx = toks, esi = i, r8d = ntoks, r9d = depth
lambda_ahead:
    CUR rdi
    cmp dword [rax + Token.kind], T_IDENT
    jne .not_ident
    PEEKN rdi, 1
    cmp dword [rax + Token.kind], T_ARROW
    je .yes
    jmp .no
.not_ident:
    cmp dword [rax + Token.kind], T_LPAREN
    jne .no
    mov rdx, [rdi + P.toks]
    mov esi, [rdi + P.pos]
    mov r8d, [rdi + P.ntoks]
    xor r9d, r9d
.scan:
    cmp esi, r8d
    jge .no
    movsxd rax, esi
    imul rax, rax, Token_size
    mov ecx, [rdx + rax + Token.kind]
    cmp ecx, T_LPAREN
    jne .not_open
    inc r9d
    jmp .step
.not_open:
    cmp ecx, T_RPAREN
    jne .not_close
    dec r9d
    jnz .step
    lea ecx, [rsi + 1]
    cmp ecx, r8d
    jge .no
    cmp dword [rdx + rax + Token_size + Token.kind], T_ARROW
    je .yes
    jmp .no
.not_close:
    cmp ecx, T_SEMI
    je .no
    cmp ecx, T_LBRACE
    je .no
    cmp ecx, T_RBRACE
    je .no
    cmp ecx, T_EOF
    je .no
.step:
    inc esi
    jmp .scan
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; Expr *parse_lambda(Parser *p)
;   rbx = p, r12 = the E_LAMBDA node, r13b = saved no_struct_lit
;   [rsp + 0] Vec params, [rsp + 16] Param pa (40 bytes)
%define LM_V   0
%define LM_PA  16
parse_lambda:
    FENTER 56
    mov rbx, rdi
    LOC_HERE
    mov edi, E_LAMBDA
    call mk_expr
    mov r12, rax
    xor eax, eax
    mov [rsp + LM_V + V.data], rax
    mov [rsp + LM_V + V.len], rax
    AT T_IDENT
    jne .list
    ; x => ...
    mov rcx, [rax + Token.text]
    mov [rsp + LM_PA + Param.name], rcx
    mov qword [rsp + LM_PA + Param.type], 0
    mov rcx, [rax + Token.loc]
    mov [rsp + LM_PA + Param.loc], rcx
    mov ecx, [rax + Token.loc + 8]
    mov [rsp + LM_PA + Param.loc + 8], ecx
    mov dword [rsp + LM_PA + Param.is_ref], 0
    mov qword [rsp + LM_PA + Param.def], 0
    lea rdi, [rsp + LM_V]
    lea rsi, [rsp + LM_PA]
    mov edx, Param_size
    call vec_push_n
    NEXT
    jmp .arrow
.list:
    EXPECT T_LPAREN, "to start the lambda's parameters"
.param:
    AT T_RPAREN
    je .params_done
    xor eax, eax
    mov [rsp + LM_PA + Param.name], rax
    mov [rsp + LM_PA + Param.type], rax
    mov [rsp + LM_PA + Param.loc], rax
    mov [rsp + LM_PA + Param.loc + 8], rax
    mov [rsp + LM_PA + Param.def], rax
    LOC_HERE
    mov [rsp + LM_PA + Param.loc], rsi
    mov [rsp + LM_PA + Param.loc + 8], edx
    AT T_IDENT
    jne .typed
    PEEKKIND 1
    cmp eax, T_COMMA
    je .untyped
    cmp eax, T_RPAREN
    jne .typed
.untyped:
    CUR rbx
    mov rax, [rax + Token.text]
    mov [rsp + LM_PA + Param.name], rax
    NEXT
    jmp .push
.typed:
    mov rdi, rbx
    call parse_type
    mov [rsp + LM_PA + Param.type], rax
    EXPECT T_IDENT, "as the parameter's name"
    mov rcx, [rax + Token.text]
    mov [rsp + LM_PA + Param.name], rcx
    mov rcx, [rax + Token.loc]
    mov [rsp + LM_PA + Param.loc], rcx
    mov ecx, [rax + Token.loc + 8]
    mov [rsp + LM_PA + Param.loc + 8], ecx
.push:
    lea rdi, [rsp + LM_V]
    lea rsi, [rsp + LM_PA]
    mov edx, Param_size
    call vec_push_n
    ACCEPT T_COMMA
    jnz .param
.params_done:
    EXPECT T_RPAREN, "to close the lambda's parameters"
.arrow:
    EXPECT T_ARROW, "in the lambda"
    mov rax, [rsp + LM_V + V.data]
    mov [r12 + Expr.params], rax
    mov eax, [rsp + LM_V + V.len]
    mov [r12 + Expr.nparams], eax
    mov r13b, [rbx + P.no_struct_lit]
    mov byte [rbx + P.no_struct_lit], 0
    AT T_LBRACE
    jne .expr_body
    mov rdi, rbx
    call parse_block
    mov [r12 + Expr.body_block], rax
    jmp .done
.expr_body:
    mov [rbx + P.no_struct_lit], r13b
    mov rdi, rbx
    call parse_expr
    mov [r12 + Expr.body_expr], rax
.done:
    mov [rbx + P.no_struct_lit], r13b
    mov rax, r12
    FLEAVE

; void parse_args(Parser *p, Expr *call)
;   After `(`: the arguments, each maybe marked `ref`, up to `)`.
;   rbx = p, r12 = call, r13b = saved no_struct_lit; [rsp] Vec args, [rsp+16] Vec refs
parse_args:
    FENTER 32
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rsp + 0 + V.data], rax
    mov [rsp + 0 + V.len], rax
    mov [rsp + 16 + V.data], rax
    mov [rsp + 16 + V.len], rax
    mov r13b, [rbx + P.no_struct_lit]
    mov byte [rbx + P.no_struct_lit], 0
.arg:
    AT T_RPAREN
    je .done
    ACCEPT K_REF
    lea rdi, [rsp + 16]
    mov esi, eax
    call vec_push1
    mov rdi, rbx
    call parse_expr
    VPUSH rsp, rax
    ACCEPT T_COMMA
    jnz .arg
.done:
    EXPECT T_RPAREN, "to close the argument list"
    mov [rbx + P.no_struct_lit], r13b
    mov rax, [rsp + V.data]
    mov [r12 + Expr.items], rax
    mov eax, [rsp + V.len]
    mov [r12 + Expr.nitems], eax
    mov rax, [rsp + 16 + V.data]
    mov [r12 + Expr.refs], rax
    FLEAVE

; void parse_comp_clauses(Parser *p, Expr *e)
;   `for vars in iter [if cond]` clauses of a comprehension.
;   rbx = p, r12 = e; [rsp] Vec of CompClause, [rsp+16] CompClause c (56 bytes)
%define CC_V  0
%define CC_C  16
parse_comp_clauses:
    FENTER 72
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rsp + CC_V + V.data], rax
    mov [rsp + CC_V + V.len], rax
.clause:
    AT K_FOR
    jne .done
    NEXT
    lea rdi, [rsp + CC_C + CompClause.vars]
    mov rsi, rbx
    call parse_forvars
    mov qword [rsp + CC_C + CompClause.iter], 0
    mov qword [rsp + CC_C + CompClause.cond], 0
    EXPECT K_IN, "in the comprehension"
    ; the loop source stops before `if`, `for` or the closing bracket
    mov rdi, rbx
    call parse_expr
    mov [rsp + CC_C + CompClause.iter], rax
    ACCEPT K_IF
    jz .no_cond
    mov rdi, rbx
    call parse_expr
    mov [rsp + CC_C + CompClause.cond], rax
.no_cond:
    lea rdi, [rsp + CC_V]
    lea rsi, [rsp + CC_C]
    mov edx, CompClause_size
    call vec_push_n
    jmp .clause
.done:
    mov rax, [rsp + CC_V + V.data]
    mov [r12 + Expr.comps], rax
    mov eax, [rsp + CC_V + V.len]
    mov [r12 + Expr.ncomps], eax
    FLEAVE

; Expr *parse_struct_lit(Parser *p, TypeExpr *te, Loc loc)
;   `{ name: value, ... }` after a type name.
;   rbx = p, r12 = the E_STRUCT_LIT node, r13b = saved no_struct_lit, r14 = name token
;   [rsp] Vec vals, [rsp+16] Vec names
parse_struct_lit:
    FENTER 32
    mov rbx, rdi
    mov r12, rsi                    ; te for a moment
    mov edi, E_STRUCT_LIT
    mov rsi, rdx
    mov rdx, rcx
    call mk_expr
    mov [rax + Expr.texpr], r12
    mov r12, rax
    xor eax, eax
    mov [rsp + 0 + V.data], rax
    mov [rsp + 0 + V.len], rax
    mov [rsp + 16 + V.data], rax
    mov [rsp + 16 + V.len], rax
    EXPECT T_LBRACE, "to start the fields"
    mov r13b, [rbx + P.no_struct_lit]
    mov byte [rbx + P.no_struct_lit], 0
.field:
    AT T_RBRACE
    je .done
    EXPECT T_IDENT, "as a field name"
    mov r14, rax
    EXPECT T_COLON, "after the field name"
    VPUSH rsp + 16, [r14 + Token.text]
    mov rdi, rbx
    call parse_expr
    VPUSH rsp, rax
    ACCEPT T_COMMA
    jnz .field
.done:
    EXPECT T_RBRACE, "to close the fields"
    mov [rbx + P.no_struct_lit], r13b
    mov rax, [rsp + 16 + V.data]
    mov [r12 + Expr.names], rax
    mov rax, [rsp + V.data]
    mov [r12 + Expr.vals], rax
    mov eax, [rsp + V.len]
    mov [r12 + Expr.nitems], eax
    mov rax, r12
    FLEAVE

; Expr *parse_primary(Parser *p)
;   rbx = p, r12 = t (first token), r13:r14d = its loc, r15 = node being built
%define PR_V      0        ; Vec (items, keys)
%define PR_V2     16       ; Vec (values)
%define PR_SAVE   32       ; bool saved no_struct_lit
%define PR_TARGS  40       ; TypeExpr **targs
%define PR_NT     48       ; int ntargs
%define PR_K      56       ; Expr *: the first element / key
%define PR_VAL    64       ; Expr *: the first value
parse_primary:
    FENTER 72
    mov rbx, rdi
    CUR rbx
    mov r12, rax
    mov r13, [r12 + Token.loc]
    mov r14d, [r12 + Token.loc + 8]
    mov eax, [r12 + Token.kind]
    cmp eax, T_INT
    je .int
    cmp eax, T_FLOAT
    je .float
    cmp eax, T_CHAR
    je .char
    cmp eax, T_STRING
    je .string
    cmp eax, K_TRUE
    je .bool
    cmp eax, K_FALSE
    je .bool
    cmp eax, K_NONE
    je .none
    cmp eax, K_THIS
    je .this
    cmp eax, K_SUPER
    je .super
    cmp eax, T_IDENT
    je .ident
    cmp eax, T_TYPENAME
    je .typename
    cmp eax, T_LPAREN
    je .paren
    cmp eax, T_LBRACKET
    je .list
    cmp eax, T_LBRACE
    je .braces
    jmp .other

.int:
    mov edi, E_INT
    jmp .with_ival
.char:
    mov edi, E_CHAR
.with_ival:
    NEXT
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov rcx, [r12 + Token.ival]
    mov [rax + Expr.ival], rcx
    FLEAVE
.float:
    NEXT
    mov edi, E_FLOAT
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    movsd xmm0, [r12 + Token.fval]
    movsd [rax + Expr.fval], xmm0
    FLEAVE
.string:
    NEXT
    mov rdi, rbx
    mov rsi, r12
    call parse_string
    FLEAVE
.bool:
    NEXT
    mov edi, E_BOOL
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    xor ecx, ecx
    cmp dword [r12 + Token.kind], K_TRUE
    sete cl
    mov [rax + Expr.ival], rcx
    FLEAVE
.none:
    mov edi, E_NONE
    jmp .bare
.this:
    mov edi, E_THIS
    jmp .bare
.super:
    mov edi, E_SUPER
.bare:
    NEXT
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    FLEAVE

.ident:
    NEXT
    mov edi, E_IDENT
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov r15, rax
    mov rax, [r12 + Token.text]
    mov [r15 + Expr.name], rax
    AT T_LT
    jne .ret_e
    mov rdi, rbx
    lea rsi, [r15 + Expr.targs]
    lea rdx, [r15 + Expr.ntargs]
    mov ecx, T_LPAREN
    mov r8d, T_LPAREN
    mov r9d, T_LPAREN
    call try_targs
    jmp .ret_e

.typename:
    NEXT
    mov qword [rsp + PR_TARGS], 0
    mov dword [rsp + PR_NT], 0
    AT T_LT
    jne .typename_args_done
    mov rdi, rbx
    lea rsi, [rsp + PR_TARGS]
    lea rdx, [rsp + PR_NT]
    mov ecx, T_LPAREN
    mov r8d, T_LBRACE
    mov r9d, T_DOT
    call try_targs
.typename_args_done:
    AT T_LBRACE
    jne .typename_expr
    cmp byte [rbx + P.no_struct_lit], 0
    jne .typename_expr
    ; Name { ... }: a struct literal
    mov edi, TE_NAME
    mov rsi, r13
    mov edx, r14d
    call mk_te
    mov rcx, [r12 + Token.text]
    mov [rax + TypeExpr.name], rcx
    mov rcx, [rsp + PR_TARGS]
    mov [rax + TypeExpr.args], rcx
    mov ecx, [rsp + PR_NT]
    mov [rax + TypeExpr.nargs], ecx
    mov rdi, rbx
    mov rsi, rax
    mov rdx, r13
    mov ecx, r14d
    call parse_struct_lit
    FLEAVE
.typename_expr:
    mov edi, E_TYPENAME
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov rcx, [r12 + Token.text]
    mov [rax + Expr.name], rcx
    mov rcx, [rsp + PR_TARGS]
    mov [rax + Expr.targs], rcx
    mov ecx, [rsp + PR_NT]
    mov [rax + Expr.ntargs], ecx
    FLEAVE

.paren:
    ; (e) or a tuple (a, b, ...)
    NEXT
    mov al, [rbx + P.no_struct_lit]
    mov [rsp + PR_SAVE], al
    mov byte [rbx + P.no_struct_lit], 0
    mov rdi, rbx
    call parse_expr
    mov [rsp + PR_K], rax
    AT T_COMMA
    jne .paren_close
    xor eax, eax
    mov [rsp + PR_V + V.data], rax
    mov [rsp + PR_V + V.len], rax
    VPUSH rsp + PR_V, [rsp + PR_K]
.tuple_item:
    ACCEPT T_COMMA
    jz .tuple_done
    mov rdi, rbx
    call parse_expr
    VPUSH rsp + PR_V, rax
    jmp .tuple_item
.tuple_done:
    EXPECT T_RPAREN, "to close the tuple"
    mov al, [rsp + PR_SAVE]
    mov [rbx + P.no_struct_lit], al
    mov edi, E_TUPLE
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov rcx, [rsp + PR_V + V.data]
    mov [rax + Expr.items], rcx
    mov ecx, [rsp + PR_V + V.len]
    mov [rax + Expr.nitems], ecx
    FLEAVE
.paren_close:
    EXPECT T_RPAREN, "to close the parenthesis"
    mov al, [rsp + PR_SAVE]
    mov [rbx + P.no_struct_lit], al
    mov rax, [rsp + PR_K]
    FLEAVE

.list:
    ; [a, b, ...] or [e for ...]
    NEXT
    mov al, [rbx + P.no_struct_lit]
    mov [rsp + PR_SAVE], al
    mov byte [rbx + P.no_struct_lit], 0
    mov edi, E_LIST
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov r15, rax
    AT T_RBRACKET
    je .list_close
    mov rdi, rbx
    call parse_expr
    mov [rsp + PR_K], rax
    AT K_FOR
    jne .list_items
    mov dword [r15 + Expr.kind], E_COMP
    mov dword [r15 + Expr.brace_kind], 0
    mov rax, [rsp + PR_K]
    mov [r15 + Expr.a], rax
    mov rdi, rbx
    mov rsi, r15
    call parse_comp_clauses
    jmp .list_close
.list_items:
    xor eax, eax
    mov [rsp + PR_V + V.data], rax
    mov [rsp + PR_V + V.len], rax
    VPUSH rsp + PR_V, [rsp + PR_K]
.list_item:
    ACCEPT T_COMMA
    jz .list_items_done
    AT T_RBRACKET
    je .list_items_done
    mov rdi, rbx
    call parse_expr
    VPUSH rsp + PR_V, rax
    jmp .list_item
.list_items_done:
    mov rax, [rsp + PR_V + V.data]
    mov [r15 + Expr.items], rax
    mov eax, [rsp + PR_V + V.len]
    mov [r15 + Expr.nitems], eax
.list_close:
    EXPECT T_RBRACKET, "to close the list"
    mov al, [rsp + PR_SAVE]
    mov [rbx + P.no_struct_lit], al
    jmp .ret_e

.braces:
    ; {} or a map {k: v, ...} or a set {a, ...}, or a comprehension of either
    NEXT
    mov al, [rbx + P.no_struct_lit]
    mov [rsp + PR_SAVE], al
    mov byte [rbx + P.no_struct_lit], 0
    mov edi, E_BRACES
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov r15, rax
    AT T_RBRACE
    je .braces_close
    mov rdi, rbx
    call parse_expr
    mov [rsp + PR_K], rax
    ACCEPT T_COLON
    jz .set
    mov rdi, rbx
    call parse_expr
    mov [rsp + PR_VAL], rax
    AT K_FOR
    jne .map_items
    mov dword [r15 + Expr.kind], E_COMP
    mov dword [r15 + Expr.brace_kind], 1
    mov rax, [rsp + PR_K]
    mov [r15 + Expr.a], rax
    mov rax, [rsp + PR_VAL]
    mov [r15 + Expr.b], rax
    mov rdi, rbx
    mov rsi, r15
    call parse_comp_clauses
    jmp .braces_close
.map_items:
    xor eax, eax
    mov [rsp + PR_V + V.data], rax
    mov [rsp + PR_V + V.len], rax
    mov [rsp + PR_V2 + V.data], rax
    mov [rsp + PR_V2 + V.len], rax
    VPUSH rsp + PR_V, [rsp + PR_K]
    VPUSH rsp + PR_V2, [rsp + PR_VAL]
.map_item:
    ACCEPT T_COMMA
    jz .map_done
    AT T_RBRACE
    je .map_done
    mov rdi, rbx
    call parse_expr
    VPUSH rsp + PR_V, rax
    EXPECT T_COLON, "between a key and its value"
    mov rdi, rbx
    call parse_expr
    VPUSH rsp + PR_V2, rax
    jmp .map_item
.map_done:
    mov dword [r15 + Expr.brace_kind], 1
    mov rax, [rsp + PR_V + V.data]
    mov [r15 + Expr.items], rax
    mov rax, [rsp + PR_V2 + V.data]
    mov [r15 + Expr.vals], rax
    mov eax, [rsp + PR_V + V.len]
    mov [r15 + Expr.nitems], eax
    jmp .braces_close
.set:
    AT K_FOR
    jne .set_items
    mov dword [r15 + Expr.kind], E_COMP
    mov dword [r15 + Expr.brace_kind], 2
    mov rax, [rsp + PR_K]
    mov [r15 + Expr.a], rax
    mov rdi, rbx
    mov rsi, r15
    call parse_comp_clauses
    jmp .braces_close
.set_items:
    xor eax, eax
    mov [rsp + PR_V + V.data], rax
    mov [rsp + PR_V + V.len], rax
    VPUSH rsp + PR_V, [rsp + PR_K]
.set_item:
    ACCEPT T_COMMA
    jz .set_done
    AT T_RBRACE
    je .set_done
    mov rdi, rbx
    call parse_expr
    VPUSH rsp + PR_V, rax
    jmp .set_item
.set_done:
    mov dword [r15 + Expr.brace_kind], 2
    mov rax, [rsp + PR_V + V.data]
    mov [r15 + Expr.items], rax
    mov eax, [rsp + PR_V + V.len]
    mov [r15 + Expr.nitems], eax
.braces_close:
    EXPECT T_RBRACE, "to close the braces"
    mov al, [rsp + PR_SAVE]
    mov [rbx + P.no_struct_lit], al
    jmp .ret_e

.other:
    ; int(x), float(x), ...: a conversion
    mov edi, [r12 + Token.kind]
    call is_basic_type_tok
    test eax, eax
    jz .not_conv
    cmp dword [r12 + Token.kind], K_VOID
    je .not_conv
    PEEKKIND 1
    cmp eax, T_LPAREN
    jne .not_conv
    add dword [rbx + P.pos], 2
    mov edi, E_CONVCALL
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov r15, rax
    mov edi, TE_NAME
    mov rsi, r13
    mov edx, r14d
    call mk_te
    mov ecx, [r12 + Token.kind]
    mov [rax + TypeExpr.tok], ecx
    mov [r15 + Expr.texpr], rax
    mov al, [rbx + P.no_struct_lit]
    mov [rsp + PR_SAVE], al
    mov byte [rbx + P.no_struct_lit], 0
    mov rdi, rbx
    call parse_expr
    mov [r15 + Expr.a], rax
    EXPECT T_RPAREN, "to close the conversion"
    mov al, [rsp + PR_SAVE]
    mov [rbx + P.no_struct_lit], al
    jmp .ret_e
.not_conv:
    cmp dword [r12 + Token.kind], K_PARALLEL
    jne .not_parallel
    ; parallel [f(x) for x in xs]
    NEXT
    AT T_LBRACKET
    je .parallel_list
    PERR_HERE "`parallel` in an expression must be followed by a list comprehension: `parallel [f(x) for x in xs]`"
.parallel_list:
    mov rdi, rbx
    call parse_primary
    cmp dword [rax + Expr.kind], E_COMP
    je .parallel_comp
    mov rsi, r13
    mov edx, r14d
    PERR "`parallel` in an expression must be followed by a list comprehension: `parallel [f(x) for x in xs]`"
.parallel_comp:
    mov byte [rax + Expr.is_parallel], 1
    mov [rax + Expr.loc], r13
    mov [rax + Expr.loc + 8], r14d
    FLEAVE
.not_parallel:
    cmp dword [r12 + Token.kind], K_FORALL
    je .quant
    cmp dword [r12 + Token.kind], K_EXISTS
    je .quant
    mov edi, [r12 + Token.kind]
    call tok_name
    mov r8, rax
    mov rsi, r13
    mov edx, r14d
    PERR "expected an expression, but found `%s`"
.quant:
    ; forall (x in range) body, exists (x in range) body
    NEXT
    mov edi, E_QUANT
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov r15, rax
    mov eax, [r12 + Token.kind]
    mov [r15 + Expr.op], eax
    cmp eax, K_FORALL
    jne .exists
    EXPECT T_LPAREN, "after `forall`"
    jmp .quant_name
.exists:
    EXPECT T_LPAREN, "after `exists`"
.quant_name:
    CUR rbx
    mov r12, rax                    ; the name token (t is no longer needed)
    EXPECT T_IDENT, "as the name that goes through the range"
    mov rax, [r12 + Token.text]
    mov [r15 + Expr.name], rax
    EXPECT K_IN, "after the name"
    mov al, [rbx + P.no_struct_lit]
    mov [rsp + PR_SAVE], al
    mov byte [rbx + P.no_struct_lit], 0
    mov rdi, rbx
    call parse_expr
    mov [r15 + Expr.a], rax
    EXPECT T_RPAREN, "to close the range"
    mov al, [rsp + PR_SAVE]
    mov [rbx + P.no_struct_lit], al
    mov rdi, rbx
    call parse_expr
    mov [r15 + Expr.b], rax
.ret_e:
    mov rax, r15
    FLEAVE

; Expr *parse_postfix(Parser *p)
;   A primary expression followed by calls, indexing, slices and `.member`s.
;   rbx = p, r12 = e (the expression so far), r13:r14d = loc of the suffix,
;   r15 = the token after `.` / the new node
;   After the primary expression and after each suffix the expression so far is
;   given its extent (spanned): .step is the step of the C loop, so it also runs
;   where the C says `continue`.
%define PF_SAVE   0        ; bool saved no_struct_lit
%define PF_SLICE  1        ; bool is_slice
%define PF_FIRST  4        ; int first: the first token of the expression
%define PF_LO     8        ; Expr *lo
%define PF_HI     16       ; Expr *hi
%define PF_DOT    24       ; const char *: the `.` inside a float token
%define PF_F1     32       ; Expr *f1
parse_postfix:
    FENTER 40
    mov rbx, rdi
    mov eax, [rbx + P.pos]
    mov [rsp + PF_FIRST], eax
    call parse_primary
    mov r12, rax
.step:
    mov rdi, rbx
    mov rsi, r12
    mov edx, [rsp + PF_FIRST]
    call spanned
.suffix:
    LOC_HERE
    mov r13, rsi
    mov r14d, edx
    AT T_LPAREN
    je .call
    cmp dword [rax + Token.kind], T_LBRACKET
    je .index
    cmp dword [rax + Token.kind], T_DOT
    je .member
    mov rax, r12
    FLEAVE

.call:
    NEXT
    mov edi, E_CALL
    mov rsi, [r12 + Expr.loc]
    mov edx, [r12 + Expr.loc + 8]
    call mk_expr
    mov [rax + Expr.a], r12
    mov r12, rax
    mov rdi, rbx
    mov rsi, r12
    call parse_args
    jmp .step

.index:
    NEXT
    mov al, [rbx + P.no_struct_lit]
    mov [rsp + PF_SAVE], al
    mov byte [rbx + P.no_struct_lit], 0
    xor eax, eax
    mov [rsp + PF_LO], rax
    mov [rsp + PF_HI], rax
    mov [rsp + PF_SLICE], al
    AT T_DOTDOT
    jne .index_expr
    ; [..hi] or [..]
    NEXT
    mov byte [rsp + PF_SLICE], 1
    AT T_RBRACKET
    je .index_close
    mov rdi, rbx
    call parse_expr
    mov [rsp + PF_HI], rax
    jmp .index_close
.index_expr:
    mov rdi, rbx
    call parse_expr
    cmp dword [rax + Expr.kind], E_RANGE
    jne .plain_index
    cmp dword [rax + Expr.op], 0    ; op marks a parenthesized range
    jne .plain_index
    mov byte [rsp + PF_SLICE], 1
    mov rcx, [rax + Expr.a]
    mov [rsp + PF_LO], rcx
    mov rcx, [rax + Expr.b]
    mov [rsp + PF_HI], rcx
    jmp .index_close
.plain_index:
    mov [rsp + PF_LO], rax
.index_close:
    EXPECT T_RBRACKET, "to close the index"
    mov al, [rsp + PF_SAVE]
    mov [rbx + P.no_struct_lit], al
    mov edi, E_INDEX
    cmp byte [rsp + PF_SLICE], 0
    je .index_kind
    mov edi, E_SLICE
.index_kind:
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov [rax + Expr.a], r12
    mov rcx, [rsp + PF_LO]
    mov [rax + Expr.b], rcx
    mov rcx, [rsp + PF_HI]
    mov [rax + Expr.c], rcx
    cmp byte [rsp + PF_SLICE], 0
    je .index_done
    cmp qword [rsp + PF_LO], 0
    sete byte [rax + Expr.open_lo]
    cmp qword [rsp + PF_HI], 0
    sete byte [rax + Expr.open_hi]
.index_done:
    mov r12, rax
    jmp .step

.member:
    NEXT
    CUR rbx
    mov r15, rax                    ; n
    mov eax, [r15 + Token.kind]
    cmp eax, T_INT
    jne .not_int
    ; t.0
    NEXT
    mov edi, E_TUPLE_FIELD
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov [rax + Expr.a], r12
    mov rcx, [r15 + Token.ival]
    mov [rax + Expr.ival], rcx
    mov r12, rax
    jmp .step
.not_int:
    cmp eax, T_FLOAT
    jne .not_float
    ; `t.0.1` reaches the lexer as `t` `.` `0.1`: it is two tuple parts
    mov rdi, [r15 + Token.text]
    mov esi, '.'
    movsxd rdx, dword [r15 + Token.len]
    call memchr
    test rax, rax
    jz .not_float
    mov [rsp + PF_DOT], rax
    mov rdi, [r15 + Token.text]
    mov esi, 'e'
    movsxd rdx, dword [r15 + Token.len]
    call memchr
    test rax, rax
    jnz .not_float
    mov rdi, [r15 + Token.text]
    mov esi, 'E'
    movsxd rdx, dword [r15 + Token.len]
    call memchr
    test rax, rax
    jnz .not_float
    NEXT
    mov edi, E_TUPLE_FIELD
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov [rsp + PF_F1], rax
    mov [rax + Expr.a], r12
    mov rdi, [r15 + Token.text]     ; the digits before the dot
    mov rsi, [rsp + PF_DOT]
    sub rsi, rdi
    call xstrndup
    mov rdi, rax
    xor esi, esi
    mov edx, 10
    call strtoull
    mov rcx, [rsp + PF_F1]
    mov [rcx + Expr.ival], rax
    mov edi, E_TUPLE_FIELD
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov r12, rax
    mov rcx, [rsp + PF_F1]
    mov [r12 + Expr.a], rcx
    mov rdi, [rsp + PF_DOT]         ; the digits after the dot
    inc rdi
    movsxd rsi, dword [r15 + Token.len]
    add rsi, [r15 + Token.text]
    sub rsi, rdi
    call xstrndup
    mov rdi, rax
    xor esi, esi
    mov edx, 10
    call strtoull
    mov [r12 + Expr.ival], rax
    jmp .step
.not_float:
    mov eax, [r15 + Token.kind]
    cmp eax, T_IDENT
    je .name
    cmp eax, T_TYPENAME
    je .name
    cmp eax, K_AS
    jl .bad_member
    cmp eax, K_F64
    jg .bad_member
.name:
    NEXT
    mov edi, E_FIELD
    mov rsi, [r15 + Token.loc]
    mov edx, [r15 + Token.loc + 8]
    call mk_expr
    mov r13, rax                    ; f (the loc of the suffix is no longer needed)
    mov [r13 + Expr.a], r12
    mov eax, [r15 + Token.kind]
    cmp eax, T_IDENT
    je .name_text
    cmp eax, T_TYPENAME
    je .name_text
    mov edi, eax                    ; a keyword used as a member name
    call tok_name
    mov rdi, rax
    call intern
    jmp .have_name
.name_text:
    mov rax, [r15 + Token.text]
.have_name:
    mov [r13 + Expr.name], rax
    cmp dword [r15 + Token.kind], T_TYPENAME
    jne .lower_member
    mov dword [r13 + Expr.op], 1    ; capitalized member: a type or an enum case
    AT T_LBRACE
    jne .member_done
    cmp byte [rbx + P.no_struct_lit], 0
    jne .member_done
    cmp dword [r12 + Expr.kind], E_IDENT
    jne .member_done
    ; module.Name { ... }
    mov edi, TE_NAME
    mov rsi, [r12 + Expr.loc]
    mov edx, [r12 + Expr.loc + 8]
    call mk_te
    mov rcx, [r15 + Token.text]
    mov [rax + TypeExpr.name], rcx
    mov rcx, [r12 + Expr.name]
    mov [rax + TypeExpr.qual], rcx
    mov rdi, rbx
    mov rsi, rax
    mov rdx, [r12 + Expr.loc]
    mov ecx, [r12 + Expr.loc + 8]
    call parse_struct_lit
    mov r12, rax
    jmp .step
.lower_member:
    AT T_LT
    jne .member_done
    mov rdi, rbx
    lea rsi, [r13 + Expr.targs]
    lea rdx, [r13 + Expr.ntargs]
    mov ecx, T_LPAREN
    mov r8d, T_LPAREN
    mov r9d, T_LPAREN
    call try_targs
.member_done:
    mov r12, r13
    jmp .step
.bad_member:
    mov rsi, [r15 + Token.loc]
    mov edx, [r15 + Token.loc + 8]
    PERR "expected a name after `.`"

; Expr *parse_unary(Parser *p)
;   rbx = p, r12 = t, r13 = the node, r14d = first (the first token).
;   `-x`, `!x`, `~x`, `try x`, or a postfix expression.
parse_unary:
    FENTER 0
    mov rbx, rdi
    CUR rbx
    mov r12, rax
    mov r14d, [rbx + P.pos]
    mov eax, [r12 + Token.kind]
    cmp eax, T_MINUS
    je .unary
    cmp eax, T_BANG
    je .unary
    cmp eax, T_TILDE
    je .unary
    cmp eax, K_TRY
    je .try
    mov rdi, rbx
    call parse_postfix
    FLEAVE
.unary:
    NEXT
    mov edi, E_UNARY
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    call mk_expr
    mov r13, rax
    mov eax, [r12 + Token.kind]
    mov [r13 + Expr.op], eax
    jmp .operand
.try:
    NEXT
    mov edi, E_TRY
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    call mk_expr
    mov r13, rax
.operand:
    mov rdi, rbx
    call parse_unary
    mov [r13 + Expr.a], rax
    mov rdi, rbx
    mov rsi, r13
    mov edx, r14d
    call spanned
    FLEAVE

; Expr *parse_bin(Parser *p, int level)
;   The left-associative operators of bin_levels[level] and tighter.
;   rbx = p, r12d = level, r13 = left operand, r14d = operator, r15 = loc (file, line);
;   [rsp] = loc col, [rsp+4] = first (the first token of the expression)
parse_bin:
    FENTER 8
    mov rbx, rdi
    mov r12d, esi
    cmp r12d, 6
    jne .level
    call parse_unary
    FLEAVE
.level:
    mov eax, [rbx + P.pos]
    mov [rsp + 4], eax
    lea esi, [r12 + 1]
    call parse_bin
    mov r13, rax
.loop:
    CURKIND
    mov r14d, eax
    movsxd rax, r12d
    imul rax, rax, 20               ; a row: five 4-byte tokens
    lea rcx, [bin_levels + rax]
    xor edx, edx
.scan:
    cmp edx, 5
    jge .done
    mov eax, [rcx + rdx*4]
    test eax, eax
    jz .done
    cmp eax, r14d
    je .hit
    inc edx
    jmp .scan
.hit:
    LOC_HERE
    mov r15, rsi
    mov [rsp], edx
    NEXT
    mov rdi, rbx
    lea esi, [r12 + 1]
    call parse_bin
    mov edi, r14d
    mov rsi, r13
    mov rdx, rax
    mov rcx, r15
    mov r8d, [rsp]
    call mk_binary
    mov rdi, rbx
    mov rsi, rax
    mov edx, [rsp + 4]
    call spanned
    mov r13, rax
    jmp .loop
.done:
    mov rax, r13
    FLEAVE

; Expr *parse_range(Parser *p)
;   rbx = p, r12 = the left side, r13 = the E_RANGE node, r14d = first (the first
;   token). `a..b`, or `a..` before `]`.
parse_range:
    FENTER 0
    mov rbx, rdi
    mov r14d, [rbx + P.pos]
    xor esi, esi
    call parse_bin
    mov r12, rax
    AT T_DOTDOT
    jne .plain
    LOC_HERE
    NEXT
    mov edi, E_RANGE
    call mk_expr
    mov r13, rax
    mov [r13 + Expr.a], r12
    AT T_RBRACKET
    je .open
    mov rdi, rbx
    xor esi, esi
    call parse_bin
    mov [r13 + Expr.b], rax
.open:
    mov rdi, rbx
    mov rsi, r13
    mov edx, r14d
    call spanned
    mov r12, rax
.plain:
    mov rax, r12
    FLEAVE

; bool is_cmp_tok(Tok k)    edi = k. Leaf.
is_cmp_tok:
    mov eax, 1
    cmp edi, T_EQ
    je .yes
    cmp edi, T_NE
    je .yes
    cmp edi, T_LT
    je .yes
    cmp edi, T_LE
    je .yes
    cmp edi, T_GT
    je .yes
    cmp edi, T_GE
    je .yes
    cmp edi, K_IN
    je .yes
    xor eax, eax
.yes:
    ret

; Expr *parse_compare(Parser *p)
;   One comparison (E_BINARY) or a chain of them (E_CMPCHAIN).
;   rbx = p, r12 = the first operand, r13:r14d = loc of the first operator;
;   [rsp] Vec operands, [rsp+16] Vec ops, [rsp+32] = start (the first token)
parse_compare:
    FENTER 40
    mov rbx, rdi
    mov eax, [rbx + P.pos]
    mov [rsp + 32], eax
    call parse_range
    mov r12, rax
    CURKIND
    mov edi, eax
    call is_cmp_tok
    test eax, eax
    jnz .chain
    mov rax, r12
    FLEAVE
.chain:
    xor eax, eax
    mov [rsp + 0 + V.data], rax
    mov [rsp + 0 + V.len], rax
    mov [rsp + 16 + V.data], rax
    mov [rsp + 16 + V.len], rax
    LOC_HERE
    mov r13, rsi
    mov r14d, edx
    VPUSH rsp, r12
.next:
    CURKIND
    mov r15d, eax
    mov edi, eax
    call is_cmp_tok
    test eax, eax
    jz .done
    lea rdi, [rsp + 16]
    mov esi, r15d
    call vec_push4
    NEXT
    mov rdi, rbx
    call parse_range
    VPUSH rsp, rax
    jmp .next
.done:
    cmp dword [rsp + 16 + V.len], 1
    jne .many
    mov rax, [rsp + 16 + V.data]
    mov edi, [rax]
    mov rax, [rsp + V.data]
    mov rsi, [rax]
    mov rdx, [rax + 8]
    mov rcx, r13
    mov r8d, r14d
    call mk_binary
    jmp .span
.many:
    mov edi, E_CMPCHAIN
    mov rsi, r13
    mov edx, r14d
    call mk_expr
    mov rcx, [rsp + V.data]
    mov [rax + Expr.items], rcx
    mov ecx, [rsp + V.len]
    mov [rax + Expr.nitems], ecx
    mov rcx, [rsp + 16 + V.data]
    mov [rax + Expr.ops], rcx
.span:
    mov rdi, rbx
    mov rsi, rax
    mov edx, [rsp + 32]
    call spanned
    FLEAVE

; Expr *parse_left_assoc(Parser *p, Tok op, Expr *(*operand)(Parser *))
;   operand (op operand)*, grouped to the left: parse_and, parse_or and
;   parse_fallback of the C are this with `&&`, `||` and `??`.
;   rbx = p, r12d = op, r13 = operand, r14 = left side, r15 = loc (file, line);
;   [rsp] = loc col, [rsp+4] = first (the first token of the expression)
parse_left_assoc:
    FENTER 8
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov eax, [rbx + P.pos]
    mov [rsp + 4], eax
    call r13
    mov r14, rax
.loop:
    CURKIND
    cmp eax, r12d
    jne .done
    LOC_HERE
    mov r15, rsi
    mov [rsp], edx
    NEXT
    mov rdi, rbx
    call r13
    mov edi, r12d
    mov rsi, r14
    mov rdx, rax
    mov rcx, r15
    mov r8d, [rsp]
    call mk_binary
    mov rdi, rbx
    mov rsi, rax
    mov edx, [rsp + 4]
    call spanned
    mov r14, rax
    jmp .loop
.done:
    mov rax, r14
    FLEAVE

; Expr *parse_and(Parser *p)        comparisons joined by `&&`
parse_and:
    sub rsp, 8
    mov esi, T_ANDAND
    mov rdx, parse_compare
    call parse_left_assoc
    add rsp, 8
    ret

; Expr *parse_or(Parser *p)         `&&` expressions joined by `||`
parse_or:
    sub rsp, 8
    mov esi, T_OROR
    mov rdx, parse_and
    call parse_left_assoc
    add rsp, 8
    ret

; Expr *parse_fallback(Parser *p)   `||` expressions joined by `??`
parse_fallback:
    sub rsp, 8
    mov esi, T_QQ
    mov rdx, parse_or
    call parse_left_assoc
    add rsp, 8
    ret

; Expr *parse_expr(Parser *p)
;   rbx = p, r12 = the condition, r13 = the E_COND node, r14d = first (the first token).
;   A lambda, or `c ? a : b`, or a `??` expression.
parse_expr:
    FENTER 0
    mov rbx, rdi
    call lambda_ahead
    test eax, eax
    jz .not_lambda
    mov rdi, rbx
    call parse_lambda
    FLEAVE
.not_lambda:
    mov r14d, [rbx + P.pos]
    mov rdi, rbx
    call parse_fallback
    mov r12, rax
    AT T_QUESTION
    jne .plain
    LOC_HERE
    NEXT
    mov edi, E_COND
    call mk_expr
    mov r13, rax
    mov [r13 + Expr.a], r12
    mov rdi, rbx
    call parse_expr
    mov [r13 + Expr.b], rax
    EXPECT T_COLON, "in the `? :` expression"
    mov rdi, rbx
    call parse_expr
    mov [r13 + Expr.c], rax
    mov rdi, rbx
    mov rsi, r13
    mov edx, r14d
    call spanned
    mov r12, rax
.plain:
    mov rax, r12
    FLEAVE

; Expr *parse_head_expr(Parser *p)
;   An expression where `Name {` is not read as a struct literal (before a `{` body).
;   rbx = p, r12b = saved no_struct_lit
parse_head_expr:
    FENTER 0
    mov rbx, rdi
    mov r12b, [rbx + P.no_struct_lit]
    mov byte [rbx + P.no_struct_lit], 1
    call parse_expr
    mov [rbx + P.no_struct_lit], r12b
    FLEAVE

; ======================================================================== statements

; bool is_assign_op(Tok k)      edi = k. Leaf. `=` and the compound assignments.
is_assign_op:
    xor eax, eax
    cmp edi, T_ASSIGN
    jl .no
    cmp edi, T_SHREQ
    jg .no
    mov eax, 1
.no:
    ret

; bool is_target(Expr *e)       rdi = e. Leaf. Something that can be assigned to.
is_target:
    mov ecx, [rdi + Expr.kind]
    mov eax, 1
    cmp ecx, E_IDENT
    je .yes
    cmp ecx, E_FIELD
    je .yes
    cmp ecx, E_INDEX
    je .yes
    cmp ecx, E_TUPLE_FIELD
    je .yes
    xor eax, eax
.yes:
    ret

; Stmt *parse_vardecl(Parser *p, bool need_semi)
;   `var x = e`, `var (a, b) = e`, `fixed x = e`, `fixed pattern = e`, `T x = e`, `T x`.
;   rbx = p, r12d = need_semi, r13:r14d = loc of the start, r15 = the S_VARDECL node
parse_vardecl:
    FENTER 0
    mov rbx, rdi
    movzx r12d, sil
    LOC_HERE
    mov r13, rsi
    mov r14d, edx
    mov edi, S_VARDECL
    call mk_stmt
    mov r15, rax
    ACCEPT K_VAR
    jz .not_var
    mov byte [r15 + Stmt.is_var], 1
    AT T_IDENT
    jne .var_pattern
    PEEKKIND 1
    cmp eax, T_ASSIGN
    jne .var_no_value
    call .take_name
    jmp .var_value
.var_no_value:
    cmp eax, T_SEMI
    jne .var_pattern
    CUR rbx
    mov r8, [rax + Token.text]
    mov rsi, r13
    mov edx, r14d
    PERR "`var` works out the type from a value, so `%s` needs one; or write the type instead of `var`"
.var_pattern:
    mov rdi, rbx
    call parse_pattern
    mov [r15 + Stmt.pat], rax
.var_value:
    EXPECT T_ASSIGN, "in the declaration"
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.init], rax
    jmp .semi
.not_var:
    ACCEPT K_FIXED
    jz .typed
    mov byte [r15 + Stmt.is_fixed], 1
    AT T_IDENT
    jne .typed
    PEEKKIND 1
    cmp eax, T_ASSIGN
    jne .typed
    ; fixed x = e
    mov byte [r15 + Stmt.is_var], 1
    call .take_name
    jmp .var_value
.typed:
    mov rdi, rbx
    call try_decl_start
    test rax, rax
    jz .no_type
    ; T x [= e]
    mov [r15 + Stmt.texpr], rax
    call .take_name
    ACCEPT T_ASSIGN
    jz .semi
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.init], rax
    jmp .semi
.no_type:
    cmp byte [r15 + Stmt.is_fixed], 0
    je .bad
    ; fixed pattern = e
    mov byte [r15 + Stmt.is_var], 1
    jmp .var_pattern
.bad:
    mov rsi, r13
    mov edx, r14d
    PERR "expected a declaration"
.semi:
    test r12d, r12d
    jz .done
    EXPECT T_SEMI, "after the declaration"
.done:
    mov rax, r15
    FLEAVE

; (local subroutine of parse_vardecl: s->name and s->loc from the current token,
;  then step over it; called with one return address on the aligned stack, makes
;  no calls)
.take_name:
    CUR rbx
    mov rcx, [rax + Token.text]
    mov [r15 + Stmt.name], rcx
    mov rcx, [rax + Token.loc]
    mov [r15 + Stmt.loc], rcx
    mov ecx, [rax + Token.loc + 8]
    mov [r15 + Stmt.loc + 8], ecx
    NEXT
    ret

; Stmt *parse_simple(Parser *p, bool need_semi)
;   A declaration, an assignment, `x++`, or an expression used as a statement.
;   rbx = p, r12d = need_semi, r13:r14d = loc of the start, r15 = e, then the statement
%define SM_T     0        ; Vec targets
%define SM_V     16       ; Vec values
%define SM_I     32       ; int i
%define SM_SAVE  36       ; int save
%define SM_SLOG  40       ; int slog
parse_simple:
    FENTER 48
    mov rbx, rdi
    movzx r12d, sil
    LOC_HERE
    mov r13, rsi
    mov r14d, edx
    AT K_VAR
    je .decl
    cmp dword [rax + Token.kind], K_FIXED
    je .decl
    mov eax, [rbx + P.pos]
    mov [rsp + SM_SAVE], eax
    mov eax, [rbx + P.splits + V.len]
    mov [rsp + SM_SLOG], eax
    mov rdi, rbx
    call try_decl_start
    mov r15, rax
    mov rdi, rbx
    mov esi, [rsp + SM_SAVE]
    mov edx, [rsp + SM_SLOG]
    call rewind_to
    test r15, r15
    jz .not_decl
.decl:
    mov rdi, rbx
    mov esi, r12d
    call parse_vardecl
    FLEAVE
.not_decl:
    mov rdi, rbx
    call parse_expr
    mov r15, rax
    ; `word name = ...;` on one line: the word was meant as a type
    cmp dword [r15 + Expr.kind], E_IDENT
    jne .not_type_word
    AT T_IDENT
    jne .not_type_word
    mov ecx, [rax + Token.loc + 4]
    cmp ecx, [r15 + Expr.loc + 4]
    jne .not_type_word
    PEEKKIND 1
    cmp eax, T_ASSIGN
    je .type_word
    cmp eax, T_SEMI
    jne .not_type_word
.type_word:
    mov rsi, [r15 + Expr.loc]
    mov edx, [r15 + Expr.loc + 8]
    mov r8, [r15 + Expr.name]
    PERR "`%s` is not a type"
.not_type_word:
    CURKIND
    cmp eax, T_COMMA
    je .assign
    mov edi, eax
    call is_assign_op
    test eax, eax
    jnz .assign
    CURKIND
    cmp eax, T_INC
    je .incdec
    cmp eax, T_DEC
    je .incdec
    mov edi, S_EXPR
    mov rsi, r13
    mov edx, r14d
    call mk_stmt
    mov [rax + Stmt.expr], r15
    mov r15, rax
    jmp .semi

.assign:
    ; targets = values
    xor eax, eax
    mov [rsp + SM_T + V.data], rax
    mov [rsp + SM_T + V.len], rax
    mov [rsp + SM_V + V.data], rax
    mov [rsp + SM_V + V.len], rax
    VPUSH rsp + SM_T, r15
.more_targets:
    ACCEPT T_COMMA
    jz .targets_done
    mov rdi, rbx
    call parse_expr
    VPUSH rsp + SM_T, rax
    jmp .more_targets
.targets_done:
    CURKIND
    mov edi, eax
    call is_assign_op
    test eax, eax
    jnz .have_op
    PERR_HERE "expected `=` after the list of targets"
.have_op:
    LOC_HERE
    mov edi, S_ASSIGN
    call mk_stmt
    mov r15, rax
    CURKIND
    mov [r15 + Stmt.op], eax
    NEXT
.more_values:
    mov rdi, rbx
    call parse_expr
    VPUSH rsp + SM_V, rax
    ACCEPT T_COMMA
    jnz .more_values
    mov dword [rsp + SM_I], 0
.check_target:
    mov eax, [rsp + SM_I]
    cmp eax, [rsp + SM_T + V.len]
    jge .targets_ok
    mov rcx, [rsp + SM_T + V.data]
    mov rdi, [rcx + rax*8]
    call is_target
    test eax, eax
    jnz .next_target
    mov eax, [rsp + SM_I]
    mov rcx, [rsp + SM_T + V.data]
    mov rax, [rcx + rax*8]
    mov rsi, [rax + Expr.loc]
    mov edx, [rax + Expr.loc + 8]
    PERR "this cannot be assigned to"
.next_target:
    inc dword [rsp + SM_I]
    jmp .check_target
.targets_ok:
    mov eax, [rsp + SM_T + V.len]
    cmp eax, [rsp + SM_V + V.len]
    je .counts_ok
    movsxd r8, dword [rsp + SM_T + V.len]
    mov r9, empty_str
    cmp r8d, 1
    je .one_target
    mov r9, s_plural
.one_target:
    movsxd r10, dword [rsp + SM_V + V.len]
    mov r11, empty_str
    cmp r10d, 1
    je .one_value
    mov r11, s_plural
.one_value:
    mov rsi, [r15 + Stmt.loc]
    mov edx, [r15 + Stmt.loc + 8]
    PERR "%d target%s on the left but %d value%s on the right"
.counts_ok:
    cmp dword [rsp + SM_T + V.len], 1
    jle .store_assign
    cmp dword [r15 + Stmt.op], T_ASSIGN
    je .store_assign
    mov rsi, [r15 + Stmt.loc]
    mov edx, [r15 + Stmt.loc + 8]
    PERR "only `=` can assign several targets at once"
.store_assign:
    mov rax, [rsp + SM_T + V.data]
    mov [r15 + Stmt.targets], rax
    mov eax, [rsp + SM_T + V.len]
    mov [r15 + Stmt.ntargets], eax
    mov rax, [rsp + SM_V + V.data]
    mov [r15 + Stmt.values], rax
    mov eax, [rsp + SM_V + V.len]
    mov [r15 + Stmt.nvalues], eax
    jmp .semi

.incdec:
    ; x++ or x--
    mov rdi, r15
    call is_target
    test eax, eax
    jnz .incdec_ok
    CURKIND
    mov edi, eax
    call tok_name
    mov r8, rax
    mov rsi, [r15 + Expr.loc]
    mov edx, [r15 + Expr.loc + 8]
    PERR "this cannot be changed with `%s`"
.incdec_ok:
    LOC_HERE
    mov edi, S_INCDEC
    call mk_stmt
    mov r13, rax                    ; the statement (loc of the start no longer needed)
    CURKIND
    mov [r13 + Stmt.op], eax
    NEXT
    mov edi, 8
    call xalloc
    mov [r13 + Stmt.targets], rax
    mov [rax], r15
    mov dword [r13 + Stmt.ntargets], 1
    mov r15, r13
.semi:
    test r12d, r12d
    jz .done
    EXPECT T_SEMI, "at the end of the statement"
.done:
    mov rax, r15
    FLEAVE

; void parse_loop_clauses(Parser *p, Stmt *s)
;   `invariant e` and `decreases e` between a loop's head and its body.
;   rbx = p, r12 = s, r13:r14d = loc of `decreases`; [rsp] = Vec invariants
parse_loop_clauses:
    FENTER V_size
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rsp + V.data], rax
    mov [rsp + V.len], rax
.clause:
    ACCEPT K_INVARIANT
    jz .not_invariant
    mov rdi, rbx
    call parse_head_expr
    VPUSH rsp, rax
    jmp .clause
.not_invariant:
    AT K_DECREASES
    jne .done
    mov r13, [rax + Token.loc]
    mov r14d, [rax + Token.loc + 8]
    NEXT
    cmp qword [r12 + Stmt.decreases], 0
    je .first
    mov rsi, r13
    mov edx, r14d
    PERR "a loop can have only one `decreases`"
.first:
    mov rdi, rbx
    call parse_head_expr
    mov [r12 + Stmt.decreases], rax
    jmp .clause
.done:
    mov rax, [rsp + V.data]
    mov [r12 + Stmt.invariants], rax
    mov eax, [rsp + V.len]
    mov [r12 + Stmt.ninvariants], eax
    FLEAVE

; void arm_item(Parser *p, void *arg)
;   One arm, `| pattern | pattern if (guard) => statement`, appended to the Vec of
;   Arm that arg points to.
;   rbx = p, r12 = arms
%define AR_PATS  0        ; Vec of Pat *
%define AR_A     16       ; Arm a (48 bytes)
arm_item:
    FENTER 64
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rsp + AR_A + Arm.pats], rax
    mov [rsp + AR_A + Arm.npats], rax
    mov [rsp + AR_A + Arm.guard], rax
    mov [rsp + AR_A + Arm.body], rax
    mov [rsp + AR_A + Arm.loc], rax
    mov [rsp + AR_A + Arm.loc + 8], rax
    LOC_HERE
    mov [rsp + AR_A + Arm.loc], rsi
    mov [rsp + AR_A + Arm.loc + 8], edx
    xor eax, eax
    mov [rsp + AR_PATS + V.data], rax
    mov [rsp + AR_PATS + V.len], rax
.pattern:
    ACCEPT T_PIPE
    jz .patterns_done
    mov rdi, rbx
    call parse_pattern
    VPUSH rsp + AR_PATS, rax
    jmp .pattern
.patterns_done:
    mov rax, [rsp + AR_PATS + V.data]
    mov [rsp + AR_A + Arm.pats], rax
    mov eax, [rsp + AR_PATS + V.len]
    mov [rsp + AR_A + Arm.npats], eax
    ACCEPT K_IF
    jz .no_guard
    EXPECT T_LPAREN, "after `if` in the arm"
    mov rdi, rbx
    call parse_expr
    mov [rsp + AR_A + Arm.guard], rax
    EXPECT T_RPAREN, "to close the arm's condition"
.no_guard:
    EXPECT T_ARROW, "after the pattern"
    mov rdi, rbx
    call parse_stmt
    mov [rsp + AR_A + Arm.body], rax
    cmp dword [rax + Stmt.kind], S_VARDECL
    jne .push
    mov rsi, [rax + Stmt.loc]
    mov edx, [rax + Stmt.loc + 8]
    PERR "a declaration cannot be the whole arm; put it in `{ }`"
.push:
    mov rdi, r12
    lea rsi, [rsp + AR_A]
    mov edx, Arm_size
    call vec_push_n
    FLEAVE

; Arm *parse_arms(Parser *p, int *n)
;   The arms of a case, each read by arm_item under guarded.
;   rbx = p, r12 = n; [rsp] = Vec of Arm
parse_arms:
    FENTER V_size
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rsp + V.data], rax
    mov [rsp + V.len], rax
.arm:
    AT T_PIPE
    jne .done
    mov rdi, rbx
    xor esi, esi
    mov rdx, arm_item
    mov rcx, rsp
    call guarded
    jmp .arm
.done:
    mov eax, [rsp + V.len]
    mov [r12], eax
    mov rax, [rsp + V.data]
    FLEAVE

; void misplaced_decl(Parser *p)
;   rbx = p, r12 = f (the function whose body is being read), r13d = save (the
;   position), r14d = slog (split log length), r15 = name (the token with the name
;   of what is declared, or NULL); [rsp] = is_type.
; A function or a type where a statement should be. If it is indented further than
; the function it is in, it was meant to be there, which cannot be. Otherwise the
; `}` of what is before it is missing: the parser says so and goes on from here with
; the members of the type or the declarations of the file (a jump with the value 2
; to p->member_rec or p->top_rec), so that the rest is read as what it is.
%define MD_ISTYPE  0        ; bool is_type
misplaced_decl:
    FENTER 8
    mov rbx, rdi
    mov r12, [rbx + P.cur_fn]
    cmp dword [rbx + P.spec], 0
    jg .return
    test r12, r12
    jz .return
    cmp qword [rbx + P.top_rec], 0
    je .return
    mov r13d, [rbx + P.pos]
    mov r14d, [rbx + P.splits + V.len]
    xor r15d, r15d
    mov byte [rsp + MD_ISTYPE], 0
.modifier:
    CURKIND
    cmp eax, K_PRIVATE
    je .skip_modifier
    cmp eax, K_STRICT
    je .skip_modifier
    cmp eax, K_OVERRIDE
    jne .modifiers_done
.skip_modifier:
    NEXT
    jmp .modifier
.modifiers_done:
    mov edi, eax
    call is_type_keyword
    test eax, eax
    jz .not_type
    PEEKN rbx, 1
    cmp dword [rax + Token.kind], T_TYPENAME
    jne .not_type
    mov byte [rsp + MD_ISTYPE], 1
    mov r15, rax
    jmp .looked
.not_type:
    CURKIND
    cmp eax, T_TYPENAME
    je .maybe_function
    mov edi, eax
    call is_basic_type_tok
    test eax, eax
    jz .looked
.maybe_function:
    mov rdi, rbx
    call try_type
    test rax, rax
    jz .looked
    AT T_IDENT
    jne .looked
    PEEKKIND 1
    cmp eax, T_LPAREN
    jne .looked
    ; `type name (...)` and then a body or a contract: a function.
    ; ecx = i, edx = depth, rsi = &toks[i], edi = ntoks
    mov ecx, [rbx + P.pos]
    inc ecx
    xor edx, edx
    mov edi, [rbx + P.ntoks]
    movsxd rsi, ecx
    imul rsi, rsi, Token_size
    add rsi, [rbx + P.toks]
.paren_loop:
    cmp ecx, edi
    jge .paren_done
    mov eax, [rsi + Token.kind]
    cmp eax, T_LPAREN
    jne .paren_not_open
    inc edx
    jmp .paren_next
.paren_not_open:
    cmp eax, T_RPAREN
    jne .paren_not_close
    dec edx
    jz .paren_done
    jmp .paren_next
.paren_not_close:
    cmp eax, T_SEMI
    je .paren_done
    cmp eax, T_LBRACE
    je .paren_done
    cmp eax, T_RBRACE
    je .paren_done
    cmp eax, T_EOF
    je .paren_done
.paren_next:
    inc ecx
    add rsi, Token_size
    jmp .paren_loop
.paren_done:
    ; after = the token after the `)`, if there is one
    inc ecx
    cmp ecx, edi
    jge .looked
    cmp dword [rsi + Token.kind], T_RPAREN
    jne .looked
    mov eax, [rsi + Token_size + Token.kind]
    cmp eax, T_LBRACE
    je .is_function
    cmp eax, K_REQUIRES
    je .is_function
    cmp eax, K_ENSURES
    je .is_function
    cmp eax, K_DECREASES
    jne .looked
.is_function:
    CUR rbx
    mov r15, rax
.looked:
    mov rdi, rbx
    mov esi, r13d
    mov edx, r14d
    call rewind_to
    test r15, r15
    jz .return
    ; r8 = what, r9 = name->text, r10 = in, r11 = rax = f->name
    mov r8, s_type
    cmp byte [rsp + MD_ISTYPE], 0
    jne .have_what
    mov r8, s_method
    cmp qword [r12 + FuncDecl.owner], 0
    jne .have_what
    mov r8, s_function
.have_what:
    mov r10, s_ctor_of
    cmp byte [r12 + FuncDecl.is_ctor], 0
    jne .have_in
    mov r10, s_method
    cmp qword [r12 + FuncDecl.owner], 0
    jne .have_in
    mov r10, s_function
.have_in:
    mov r9, [r15 + Token.text]
    mov r11, [r12 + FuncDecl.name]
    mov rsi, [r15 + Token.loc]
    mov edx, [r15 + Token.loc + 8]
    CUR rbx
    mov eax, [rax + Token.loc + Loc.col]
    movsxd rcx, dword [rbx + P.item_start]
    imul rcx, rcx, Token_size
    add rcx, [rbx + P.toks]
    cmp eax, [rcx + Token.loc + Loc.col]
    jle .not_inside
    mov rax, r11
    STRLIT rcx, {"the %s `%s` is declared inside the %s `%s`", 10, "help: declare it outside `%s`: a function cannot hold a type or another function"}
    mov rdi, rbx
    call perr
.not_inside:
    mov rax, r11
    STRLIT rcx, {"the %s `%s` starts inside the %s `%s`", 10, "help: a `}` is missing above this line: `%s` is not closed yet"}
    mov rdi, rbx
    call psoft
    mov rdi, [r12 + FuncDecl.loc]
    mov esi, [r12 + FuncDecl.loc + 8]
    mov rdx, s_starts_here
    mov rcx, [r12 + FuncDecl.name]
    xor eax, eax
    call note_at
    mov [rbx + P.resume], r13d
    mov rdi, [rbx + P.top_rec]
    cmp byte [rsp + MD_ISTYPE], 0
    jne .jump
    mov rax, [rbx + P.member_rec]
    test rax, rax
    jz .jump
    mov rdi, rax
.jump:
    mov esi, 2
    call longjmp
.return:
    FLEAVE

; void block_item(Parser *p, void *arg)
;   One statement, appended to the Vec of Stmt * that arg points to. A function or
;   a type that starts here is not a statement (misplaced_decl).
;   rbx = p, r12 = v
block_item:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    call misplaced_decl
    mov rdi, rbx
    call parse_stmt
    mov rdi, r12
    mov rsi, rax
    call vec_push8
    add rsp, 8
    pop r12
    pop rbx
    ret

; bool at_stmt(Parser *p)
;   rdi = p. Leaf. Whether a statement starts here that cannot be a declaration of
;   the file or a member of a type.
;   esi = k (the kind of the current token), edx = n (the kind of the one after it);
;   in the loop edx = i, r8d = depth, r9 = &toks[i], esi = ntoks - 1
at_stmt:
    CUR rdi
    mov esi, [rax + Token.kind]
    PEEKN rdi, 1
    mov edx, [rax + Token.kind]
    cmp esi, K_IF
    je .yes
    cmp esi, K_ELSE
    je .yes
    cmp esi, K_WHILE
    je .yes
    cmp esi, K_FOR
    je .yes
    cmp esi, K_RETURN
    je .yes
    cmp esi, K_CASE
    je .yes
    cmp esi, K_BREAK
    je .yes
    cmp esi, K_CONTINUE
    je .yes
    cmp esi, K_PARALLEL
    je .yes
    cmp esi, K_ASSERT
    je .yes
    cmp esi, K_CHECK
    je .yes
    cmp esi, K_YIELD
    je .yes
    cmp esi, K_LOCK
    je .yes
    cmp esi, K_TAIL
    je .yes
    cmp esi, K_THIS
    jne .not_this
    cmp edx, T_DOT
    je .yes
.not_this:
    cmp esi, T_IDENT
    jne .no
    cmp edx, T_DOT
    jne .not_dot
    ; `module.Type name` starts a declaration
    PEEKN rdi, 2
    cmp dword [rax + Token.kind], T_TYPENAME
    jne .yes
    jmp .no
.not_dot:
    cmp edx, T_ASSIGN               ; is_assign_op(n)
    jl .not_assign
    cmp edx, T_SHREQ
    jle .yes
.not_assign:
    cmp edx, T_LBRACKET
    je .yes
    cmp edx, T_INC
    je .yes
    cmp edx, T_DEC
    je .yes
    cmp edx, T_LPAREN
    jne .no
    ; `name(...)` is a call, unless a body follows: then it is a function without its type
    mov edx, [rdi + P.pos]
    inc edx
    xor r8d, r8d
    mov esi, [rdi + P.ntoks]
    dec esi
    movsxd r9, edx
    imul r9, r9, Token_size
    add r9, [rdi + P.toks]
.paren_loop:
    cmp edx, esi
    jge .yes
    mov eax, [r9 + Token.kind]
    cmp eax, T_LPAREN
    jne .paren_not_open
    inc r8d
    jmp .paren_next
.paren_not_open:
    cmp eax, T_RPAREN
    jne .paren_next
    dec r8d
    jz .paren_done
.paren_next:
    inc edx
    add r9, Token_size
    jmp .paren_loop
.paren_done:
    cmp dword [r9 + Token_size + Token.kind], T_LBRACE
    je .no
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; void stray_stmts(Parser *p, bool after)
;   rbx = p, r12d = after, r13d = save, r14d = slog, r15 = the type try_decl_start
;   found, if any; [rsp] = Vec of Stmt * (the statements are read and dropped).
; Statements where a declaration or a member should be. Says so once and reads them
; as statements. With a function before them (`after`), that function has one `}`
; too many, so the `}` they end at is the one that was meant to close it: reading
; goes on after it.
stray_stmts:
    FENTER V_size
    mov rbx, rdi
    movzx r12d, sil
    LOC_HERE
    STRLIT rcx, {"a statement must be inside a function", 10, "help: if this belongs to the function above it, that function has one `}` too many"}
    test r12d, r12d
    jnz .say
    STRLIT rcx, {"a statement must be inside a function", 10, "help: a program starts in `main`: write `void main() { ... }` and put the statements in it"}
.say:
    mov rdi, rbx
    call psoft
    xor eax, eax
    mov [rsp + V.data], rax
    mov [rsp + V.len], rax
.stmt:
    mov rdi, rbx
    call at_stmt
    test eax, eax
    jnz .local
    CURKIND
    cmp eax, K_VAR
    je .local
    cmp eax, K_FIXED
    je .local
    cmp eax, T_LBRACE
    je .local
    mov r13d, [rbx + P.pos]
    mov r14d, [rbx + P.splits + V.len]
    mov rdi, rbx
    call try_decl_start
    mov r15, rax
    mov rdi, rbx
    mov esi, r13d
    mov edx, r14d
    call rewind_to
    test r15, r15
    jz .done
.local:
    mov rdi, rbx
    xor esi, esi
    mov rdx, block_item
    mov rcx, rsp
    call guarded
    jmp .stmt
.done:
    test r12d, r12d
    jz .return
    ACCEPT T_RBRACE
.return:
    FLEAVE

; Stmt *parse_block(Parser *p)
;   `{ statements }`, each statement read by block_item under guarded.
;   rbx = p, r12:r13d = loc of `{`, r14 = the S_BLOCK node; [rsp] = Vec of statements
parse_block:
    FENTER V_size
    mov rbx, rdi
    LOC_HERE
    mov r12, rsi
    mov r13d, edx
    EXPECT T_LBRACE, "to start the block"
    mov edi, S_BLOCK
    mov rsi, r12
    mov edx, r13d
    call mk_stmt
    mov r14, rax
    xor eax, eax
    mov [rsp + V.data], rax
    mov [rsp + V.len], rax
.stmt:
    AT T_RBRACE
    je .end
    cmp dword [rax + Token.kind], T_EOF
    jne .not_eof
    mov rsi, r12
    mov edx, r13d
    PERR "this `{` is never closed"
.not_eof:
    mov rdi, rbx
    xor esi, esi
    mov rdx, block_item
    mov rcx, rsp
    call guarded
    jmp .stmt
.end:
    LOC_HERE
    mov [r14 + Stmt.end_loc], rsi
    mov [r14 + Stmt.end_loc + 8], edx
    NEXT
    mov rax, [rsp + V.data]
    mov [r14 + Stmt.stmts], rax
    mov eax, [rsp + V.len]
    mov [r14 + Stmt.nstmts], eax
    mov rax, r14
    FLEAVE

; Stmt *parse_stmt(Parser *p)
;   rbx = p, r12 = t (first token), r13:r14d = its loc, r15 = the statement
%define ST_RV    0        ; Vec of ReduceVar
%define ST_R     16       ; ReduceVar r (24 bytes)
%define ST_PAR   40       ; bool is_parallel
%define ST_REF   41       ; bool is_ref
parse_stmt:
    FENTER 48
    mov rbx, rdi
    CUR rbx
    mov r12, rax
    mov r13, [r12 + Token.loc]
    mov r14d, [r12 + Token.loc + 8]
    mov eax, [r12 + Token.kind]
    cmp eax, T_LBRACE
    je .block
    cmp eax, T_SEMI
    je .empty
    cmp eax, K_IF
    je .if
    cmp eax, K_WHILE
    je .while
    cmp eax, K_PARALLEL
    je .parallel
    cmp eax, K_FOR
    je .for
    cmp eax, K_CASE
    je .case
    cmp eax, K_TAIL
    je .return
    cmp eax, K_RETURN
    je .return
    cmp eax, K_BREAK
    je .break
    cmp eax, K_CONTINUE
    je .continue
    cmp eax, K_ASSERT
    je .assert
    cmp eax, K_CHECK
    je .assert
    cmp eax, K_YIELD
    je .yield
    cmp eax, K_LOCK
    je .lock
    cmp eax, K_ELSE
    je .else
.simple:
    mov rdi, rbx
    mov esi, 1
    call parse_simple
    FLEAVE

.block:
    mov rdi, rbx
    call parse_block
    FLEAVE
.empty:
    mov rsi, r13
    mov edx, r14d
    PERR "an empty statement; remove the extra `;`"
.else:
    mov rsi, r13
    mov edx, r14d
    PERR "`else` without a matching `if`"

.if:
    NEXT
    mov edi, S_IF
    call .new
    EXPECT T_LPAREN, "after `if`"
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.cond], rax
    EXPECT T_RPAREN, "to close the condition"
    AT T_LBRACE
    je .then
    PERR_HERE "the body of `if` must be in `{ }`"
.then:
    mov rdi, rbx
    call parse_block
    mov [r15 + Stmt.then_s], rax
    ACCEPT K_ELSE
    jz .ret_s
    AT K_IF
    jne .else_block
    mov rdi, rbx
    call parse_stmt
    mov [r15 + Stmt.else_s], rax
    jmp .ret_s
.else_block:
    AT T_LBRACE
    je .else_body
    PERR_HERE "the body of `else` must be in `{ }`"
.else_body:
    mov rdi, rbx
    call parse_block
    mov [r15 + Stmt.else_s], rax
    jmp .ret_s

.while:
    NEXT
    mov edi, S_WHILE
    call .new
    EXPECT T_LPAREN, "after `while`"
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.cond], rax
    EXPECT T_RPAREN, "to close the condition"
    mov rdi, rbx
    mov rsi, r15
    call parse_loop_clauses
    AT T_LBRACE
    je .while_body
    PERR_HERE "the body of `while` must be in `{ }`"
.while_body:
    mov rdi, rbx
    call parse_block
    mov [r15 + Stmt.body], rax
    jmp .ret_s

.parallel:
    PEEKKIND 1
    cmp eax, T_LBRACE
    jne .not_par_block
    ; parallel { ... }
    NEXT
    mov edi, S_PARALLEL
    call .new
    mov rdi, rbx
    call parse_block
    mov [r15 + Stmt.body], rax
    jmp .ret_s
.not_par_block:
    cmp eax, K_FOR
    je .par_for
    cmp eax, T_LBRACKET
    je .simple
    mov rsi, r13
    mov edx, r14d
    PERR "`parallel` must be followed by `for`, a block in `{ }`, or a list comprehension"
.par_for:
    NEXT
    ; and on with `for`
.for:
    cmp dword [r12 + Token.kind], K_PARALLEL
    sete byte [rsp + ST_PAR]
    NEXT
    ACCEPT K_REF
    mov [rsp + ST_REF], al
    test eax, eax
    jnz .forvars
    AT T_LPAREN
    jne .forvars
    mov rdi, rbx
    call try_pattern_in
    test rax, rax
    jnz .for_pattern
    ; C's classic form: for (init; cond; step)
    cmp byte [rsp + ST_PAR], 0
    je .forc
    mov rsi, r13
    mov edx, r14d
    PERR "`parallel for` needs the `for x in xs` form"
.forc:
    NEXT
    mov edi, S_FORC
    call .new
    AT T_SEMI
    je .forc_init_done
    mov rdi, rbx
    xor esi, esi
    call parse_simple
    mov [r15 + Stmt.init_s], rax
.forc_init_done:
    EXPECT T_SEMI, "after the first part of `for`"
    AT T_SEMI
    je .forc_cond_done
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.cond], rax
.forc_cond_done:
    EXPECT T_SEMI, "after the condition of `for`"
    AT T_RPAREN
    je .forc_step_done
    mov rdi, rbx
    xor esi, esi
    call parse_simple
    mov [r15 + Stmt.step_s], rax
.forc_step_done:
    EXPECT T_RPAREN, "to close `for (...)`"
    jmp .for_body
.for_pattern:
    ; for (pattern) in ...
    mov r12, rax                    ; the pattern (t is no longer needed)
    mov edi, S_FORIN
    call .new
    mov [r15 + Stmt.fv + ForVars.pat], r12
    mov rax, [r12 + Pat.loc]
    mov [r15 + Stmt.fv + ForVars.loc], rax
    mov eax, [r12 + Pat.loc + 8]
    mov [r15 + Stmt.fv + ForVars.loc + 8], eax
    jmp .for_in
.forvars:
    mov edi, S_FORIN
    call .new
    lea rdi, [r15 + Stmt.fv]
    mov rsi, rbx
    call parse_forvars
.for_in:
    mov al, [rsp + ST_REF]
    mov [r15 + Stmt.is_ref], al
    EXPECT K_IN, "in the `for` loop"
    mov rdi, rbx
    call parse_head_expr
    mov [r15 + Stmt.iter], rax
    mov al, [rsp + ST_PAR]
    mov [r15 + Stmt.is_parallel], al
    AT K_REDUCE
    jne .for_body
    ; reduce (name: op, ...)
    cmp byte [rsp + ST_PAR], 0
    jne .reduce
    PERR_HERE "`reduce` belongs to `parallel for`"
.reduce:
    NEXT
    EXPECT T_LPAREN, "after `reduce`"
    xor eax, eax
    mov [rsp + ST_RV + V.data], rax
    mov [rsp + ST_RV + V.len], rax
.reduce_var:
    xor eax, eax
    mov [rsp + ST_R + ReduceVar.name], rax
    mov [rsp + ST_R + ReduceVar.op], rax
    mov [rsp + ST_R + ReduceVar.loc + 4], rax
    LOC_HERE
    mov [rsp + ST_R + ReduceVar.loc], rsi
    mov [rsp + ST_R + ReduceVar.loc + 8], edx
    EXPECT T_IDENT, "as the variable to combine"
    mov rax, [rax + Token.text]
    mov [rsp + ST_R + ReduceVar.name], rax
    EXPECT T_COLON, "after the variable's name"
    CUR rbx
    mov r12, rax                    ; o
    mov eax, [r12 + Token.kind]
    cmp eax, T_PLUS
    je .reduce_op
    cmp eax, T_STAR
    je .reduce_op
    cmp eax, T_ANDAND
    je .reduce_op
    cmp eax, T_OROR
    je .reduce_op
    cmp eax, T_IDENT
    jne .reduce_bad
    mov rdi, [r12 + Token.text]
    STRLIT rsi, "min"
    call strcmp
    mov ecx, RD_MIN
    test eax, eax
    jz .reduce_named
    mov rdi, [r12 + Token.text]
    STRLIT rsi, "max"
    call strcmp
    mov ecx, RD_MAX
    test eax, eax
    jz .reduce_named
.reduce_bad:
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    PERR "`reduce` can combine with `+`, `*`, `min`, `max`, `&&` or `||`"
.reduce_named:
    mov eax, ecx
.reduce_op:
    mov [rsp + ST_R + ReduceVar.op], eax
    NEXT
    lea rdi, [rsp + ST_RV]
    lea rsi, [rsp + ST_R]
    mov edx, ReduceVar_size
    call vec_push_n
    ACCEPT T_COMMA
    jnz .reduce_var
    EXPECT T_RPAREN, "to close `reduce (...)`"
    mov rax, [rsp + ST_RV + V.data]
    mov [r15 + Stmt.reduces], rax
    mov eax, [rsp + ST_RV + V.len]
    mov [r15 + Stmt.nreduces], eax
.for_body:
    mov rdi, rbx
    mov rsi, r15
    call parse_loop_clauses
    AT T_LBRACE
    je .for_block
    PERR_HERE "the body of `for` must be in `{ }`"
.for_block:
    mov rdi, rbx
    call parse_block
    mov [r15 + Stmt.body], rax
    jmp .ret_s

.case:
    NEXT
    mov edi, S_CASE
    call .new
    EXPECT T_LPAREN, "after `case`"
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.scrut], rax
    EXPECT T_RPAREN, "to close `case (...)`"
    EXPECT T_LBRACE, "to start the arms"
    AT T_PIPE
    je .arms
    PERR_HERE "each arm of a `case` starts with `|`"
.arms:
    mov rdi, rbx
    lea rsi, [r15 + Stmt.narms]
    call parse_arms
    mov [r15 + Stmt.arms], rax
    EXPECT T_RBRACE, "to close the `case`"
    jmp .ret_s

.return:
    mov edi, S_RETURN
    call .new
    ACCEPT K_TAIL
    jz .return_kw
    mov byte [r15 + Stmt.is_tail], 1
    AT K_RETURN
    je .return_kw
    PERR_HERE "expected `return` after `tail`"
.return_kw:
    NEXT
    AT T_SEMI
    je .return_semi
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.expr], rax
.return_semi:
    EXPECT T_SEMI, "after `return`"
    jmp .ret_s

.break:
    NEXT
    EXPECT T_SEMI, "after `break`"
    mov edi, S_BREAK
    call .new
    jmp .ret_s
.continue:
    NEXT
    EXPECT T_SEMI, "after `continue`"
    mov edi, S_CONTINUE
    call .new
    jmp .ret_s

.assert:
    NEXT
    mov edi, S_CHECK
    cmp dword [r12 + Token.kind], K_ASSERT
    jne .assert_kind
    mov edi, S_ASSERT
.assert_kind:
    call .new
    cmp dword [r12 + Token.kind], K_ASSERT
    jne .check_paren
    EXPECT T_LPAREN, "after `assert`"
    jmp .assert_cond
.check_paren:
    EXPECT T_LPAREN, "after `check`"
.assert_cond:
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.cond], rax
    EXPECT T_RPAREN, "to close the condition"
    cmp dword [r12 + Token.kind], K_CHECK
    jne .assert_semi
    ACCEPT K_ELSE
    jz .assert_semi
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.msg], rax
.assert_semi:
    EXPECT T_SEMI, "at the end of the statement"
    jmp .ret_s

.yield:
    NEXT
    mov edi, S_YIELD
    call .new
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.expr], rax
    EXPECT T_SEMI, "after `yield`"
    jmp .ret_s

.lock:
    NEXT
    mov edi, S_LOCK
    call .new
    EXPECT T_LPAREN, "after `lock`"
    mov rdi, rbx
    call parse_expr
    mov [r15 + Stmt.expr], rax
    EXPECT T_RPAREN, "to close `lock (...)`"
    EXPECT K_AS, "after `lock (...)`: write `lock (m) as name { ... }`"
    EXPECT T_IDENT, "as the name for the locked value"
    mov rax, [rax + Token.text]
    mov [r15 + Stmt.name], rax
    AT T_LBRACE
    je .lock_body
    PERR_HERE "the body of `lock` must be in `{ }`"
.lock_body:
    mov rdi, rbx
    call parse_block
    mov [r15 + Stmt.body], rax
.ret_s:
    mov rax, r15
    FLEAVE

; (local subroutine of parse_stmt: r15 = mk_stmt(edi, loc of t). Entered with
;  one return address on the aligned stack, so it realigns before calling.)
.new:
    sub rsp, 8
    mov rsi, r13
    mov edx, r14d
    call mk_stmt
    mov r15, rax
    add rsp, 8
    ret

; ======================================================================== declarations

; TParam *parse_tparams(Parser *p, int *n)
;   `<T, U: Iface, ...>` after a function or type name.
;   rbx = p, r12 = n, r13 = the token; [rsp] Vec, [rsp+16] TParam tp (32 bytes)
parse_tparams:
    FENTER 48
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rsp + V.data], rax
    mov [rsp + V.len], rax
    EXPECT T_LT, "to start the type placeholders"
.tparam:
    xor eax, eax
    mov [rsp + 16 + TParam.name], rax
    mov [rsp + 16 + TParam.constraint], rax
    mov [rsp + 16 + TParam.loc], rax
    mov [rsp + 16 + TParam.loc + 8], rax
    CUR rbx
    mov r13, rax
    cmp dword [r13 + Token.kind], T_TYPENAME
    je .name_ok
    mov rsi, [r13 + Token.loc]
    mov edx, [r13 + Token.loc + 8]
    PERR "a type placeholder must start with a capital letter"
.name_ok:
    NEXT
    mov rax, [r13 + Token.text]
    mov [rsp + 16 + TParam.name], rax
    mov rax, [r13 + Token.loc]
    mov [rsp + 16 + TParam.loc], rax
    mov eax, [r13 + Token.loc + 8]
    mov [rsp + 16 + TParam.loc + 8], eax
    ACCEPT T_COLON
    jz .push
    CUR rbx
    mov r13, rax
    cmp dword [r13 + Token.kind], T_TYPENAME
    je .constraint_ok
    mov rsi, [r13 + Token.loc]
    mov edx, [r13 + Token.loc + 8]
    PERR "expected an interface name after `:`"
.constraint_ok:
    NEXT
    mov rax, [r13 + Token.text]
    mov [rsp + 16 + TParam.constraint], rax
.push:
    lea rdi, [rsp]
    lea rsi, [rsp + 16]
    mov edx, TParam_size
    call vec_push_n
    ACCEPT T_COMMA
    jnz .tparam
    mov rdi, rbx
    call expect_gt
    mov eax, [rsp + V.len]
    mov [r12], eax
    mov rax, [rsp + V.data]
    FLEAVE

; Param *parse_params(Parser *p, int *n)
;   `(ref T name = default, ...)` of a function.
;   rbx = p, r12 = n, r13 = the name token; [rsp] Vec, [rsp+16] Param pa (40 bytes)
parse_params:
    FENTER 56
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rsp + V.data], rax
    mov [rsp + V.len], rax
    EXPECT T_LPAREN, "to start the parameters"
.param:
    AT T_RPAREN
    je .done
    xor eax, eax
    mov [rsp + 16 + Param.name], rax
    mov [rsp + 16 + Param.type], rax
    mov [rsp + 16 + Param.loc], rax
    mov [rsp + 16 + Param.loc + 8], rax
    mov [rsp + 16 + Param.def], rax
    ACCEPT K_REF
    mov [rsp + 16 + Param.is_ref], al
    mov rdi, rbx
    call parse_type
    mov [rsp + 16 + Param.type], rax
    CUR rbx
    mov r13, rax
    cmp dword [r13 + Token.kind], T_TYPENAME
    jne .name_ok
    mov r8, [r13 + Token.text]
    mov rsi, [r13 + Token.loc]
    mov edx, [r13 + Token.loc + 8]
    PERR "the parameter name `%s` must start with a lowercase letter"
.name_ok:
    EXPECT T_IDENT, "as the parameter's name"
    mov rax, [r13 + Token.text]
    mov [rsp + 16 + Param.name], rax
    mov rax, [r13 + Token.loc]
    mov [rsp + 16 + Param.loc], rax
    mov eax, [r13 + Token.loc + 8]
    mov [rsp + 16 + Param.loc + 8], eax
    ACCEPT T_ASSIGN
    jz .push
    mov rdi, rbx
    call parse_expr
    mov [rsp + 16 + Param.def], rax
.push:
    lea rdi, [rsp]
    lea rsi, [rsp + 16]
    mov edx, Param_size
    call vec_push_n
    ACCEPT T_COMMA
    jnz .param
.done:
    EXPECT T_RPAREN, "to close the parameters"
    mov eax, [rsp + V.len]
    mov [r12], eax
    mov rax, [rsp + V.data]
    FLEAVE

; void parse_contracts(Parser *p, FuncDecl *f, bool decreases_ok)
;   `requires e`, `ensures e` (and, when decreases_ok, one `decreases e`) after the
;   parameters; stored in f. (Shared by parse_func_tail and parse_foreign_block.)
;   rbx = p, r12 = f, r13d = decreases_ok, r14:r15d = loc of `decreases`
;   [rsp] Vec requires, [rsp+16] Vec ensures
parse_contracts:
    FENTER 32
    mov rbx, rdi
    mov r12, rsi
    movzx r13d, dl
    xor eax, eax
    mov [rsp + 0 + V.data], rax
    mov [rsp + 0 + V.len], rax
    mov [rsp + 16 + V.data], rax
    mov [rsp + 16 + V.len], rax
.clause:
    ACCEPT K_REQUIRES
    jz .not_requires
    mov rdi, rbx
    call parse_head_expr
    VPUSH rsp, rax
    jmp .clause
.not_requires:
    ACCEPT K_ENSURES
    jz .not_ensures
    mov rdi, rbx
    call parse_head_expr
    VPUSH rsp + 16, rax
    jmp .clause
.not_ensures:
    test r13d, r13d
    jz .done
    AT K_DECREASES
    jne .done
    mov r14, [rax + Token.loc]
    mov r15d, [rax + Token.loc + 8]
    NEXT
    cmp qword [r12 + FuncDecl.decreases], 0
    je .first
    mov rsi, r14
    mov edx, r15d
    PERR "a function can have only one `decreases`"
.first:
    mov rdi, rbx
    call parse_head_expr
    mov [r12 + FuncDecl.decreases], rax
    jmp .clause
.done:
    mov rax, [rsp + V.data]
    mov [r12 + FuncDecl.requires], rax
    mov eax, [rsp + V.len]
    mov [r12 + FuncDecl.nrequires], eax
    mov rax, [rsp + 16 + V.data]
    mov [r12 + FuncDecl.ensures], rax
    mov eax, [rsp + 16 + V.len]
    mov [r12 + FuncDecl.nensures], eax
    FLEAVE

; void parse_func_tail(Parser *p, FuncDecl *f, bool sig_only)
;   Parameters, contracts and the body (a block, or arms) of a function. While the
;   body is read, p->cur_fn is the function.
;   rbx = p, r12 = f, r13d = sig_only
parse_func_tail:
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    movzx r13d, dl
    lea rsi, [r12 + FuncDecl.nparams]
    call parse_params
    mov [r12 + FuncDecl.params], rax
    mov rdi, rbx
    mov rsi, r12
    mov edx, 1
    call parse_contracts
    test r13d, r13d
    jz .body
    mov byte [r12 + FuncDecl.is_sig], 1
    EXPECT T_SEMI, "after the method's signature"
    FLEAVE
.body:
    AT T_LBRACE
    je .have_brace
    mov r8, [r12 + FuncDecl.name]
    PERR_HERE "expected `{` to start the body of `%s`"
.have_brace:
    mov [rbx + P.cur_fn], r12
    PEEKKIND 1
    cmp eax, T_PIPE
    jne .block
    ; a body written by cases: { | pattern => ... }
    NEXT
    mov rdi, rbx
    lea rsi, [r12 + FuncDecl.narms]
    call parse_arms
    mov [r12 + FuncDecl.arms], rax
    LOC_HERE
    mov [r12 + FuncDecl.end_loc], rsi
    mov [r12 + FuncDecl.end_loc + 8], edx
    EXPECT T_RBRACE, "to close the function"
    jmp .read
.block:
    mov rdi, rbx
    call parse_block
    mov [r12 + FuncDecl.body], rax
    mov rcx, [rax + Stmt.end_loc]
    mov [r12 + FuncDecl.end_loc], rcx
    mov ecx, [rax + Stmt.end_loc + 8]
    mov [r12 + FuncDecl.end_loc + 8], ecx
.read:
    ; the function was read whole: errors after it are reported again
    mov qword [rbx + P.cur_fn], 0
    mov dword [rbx + P.quiet], 0
    FLEAVE

; FuncDecl *new_func(Parser *p, const char *name, Loc loc, TypeExpr *ret, TypeDecl *owner)
;   rdi = p, rsi = name, rdx:rcx = loc, r8 = ret, r9 = owner
;   rbx = p, r12 = name, r13:r14d = loc, r15 = ret, [rsp] = owner
new_func:
    FENTER 8
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov r15, r8
    mov [rsp], r9
    mov edi, FuncDecl_size
    call xalloc
    mov [rax + FuncDecl.name], r12
    mov [rax + FuncDecl.loc], r13
    mov [rax + FuncDecl.loc + 8], r14d
    mov [rax + FuncDecl.ret], r15
    mov rcx, [rsp]
    mov [rax + FuncDecl.owner], rcx
    mov rcx, [rbx + P.mod]
    mov [rax + FuncDecl.module], rcx
    mov cl, [rcx + Module.is_lib]
    mov [rax + FuncDecl.is_lib], cl
    FLEAVE

; void member_item(Parser *p, void *arg)
;   One member of a type: a field, a method, a constructor or an invariant, appended
;   to its vector in the Members that arg points to. A type that starts here means
;   the `}` of this one is missing: reading goes on with the declarations of the
;   file (a jump with the value 2 to p->top_rec). Statements here are read by
;   stray_stmts.
;   rbx = p, r12 = d, r13:r14d = loc of the member, r15 = tk (the token after
;   `private`), then function / name token
%define MB_MS       0       ; Members *ms
%define MB_PRIVATE  8       ; bool flags
%define MB_FIXED    9
%define MB_WEAK     10
%define MB_OVERRIDE 11
%define MB_STRICT   12
%define MB_TYPE     16      ; TypeExpr *t
%define MB_FD       24      ; FieldDecl fd (40 bytes)
member_item:
    FENTER 64
    mov rbx, rdi
    mov [rsp + MB_MS], rsi
    mov r12, [rsi + MS.d]
    LOC_HERE
    mov r13, rsi
    mov r14d, edx
    cmp dword [rax + Token.kind], K_PRIVATE
    jne .have_tk
    PEEKN rbx, 1
.have_tk:
    mov r15, rax
    mov edi, [r15 + Token.kind]
    call is_type_keyword
    test eax, eax
    jz .not_type
    cmp dword [r15 + Token_size + Token.kind], T_TYPENAME
    jne .not_type
    cmp qword [rbx + P.top_rec], 0
    je .not_type
    cmp dword [rbx + P.spec], 0
    jne .not_type
    ; a type where a member should be: the `}` of this one is missing
    mov rsi, [r15 + Token_size + Token.loc]
    mov edx, [r15 + Token_size + Token.loc + 8]
    mov r8, [r15 + Token_size + Token.text]
    mov r9, [r12 + TypeDecl.name]
    mov r10, r9
    STRLIT rcx, {"the type `%s` starts inside the type `%s`", 10, "help: a `}` is missing above this line: `%s` is not closed yet"}
    mov rdi, rbx
    call psoft
    mov rdi, [r12 + TypeDecl.loc]
    mov esi, [r12 + TypeDecl.loc + 8]
    mov rdx, s_starts_here
    mov rcx, [r12 + TypeDecl.name]
    xor eax, eax
    call note_at
    mov eax, [rbx + P.pos]
    mov [rbx + P.resume], eax
    mov rdi, [rbx + P.top_rec]
    mov esi, 2
    call longjmp
.not_type:
    mov rdi, rbx
    call at_stmt
    test eax, eax
    jz .not_stmt
    mov rax, [rsp + MB_MS]
    mov ecx, [rax + MS.methods + V.len]
    add ecx, [rax + MS.ctors + V.len]
    xor esi, esi
    test ecx, ecx
    setg sil
    mov rdi, rbx
    call stray_stmts
    FLEAVE
.not_stmt:
    AT K_INVARIANT
    jne .not_invariant
    cmp dword [r12 + TypeDecl.kind], D_CLASS
    je .invariant
    mov rsi, r13
    mov edx, r14d
    PERR "only a class can have an `invariant`"
.invariant:
    NEXT
    mov rdi, rbx
    call parse_expr
    mov rsi, rax
    mov rdi, [rsp + MB_MS]
    add rdi, MS.invs
    call vec_push8
    EXPECT T_SEMI, "after the invariant"
    FLEAVE
.not_invariant:
    mov dword [rsp + MB_PRIVATE], 0
    mov byte [rsp + MB_STRICT], 0
.modifier:
    ACCEPT K_PRIVATE
    jz .not_private
    mov byte [rsp + MB_PRIVATE], 1
    jmp .modifier
.not_private:
    ACCEPT K_FIXED
    jz .not_fixed
    mov byte [rsp + MB_FIXED], 1
    jmp .modifier
.not_fixed:
    ACCEPT K_WEAK
    jz .not_weak
    mov byte [rsp + MB_WEAK], 1
    jmp .modifier
.not_weak:
    ACCEPT K_OVERRIDE
    jz .not_override
    mov byte [rsp + MB_OVERRIDE], 1
    jmp .modifier
.not_override:
    ACCEPT K_STRICT
    jz .modifiers_done
    mov byte [rsp + MB_STRICT], 1
    jmp .modifier
.modifiers_done:
    cmp dword [r12 + TypeDecl.kind], D_CLASS
    jne .not_ctor
    AT T_TYPENAME
    jne .not_ctor
    mov rcx, [rax + Token.text]
    cmp rcx, [r12 + TypeDecl.name]
    jne .not_ctor
    PEEKKIND 1
    cmp eax, T_LPAREN
    jne .not_ctor
    ; a constructor: ClassName(...)
    mov rdi, rbx
    mov rsi, [r12 + TypeDecl.name]
    mov rdx, r13
    mov ecx, r14d
    xor r8d, r8d
    mov r9, r12
    call new_func
    mov r15, rax
    NEXT
    mov byte [r15 + FuncDecl.is_ctor], 1
    mov al, [rsp + MB_PRIVATE]
    mov [r15 + FuncDecl.is_private], al
    mov rdi, rbx
    mov rsi, r15
    xor edx, edx
    call parse_func_tail
    cmp qword [r15 + FuncDecl.arms], 0
    je .ctor_ok
    mov rsi, [r15 + FuncDecl.loc]
    mov edx, [r15 + FuncDecl.loc + 8]
    PERR "a constructor cannot be written by cases"
.ctor_ok:
    mov rsi, r15
    mov rdi, [rsp + MB_MS]
    add rdi, MS.ctors
    call vec_push8
    FLEAVE
.not_ctor:
    mov rdi, rbx
    call parse_type
    mov [rsp + MB_TYPE], rax
    CUR rbx
    mov r15, rax                    ; the name token
    cmp dword [r15 + Token.kind], T_TYPENAME
    jne .name_ok
    mov r8, [r15 + Token.text]
    mov rsi, [r15 + Token.loc]
    mov edx, [r15 + Token.loc + 8]
    PERR "the name `%s` must start with a lowercase letter"
.name_ok:
    EXPECT T_IDENT, "as the member's name"
    AT T_LPAREN
    je .method
    cmp dword [rax + Token.kind], T_LT
    jne .field
.method:
    mov rdi, rbx
    mov rsi, [r15 + Token.text]
    mov rdx, [r15 + Token.loc]
    mov ecx, [r15 + Token.loc + 8]
    mov r8, [rsp + MB_TYPE]
    mov r9, r12
    call new_func
    mov r15, rax                    ; the method (the name token is no longer needed)
    mov al, [rsp + MB_PRIVATE]
    mov [r15 + FuncDecl.is_private], al
    mov al, [rsp + MB_OVERRIDE]
    mov [r15 + FuncDecl.is_override], al
    mov al, [rsp + MB_STRICT]
    mov [r15 + FuncDecl.is_strict], al
    cmp byte [rsp + MB_FIXED], 0
    jne .method_bad
    cmp byte [rsp + MB_WEAK], 0
    je .method_ok
.method_bad:
    STRLIT r8, "fixed"
    cmp byte [rsp + MB_FIXED], 0
    jne .method_report
    STRLIT r8, "weak"
.method_report:
    mov rsi, r13
    mov edx, r14d
    PERR "a method cannot be `%s`"
.method_ok:
    AT T_LT
    jne .method_tail
    mov rdi, rbx
    lea rsi, [r15 + FuncDecl.ntparams]
    call parse_tparams
    mov [r15 + FuncDecl.tparams], rax
.method_tail:
    mov rdi, rbx
    mov rsi, r15
    xor edx, edx
    cmp dword [r12 + TypeDecl.kind], D_INTERFACE
    sete dl
    call parse_func_tail
    mov rsi, r15
    mov rdi, [rsp + MB_MS]
    add rdi, MS.methods
    call vec_push8
    FLEAVE
.field:
    cmp dword [r12 + TypeDecl.kind], D_INTERFACE
    jne .field_ok
    mov rsi, [r15 + Token.loc]
    mov edx, [r15 + Token.loc + 8]
    PERR "an interface lists methods only"
.field_ok:
    cmp byte [rsp + MB_OVERRIDE], 0
    jne .field_bad
    cmp byte [rsp + MB_STRICT], 0
    je .field_good
.field_bad:
    STRLIT r8, "override"
    cmp byte [rsp + MB_OVERRIDE], 0
    jne .field_report
    STRLIT r8, "strict"
.field_report:
    mov rsi, r13
    mov edx, r14d
    PERR "a field cannot be `%s`"
.field_good:
    mov rax, [r15 + Token.text]
    mov [rsp + MB_FD + FieldDecl.name], rax
    mov rax, [rsp + MB_TYPE]
    mov [rsp + MB_FD + FieldDecl.type], rax
    mov qword [rsp + MB_FD + FieldDecl.def], 0
    mov rax, [r15 + Token.loc]
    mov [rsp + MB_FD + FieldDecl.loc], rax
    mov eax, [r15 + Token.loc + 8]
    mov [rsp + MB_FD + FieldDecl.loc + 8], eax
    mov dword [rsp + MB_FD + FieldDecl.is_private], 0
    mov al, [rsp + MB_PRIVATE]
    mov [rsp + MB_FD + FieldDecl.is_private], al
    mov al, [rsp + MB_FIXED]
    mov [rsp + MB_FD + FieldDecl.is_fixed], al
    mov al, [rsp + MB_WEAK]
    mov [rsp + MB_FD + FieldDecl.is_weak], al
    ACCEPT T_ASSIGN
    jz .field_semi
    mov rdi, rbx
    call parse_expr
    mov [rsp + MB_FD + FieldDecl.def], rax
.field_semi:
    EXPECT T_SEMI, "after the field"
    mov rdi, [rsp + MB_MS]
    add rdi, MS.fields
    lea rsi, [rsp + MB_FD]
    mov edx, FieldDecl_size
    call vec_push_n
    FLEAVE

; void parse_members(Parser *p, TypeDecl *d)
;   The body of a struct, class or interface: its members, each read by member_item
;   under guarded, up to `}` and an optional `;`.
;   rbx = p, r12 = d; [rsp] = Members ms
parse_members:
    FENTER MS_size
    mov rbx, rdi
    mov r12, rsi
    mov [rsp + MS.d], r12
    xor eax, eax
    mov [rsp + MS.fields + V.data], rax
    mov [rsp + MS.fields + V.len], rax
    mov [rsp + MS.methods + V.data], rax
    mov [rsp + MS.methods + V.len], rax
    mov [rsp + MS.ctors + V.data], rax
    mov [rsp + MS.ctors + V.len], rax
    mov [rsp + MS.invs + V.data], rax
    mov [rsp + MS.invs + V.len], rax
    EXPECT T_LBRACE, "to start the body"
.member:
    AT T_RBRACE
    je .end
    cmp dword [rax + Token.kind], T_EOF
    jne .not_eof
    mov r8, [r12 + TypeDecl.name]
    mov rsi, [r12 + TypeDecl.loc]
    mov edx, [r12 + TypeDecl.loc + 8]
    PERR "`%s` is never closed with `}`"
.not_eof:
    mov rdi, rbx
    mov esi, 1
    mov rdx, member_item
    mov rcx, rsp
    call guarded
    jmp .member
.end:
    NEXT
    ACCEPT T_SEMI
    mov rax, [rsp + MS.fields + V.data]
    mov [r12 + TypeDecl.fields], rax
    mov eax, [rsp + MS.fields + V.len]
    mov [r12 + TypeDecl.nfields], eax
    mov rax, [rsp + MS.methods + V.data]
    mov [r12 + TypeDecl.methods], rax
    mov eax, [rsp + MS.methods + V.len]
    mov [r12 + TypeDecl.nmethods], eax
    mov rax, [rsp + MS.ctors + V.data]
    mov [r12 + TypeDecl.ctors], rax
    mov eax, [rsp + MS.ctors + V.len]
    mov [r12 + TypeDecl.nctors], eax
    mov rax, [rsp + MS.invs + V.data]
    mov [r12 + TypeDecl.invariants], rax
    mov eax, [rsp + MS.invs + V.len]
    mov [r12 + TypeDecl.ninvariants], eax
    FLEAVE

; TypeDecl *parse_typedecl(Parser *p, bool is_private)
;   struct, class, interface or enum, starting at its keyword.
;   rbx = p, r12 = kw (the keyword token), r13 = the name token / a case token,
;   r14 = the field name token, r15 = d
%define TD_V      0        ; Vec (supers, cases)
%define TD_FS     16       ; Vec of FieldDecl (a case's data)
%define TD_CD     32       ; CaseDecl cd (40 bytes)
%define TD_FD     72       ; FieldDecl fd (40 bytes)
parse_typedecl:
    FENTER 112
    mov rbx, rdi
    mov [rsp], sil                  ; is_private, kept in TD_V until it is used
    CUR rbx
    mov r12, rax
    NEXT
    mov edi, TypeDecl_size
    call xalloc
    mov r15, rax
    mov eax, D_INTERFACE
    mov ecx, [r12 + Token.kind]
    cmp ecx, K_STRUCT
    jne .not_struct
    mov eax, D_STRUCT
.not_struct:
    cmp ecx, K_CLASS
    jne .not_class
    mov eax, D_CLASS
.not_class:
    cmp ecx, K_ENUM
    jne .not_enum
    mov eax, D_ENUM
.not_enum:
    mov [r15 + TypeDecl.kind], eax
    mov al, [rsp]
    mov [r15 + TypeDecl.is_private], al
    mov rax, [rbx + P.mod]
    mov [r15 + TypeDecl.module], rax
    CUR rbx
    mov r13, rax
    cmp dword [r13 + Token.kind], T_IDENT
    jne .not_lower
    mov r8, [r13 + Token.text]
    mov rsi, [r13 + Token.loc]
    mov edx, [r13 + Token.loc + 8]
    PERR "the type name `%s` must start with a capital letter"
.not_lower:
    cmp dword [r13 + Token.kind], T_TYPENAME
    je .name_ok
    mov edi, [r12 + Token.kind]
    call tok_name
    mov r8, rax
    mov rsi, [r13 + Token.loc]
    mov edx, [r13 + Token.loc + 8]
    PERR "expected a name after `%s`"
.name_ok:
    NEXT
    mov rax, [r13 + Token.text]
    mov [r15 + TypeDecl.name], rax
    mov rax, [r13 + Token.loc]
    mov [r15 + TypeDecl.loc], rax
    mov eax, [r13 + Token.loc + 8]
    mov [r15 + TypeDecl.loc + 8], eax
    AT T_LT
    jne .no_tparams
    mov rdi, rbx
    lea rsi, [r15 + TypeDecl.ntparams]
    call parse_tparams
    mov [r15 + TypeDecl.tparams], rax
.no_tparams:
    cmp dword [r15 + TypeDecl.kind], D_ENUM
    je .enum
    ACCEPT T_COLON
    jz .members
    ; : Super, Iface, ...
    xor eax, eax
    mov [rsp + TD_V + V.data], rax
    mov [rsp + TD_V + V.len], rax
.super:
    mov rdi, rbx
    call parse_type
    VPUSH rsp + TD_V, rax
    ACCEPT T_COMMA
    jnz .super
    mov rax, [rsp + TD_V + V.data]
    mov [r15 + TypeDecl.supers], rax
    mov eax, [rsp + TD_V + V.len]
    mov [r15 + TypeDecl.nsupers], eax
.members:
    mov rdi, rbx
    mov rsi, r15
    call parse_members
    jmp .done

.enum:
    xor eax, eax
    mov [rsp + TD_V + V.data], rax
    mov [rsp + TD_V + V.len], rax
    EXPECT T_LBRACE, "to start the cases"
.case:
    AT T_RBRACE
    je .cases_done
    mov r13, rax                    ; c
    cmp dword [r13 + Token.kind], T_IDENT
    jne .case_not_lower
    mov r8, [r13 + Token.text]
    mov rsi, [r13 + Token.loc]
    mov edx, [r13 + Token.loc + 8]
    PERR "the case name `%s` must start with a capital letter"
.case_not_lower:
    cmp dword [r13 + Token.kind], T_TYPENAME
    je .case_ok
    mov rsi, [r13 + Token.loc]
    mov edx, [r13 + Token.loc + 8]
    PERR "expected a case name"
.case_ok:
    NEXT
    mov rax, [r13 + Token.text]
    mov [rsp + TD_CD + CaseDecl.name], rax
    mov rax, [r13 + Token.loc]
    mov [rsp + TD_CD + CaseDecl.loc], rax
    mov eax, [r13 + Token.loc + 8]
    mov [rsp + TD_CD + CaseDecl.loc + 8], rax     ; also clears the padding
    xor eax, eax
    mov [rsp + TD_CD + CaseDecl.fields], rax
    mov [rsp + TD_CD + CaseDecl.nfields], rax
    ACCEPT T_LPAREN
    jz .case_push
    ; Case(T name, ...)
    xor eax, eax
    mov [rsp + TD_FS + V.data], rax
    mov [rsp + TD_FS + V.len], rax
.case_field:
    AT T_RPAREN
    je .case_fields_done
    xor eax, eax
    mov [rsp + TD_FD + 0], rax
    mov [rsp + TD_FD + 8], rax
    mov [rsp + TD_FD + 16], rax
    mov [rsp + TD_FD + 24], rax
    mov [rsp + TD_FD + 32], rax
    mov rdi, rbx
    call parse_type
    mov [rsp + TD_FD + FieldDecl.type], rax
    EXPECT T_IDENT, "as the name of this piece of the case's data"
    mov rcx, [rax + Token.text]
    mov [rsp + TD_FD + FieldDecl.name], rcx
    mov rcx, [rax + Token.loc]
    mov [rsp + TD_FD + FieldDecl.loc], rcx
    mov ecx, [rax + Token.loc + 8]
    mov [rsp + TD_FD + FieldDecl.loc + 8], ecx
    lea rdi, [rsp + TD_FS]
    lea rsi, [rsp + TD_FD]
    mov edx, FieldDecl_size
    call vec_push_n
    ACCEPT T_COMMA
    jnz .case_field
.case_fields_done:
    EXPECT T_RPAREN, "to close the case's data"
    mov rax, [rsp + TD_FS + V.data]
    mov [rsp + TD_CD + CaseDecl.fields], rax
    mov eax, [rsp + TD_FS + V.len]
    mov [rsp + TD_CD + CaseDecl.nfields], eax
.case_push:
    lea rdi, [rsp + TD_V]
    lea rsi, [rsp + TD_CD]
    mov edx, CaseDecl_size
    call vec_push_n
    ACCEPT T_COMMA
    jnz .case
.cases_done:
    EXPECT T_RBRACE, "to close the enum"
    ACCEPT T_SEMI
    mov rax, [rsp + TD_V + V.data]
    mov [r15 + TypeDecl.cases], rax
    mov eax, [rsp + TD_V + V.len]
    mov [r15 + TypeDecl.ncases], eax
    test eax, eax
    jnz .done
    mov rsi, [r15 + TypeDecl.loc]
    mov edx, [r15 + TypeDecl.loc + 8]
    PERR "an enum needs at least one case"
.done:
    mov dword [rbx + P.quiet], 0    ; the type was read whole
    mov rax, r15
    FLEAVE

; const char *raw_tokens_until_semi(Parser *p)
;   The text of a foreign type, put back together from its tokens (or a string).
;   rbx = p, r12 = the token, r13d = prev_word, r14d = word; [rsp] = SB
raw_tokens_until_semi:
    FENTER SB_size
    mov rbx, rdi
    xor eax, eax
    mov [rsp + SB.data], rax
    mov [rsp + SB.len], rax
    mov [rsp + SB.cap], rax
    xor r13d, r13d
    AT T_STRING
    jne .tokens
    PEEKKIND 1
    cmp eax, T_SEMI
    jne .tokens
    CUR rbx
    NEXT
    mov edx, [rax + Token.len]
    mov rcx, [rax + Token.text]
    mov rdi, s_pct_star_s
    mov esi, edx
    mov rdx, rcx
    xor eax, eax
    call xfmt
    FLEAVE
.tokens:
    AT T_SEMI
    je .done
    mov r12, rax
    mov eax, [r12 + Token.kind]
    cmp eax, T_EOF
    jne .not_eof
    mov rsi, [r12 + Token.loc]
    mov edx, [r12 + Token.loc + 8]
    PERR "expected `;` after the foreign type"
.not_eof:
    ; word = a name, a number or a keyword
    mov r14d, 1
    cmp eax, T_IDENT
    je .have_word
    cmp eax, T_TYPENAME
    je .have_word
    cmp eax, T_INT
    je .have_word
    cmp eax, K_AS
    jl .no_word
    cmp eax, K_F64
    jle .have_word
.no_word:
    xor r14d, r14d
.have_word:
    test r14d, r14d
    jz .no_space
    test r13d, r13d
    jz .no_space
    mov rdi, rsp
    mov esi, ' '
    call sb_putc
.no_space:
    mov eax, [r12 + Token.kind]
    cmp eax, T_IDENT
    je .put_text
    cmp eax, T_TYPENAME
    je .put_text
    cmp eax, T_INT
    jne .put_name
    mov rdi, rsp
    mov rsi, s_pct_star_s
    mov edx, [r12 + Token.len]
    mov rcx, [r12 + Token.text]
    xor eax, eax
    call sb_printf
    jmp .put_done
.put_text:
    mov rdi, rsp
    mov rsi, [r12 + Token.text]
    call sb_puts
    jmp .put_done
.put_name:
    mov edi, eax
    call tok_name
    mov rdi, rsp
    mov rsi, rax
    call sb_puts
.put_done:
    mov r13d, r14d
    NEXT
    jmp .tokens
.done:
    cmp qword [rsp + SB.len], 0
    jne .have_text
    PERR_HERE "expected the foreign type after `=`"
.have_text:
    mov rdi, rsp
    call sb_str
    mov rdi, rax
    call intern
    FLEAVE

; void push_quoted(Parser *p, Vec *v, const char *where)
;   expect(p, T_STRING, where), then push its text (as xfmt("%.*s") makes a copy).
;   rbx = p, r12 = v, r13 = where
push_quoted:
    FENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov esi, T_STRING
    mov rdx, r13
    call expect
    mov rdi, s_pct_star_s
    mov esi, [rax + Token.len]
    mov rdx, [rax + Token.text]
    xor eax, eax
    call xfmt
    mov rdi, r12
    mov rsi, rax
    call vec_push8
    FLEAVE

; void parse_foreign_block(Parser *p, ImportDecl *im)
;   import c "header.h" link "lib" { declarations }      and the same with `cpp`
;   rbx = p, r12 = im, r13 = ret type / name token, r14 = recv, r15 = f
%define FB_HEADERS  0       ; Vec
%define FB_LINKS    16      ; Vec
%define FB_TYPES    32      ; Vec of ForeignType
%define FB_FUNCS    48      ; Vec of FuncDecl *
%define FB_FT       64      ; ForeignType ft (40 bytes)
parse_foreign_block:
    FENTER 104
    mov rbx, rdi
    mov r12, rsi
    xor eax, eax
    mov [rsp + FB_HEADERS + V.data], rax
    mov [rsp + FB_HEADERS + V.len], rax
    mov [rsp + FB_LINKS + V.data], rax
    mov [rsp + FB_LINKS + V.len], rax
    mov [rsp + FB_TYPES + V.data], rax
    mov [rsp + FB_TYPES + V.len], rax
    mov [rsp + FB_FUNCS + V.data], rax
    mov [rsp + FB_FUNCS + V.len], rax
    mov rdi, rbx
    STRLIT rsi, "c"
    call is_ident
    mov ecx, FOREIGN_CPP
    test eax, eax
    jz .lang
    mov ecx, FOREIGN_C
.lang:
    mov [r12 + ImportDecl.foreign], ecx
    NEXT
.header:
    mov rdi, rbx
    lea rsi, [rsp + FB_HEADERS]
    STRLIT rdx, "as the header to include"
    call push_quoted
    ACCEPT T_COMMA
    jnz .header
    mov rdi, rbx
    STRLIT rsi, "link"
    call is_ident
    test eax, eax
    jz .links_done
    NEXT
.link:
    mov rdi, rbx
    lea rsi, [rsp + FB_LINKS]
    STRLIT rdx, "as the library to link"
    call push_quoted
    ACCEPT T_COMMA
    jnz .link
.links_done:
    mov rax, [rsp + FB_HEADERS + V.data]
    mov [r12 + ImportDecl.headers], rax
    mov eax, [rsp + FB_HEADERS + V.len]
    mov [r12 + ImportDecl.nheaders], eax
    mov rax, [rsp + FB_LINKS + V.data]
    mov [r12 + ImportDecl.links], rax
    mov eax, [rsp + FB_LINKS + V.len]
    mov [r12 + ImportDecl.nlinks], eax
    EXPECT T_LBRACE, "to start the foreign declarations"
.decl:
    AT T_RBRACE
    je .end
    mov rdi, rbx
    STRLIT rsi, "type"
    call is_ident
    test eax, eax
    jz .function
    PEEKKIND 1
    cmp eax, T_TYPENAME
    jne .function
    ; type Name = foreign type;
    xor eax, eax
    mov [rsp + FB_FT + ForeignType.name], rax
    mov [rsp + FB_FT + ForeignType.raw], rax
    mov [rsp + FB_FT + ForeignType.loc], rax
    mov [rsp + FB_FT + ForeignType.loc + 8], rax
    mov [rsp + FB_FT + ForeignType.type], rax
    NEXT
    LOC_HERE
    mov [rsp + FB_FT + ForeignType.loc], rsi
    mov [rsp + FB_FT + ForeignType.loc + 8], edx
    CUR rbx
    mov rax, [rax + Token.text]
    mov [rsp + FB_FT + ForeignType.name], rax
    NEXT
    EXPECT T_ASSIGN, "after the type's name: write `type Name = foreign type;`"
    mov rdi, rbx
    call raw_tokens_until_semi
    mov [rsp + FB_FT + ForeignType.raw], rax
    EXPECT T_SEMI, "after the foreign type"
    lea rdi, [rsp + FB_TYPES]
    lea rsi, [rsp + FB_FT]
    mov edx, ForeignType_size
    call vec_push_n
    jmp .decl
.function:
    ; Ret [Type.]name(params) requires/ensures [= "template"];
    mov rdi, rbx
    call parse_type
    mov r13, rax
    xor r14d, r14d
    AT T_TYPENAME
    jne .no_recv
    PEEKKIND 1
    cmp eax, T_DOT
    jne .no_recv
    CUR rbx
    mov r14, [rax + Token.text]
    add dword [rbx + P.pos], 2
.no_recv:
    CUR rbx
    mov r15, rax                    ; the name token for now
    mov eax, [r15 + Token.kind]
    cmp eax, T_IDENT
    je .name_ok
    test r14, r14
    jz .bad_name
    cmp eax, K_AS
    jl .bad_name
    cmp eax, K_F64
    jle .name_ok
.bad_name:
    mov edi, eax
    call tok_name
    mov r8, rax
    mov rsi, [r15 + Token.loc]
    mov edx, [r15 + Token.loc + 8]
    PERR "expected the name of a foreign function, but found `%s`"
.name_ok:
    NEXT
    mov rsi, [r15 + Token.text]
    cmp dword [r15 + Token.kind], T_IDENT
    je .have_name
    mov edi, [r15 + Token.kind]     ; a method named like a keyword
    call tok_name
    mov rdi, rax
    call intern
    mov rsi, rax
.have_name:
    mov rdi, rbx
    mov rdx, [r15 + Token.loc]
    mov ecx, [r15 + Token.loc + 8]
    mov r8, r13
    xor r9d, r9d
    call new_func
    mov r15, rax                    ; f
    mov eax, [r12 + ImportDecl.foreign]
    mov [r15 + FuncDecl.foreign], eax
    mov [r15 + FuncDecl.recv_type], r14
    mov rdi, rbx
    lea rsi, [r15 + FuncDecl.nparams]
    call parse_params
    mov [r15 + FuncDecl.params], rax
    mov rdi, rbx
    mov rsi, r15
    xor edx, edx
    call parse_contracts
    ACCEPT T_ASSIGN
    jz .no_template
    EXPECT T_STRING, "as the foreign expression to use for this call"
    mov rdi, s_pct_star_s
    mov esi, [rax + Token.len]
    mov rdx, [rax + Token.text]
    xor eax, eax
    call xfmt
    mov [r15 + FuncDecl.tmpl], rax
.no_template:
    mov byte [r15 + FuncDecl.is_sig], 1
    LOC_HERE
    mov [r15 + FuncDecl.end_loc], rsi
    mov [r15 + FuncDecl.end_loc + 8], edx
    EXPECT T_SEMI, "after the foreign declaration"
    VPUSH rsp + FB_FUNCS, r15
    jmp .decl
.end:
    EXPECT T_RBRACE, "to close the foreign declarations"
    ACCEPT T_SEMI
    mov rax, [rsp + FB_TYPES + V.data]
    mov [r12 + ImportDecl.ftypes], rax
    mov eax, [rsp + FB_TYPES + V.len]
    mov [r12 + ImportDecl.nftypes], eax
    mov rax, [rsp + FB_FUNCS + V.data]
    mov [r12 + ImportDecl.ffuncs], rax
    mov eax, [rsp + FB_FUNCS + V.len]
    mov [r12 + ImportDecl.nffuncs], eax
    FLEAVE

; void parse_module_path(Parser *p, ImportDecl *im, const char *where)
;   name.name.name (each expected with `where`) into im->path / im->npath.
;   rbx = p, r12 = im, r13 = where; [rsp] = Vec
parse_module_path:
    FENTER V_size
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    xor eax, eax
    mov [rsp + V.data], rax
    mov [rsp + V.len], rax
.part:
    mov rdi, rbx
    mov esi, T_IDENT
    mov rdx, r13
    call expect
    VPUSH rsp, [rax + Token.text]
    ACCEPT T_DOT
    jnz .part
    mov rax, [rsp + V.data]
    mov [r12 + ImportDecl.path], rax
    mov eax, [rsp + V.len]
    mov [r12 + ImportDecl.npath], eax
    FLEAVE

; void parse_import(Parser *p, Module *m, Vec *out)
;   One `import ...;` (Python, C/C++, `a, B from m`, or `m [as x]`), appended to out.
;   rbx = p, r12 = out, r13d = names_form; [rsp] = ImportDecl im, then a Vec
%define IM_IM     0                  ; ImportDecl im (136 bytes)
%define IM_NAMES  ImportDecl_size    ; Vec of names
parse_import:
    FENTER ImportDecl_size + V_size
    mov rbx, rdi
    mov r12, rdx
    mov rdi, rsp                    ; im = {0}
    xor eax, eax
    mov ecx, ImportDecl_size / 8
    rep stosq
    LOC_HERE
    mov [rsp + IM_IM + ImportDecl.loc], rsi
    mov [rsp + IM_IM + ImportDecl.loc + 8], edx
    NEXT
    mov rdi, rbx
    STRLIT rsi, "python"
    call is_ident
    test eax, eax
    jz .not_python
    PEEKKIND 1
    cmp eax, T_IDENT
    jne .not_python
    ; import python a.b [as x];
    NEXT
    mov dword [rsp + IM_IM + ImportDecl.foreign], FOREIGN_PYTHON
    mov rdi, rbx
    lea rsi, [rsp + IM_IM]
    STRLIT rdx, "as a Python module name"
    call parse_module_path
    mov rax, [rsp + IM_IM + ImportDecl.path]
    movsxd rcx, dword [rsp + IM_IM + ImportDecl.npath]
    mov rax, [rax + rcx*8 - 8]
    mov [rsp + IM_IM + ImportDecl.alias], rax
    ACCEPT K_AS
    jz .semi
    EXPECT T_IDENT, "after `as`"
    mov rax, [rax + Token.text]
    mov [rsp + IM_IM + ImportDecl.alias], rax
    jmp .semi
.not_python:
    mov rdi, rbx
    STRLIT rsi, "c"
    call is_ident
    test eax, eax
    jnz .maybe_foreign
    mov rdi, rbx
    STRLIT rsi, "cpp"
    call is_ident
    test eax, eax
    jz .not_foreign
.maybe_foreign:
    PEEKKIND 1
    cmp eax, T_STRING
    jne .not_foreign
    ; import c "header.h" ... { ... }
    mov rdi, rbx
    lea rsi, [rsp + IM_IM]
    call parse_foreign_block
    jmp .push
.not_foreign:
    ; names_form: `import a, B from m;`
    xor r13d, r13d
    CURKIND
    cmp eax, T_IDENT
    je .first_name
    cmp eax, T_TYPENAME
    jne .module
.first_name:
    PEEKKIND 1
    cmp eax, T_COMMA
    je .names
    cmp eax, T_IDENT
    jne .module
    PEEKN rbx, 1
    mov rdi, [rax + Token.text]
    STRLIT rsi, "from"
    call strcmp
    test eax, eax
    jnz .module
.names:
    mov r13d, 1
    xor eax, eax
    mov [rsp + IM_NAMES + V.data], rax
    mov [rsp + IM_NAMES + V.len], rax
.name:
    CUR rbx
    mov ecx, [rax + Token.kind]
    cmp ecx, T_IDENT
    je .name_ok
    cmp ecx, T_TYPENAME
    je .name_ok
    PERR_HERE "expected a name to import"
.name_ok:
    VPUSH rsp + IM_NAMES, [rax + Token.text]
    NEXT
    ACCEPT T_COMMA
    jnz .name
    mov rdi, rbx
    STRLIT rsi, "from"
    call is_ident
    test eax, eax
    jnz .from
    PERR_HERE "expected `from` after the names to import"
.from:
    NEXT
    mov rax, [rsp + IM_NAMES + V.data]
    mov [rsp + IM_IM + ImportDecl.names], rax
    mov eax, [rsp + IM_NAMES + V.len]
    mov [rsp + IM_IM + ImportDecl.nnames], eax
.module:
    mov rdi, rbx
    lea rsi, [rsp + IM_IM]
    STRLIT rdx, "as a module name"
    call parse_module_path
    test r13d, r13d
    jnz .semi
    ACCEPT K_AS
    jz .semi
    EXPECT T_IDENT, "after `as`"
    mov rax, [rax + Token.text]
    mov [rsp + IM_IM + ImportDecl.alias], rax
.semi:
    EXPECT T_SEMI, "after the import"
.push:
    mov rdi, r12
    lea rsi, [rsp + IM_IM]
    mov edx, ImportDecl_size
    call vec_push_n
    FLEAVE

; void top_item(Parser *p, void *arg)
;   One declaration of the file: an import, a type, a function or a global variable,
;   appended to its vector in the Tops that arg points to. Statements here are read
;   by stray_stmts.
;   rbx = p, r12 = m, r13:r14d = loc of the declaration, r15 = tops, then
;   function / name token / global
%define FL_TOPS     0                ; Tops *tops
%define FL_PRIVATE  8                ; bool flags
%define FL_STRICT   9
%define FL_FIXED    10
%define FL_K        12               ; Tok k: the kind of the first token
%define FL_TYPE     16               ; TypeExpr *t
top_item:
    FENTER 24
    mov rbx, rdi
    mov r15, rsi
    mov [rsp + FL_TOPS], r15
    mov r12, [r15 + TP.m]
    LOC_HERE
    mov r13, rsi
    mov r14d, edx
    mov eax, [rax + Token.kind]
    mov [rsp + FL_K], eax
    cmp eax, T_RBRACE
    jne .not_rbrace
    PERR "this `}` closes nothing: every `{` above it is closed already"
.not_rbrace:
    mov rdi, rbx
    call at_stmt
    test eax, eax
    jz .not_stmt
    mov ecx, [r15 + TP.funcs + V.len]
    add ecx, [r15 + TP.types + V.len]
    xor esi, esi
    test ecx, ecx
    setg sil
    mov rdi, rbx
    call stray_stmts
    FLEAVE
.not_stmt:
    cmp dword [rsp + FL_K], T_IDENT
    jne .not_call
    PEEKKIND 1
    cmp eax, T_LPAREN
    jne .not_call
    CUR rbx
    mov r8, [rax + Token.text]
    mov r9, r8
    mov rsi, r13
    mov edx, r14d
    STRLIT rcx, {"expected a type, but found `%s`", 10, "help: a function starts with the type it returns, as in `void %s() { ... }`"}
    mov rdi, rbx
    call perr
.not_call:
    AT K_IMPORT
    jne .not_import
    mov eax, [r15 + TP.funcs + V.len]
    or eax, [r15 + TP.types + V.len]
    or eax, [r15 + TP.globals + V.len]
    jz .import
    mov rsi, r13
    mov edx, r14d
    PERR "imports go at the top of the file, before any declaration"
.import:
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [r15 + TP.imports]
    call parse_import
    FLEAVE
.not_import:
    mov dword [rsp + FL_PRIVATE], 0
.modifier:
    ACCEPT K_PRIVATE
    jz .not_private
    mov byte [rsp + FL_PRIVATE], 1
    jmp .modifier
.not_private:
    ACCEPT K_STRICT
    jz .not_strict
    mov byte [rsp + FL_STRICT], 1
    jmp .modifier
.not_strict:
    ACCEPT K_FIXED
    jz .modifiers_done
    mov byte [rsp + FL_FIXED], 1
    jmp .modifier
.modifiers_done:
    CURKIND
    cmp eax, K_STRUCT
    je .typedecl
    cmp eax, K_CLASS
    je .typedecl
    cmp eax, K_ENUM
    je .typedecl
    cmp eax, K_INTERFACE
    je .typedecl
    cmp eax, K_VAR
    jne .not_var
    mov rsi, r13
    mov edx, r14d
    PERR "`var` is only for local variables; a global needs its type written out"
.typedecl:
    cmp byte [rsp + FL_STRICT], 0
    jne .typedecl_bad
    cmp byte [rsp + FL_FIXED], 0
    je .typedecl_ok
.typedecl_bad:
    STRLIT r8, "strict"
    cmp byte [rsp + FL_STRICT], 0
    jne .typedecl_report
    STRLIT r8, "fixed"
.typedecl_report:
    mov rsi, r13
    mov edx, r14d
    PERR "a type cannot be `%s`"
.typedecl_ok:
    mov rdi, rbx
    movzx esi, byte [rsp + FL_PRIVATE]
    call parse_typedecl
    mov rsi, rax
    mov rdi, [rsp + FL_TOPS]
    add rdi, TP.types
    call vec_push8
    FLEAVE
.not_var:
    mov rdi, rbx
    call parse_type
    mov [rsp + FL_TYPE], rax
    CUR rbx
    mov r15, rax                    ; the name token
    cmp dword [r15 + Token.kind], T_TYPENAME
    jne .name_ok
    mov r8, [r15 + Token.text]
    mov rsi, [r15 + Token.loc]
    mov edx, [r15 + Token.loc + 8]
    PERR "the name `%s` must start with a lowercase letter; only types and enum cases are capitalized"
.name_ok:
    EXPECT T_IDENT, "as the name being declared"
    AT T_LPAREN
    je .function
    cmp dword [rax + Token.kind], T_LT
    jne .global
.function:
    mov rdi, rbx
    mov rsi, [r15 + Token.text]
    mov rdx, [r15 + Token.loc]
    mov ecx, [r15 + Token.loc + 8]
    mov r8, [rsp + FL_TYPE]
    xor r9d, r9d
    call new_func
    mov r15, rax                    ; f
    mov al, [rsp + FL_PRIVATE]
    mov [r15 + FuncDecl.is_private], al
    mov al, [rsp + FL_STRICT]
    mov [r15 + FuncDecl.is_strict], al
    cmp byte [rsp + FL_FIXED], 0
    je .function_ok
    mov rsi, r13
    mov edx, r14d
    PERR "a function cannot be `fixed`"
.function_ok:
    AT T_LT
    jne .function_tail
    mov rdi, rbx
    lea rsi, [r15 + FuncDecl.ntparams]
    call parse_tparams
    mov [r15 + FuncDecl.tparams], rax
.function_tail:
    mov rdi, rbx
    mov rsi, r15
    xor edx, edx
    call parse_func_tail
    mov rsi, r15
    mov rdi, [rsp + FL_TOPS]
    add rdi, TP.funcs
    call vec_push8
    FLEAVE
.global:
    mov edi, GlobalDecl_size
    call xalloc
    mov rcx, [r15 + Token.text]
    mov [rax + GlobalDecl.name], rcx
    mov rcx, [r15 + Token.loc]
    mov [rax + GlobalDecl.loc], rcx
    mov ecx, [r15 + Token.loc + 8]
    mov [rax + GlobalDecl.loc + 8], ecx
    mov r15, rax                    ; g
    mov rax, [rsp + FL_TYPE]
    mov [r15 + GlobalDecl.type], rax
    mov al, [rsp + FL_FIXED]
    mov [r15 + GlobalDecl.is_fixed], al
    mov al, [rsp + FL_PRIVATE]
    mov [r15 + GlobalDecl.is_private], al
    mov [r15 + GlobalDecl.module], r12
    cmp byte [rsp + FL_STRICT], 0
    je .global_ok
    mov rsi, r13
    mov edx, r14d
    PERR "a variable cannot be `strict`"
.global_ok:
    ACCEPT T_ASSIGN
    jnz .global_init
    mov r8, [r15 + GlobalDecl.name]
    PERR_HERE "a global variable needs a starting value: `%s = ...;`"
.global_init:
    mov rdi, rbx
    call parse_expr
    mov [r15 + GlobalDecl.init], rax
    EXPECT T_SEMI, "after the global variable"
    mov rsi, r15
    mov rdi, [rsp + FL_TOPS]
    add rdi, TP.globals
    call vec_push8
    FLEAVE

; Module *parse_file(int file, const char *name, bool is_lib)
;   The parser's entry point: lexes the source of `file` and parses the whole module,
;   each declaration read by top_item under guarded. Syntax errors are reported, as
;   many as can be told apart, and what could be read is returned; the caller must
;   not go on to check a program in which there were any. A file with a mistake in
;   its characters (lex_errors went up) is not parsed: its tokens cannot be trusted.
;   rbx = p (the Parser, in this frame), r12 = m
%define FI_P        0                ; Parser P (112 bytes)
%define FI_TOPS     112              ; Tops tops (72 bytes)
%define FI_FILE     184              ; int file
%define FI_ISLIB    188              ; bool is_lib
%define FI_NAME     192              ; const char *name
%define FI_TEXT     200              ; const char *text
%define FI_LEXB     208              ; int lex_before
parse_file:
    FENTER 216
    mov [rsp + FI_FILE], edi
    mov [rsp + FI_NAME], rsi
    mov [rsp + FI_ISLIB], dl
    call src_text
    mov [rsp + FI_TEXT], rax
    mov eax, [lex_errors]
    mov [rsp + FI_LEXB], eax
    mov rdi, [rsp + FI_TEXT]
    call strlen
    mov edi, [rsp + FI_FILE]
    mov rsi, [rsp + FI_TEXT]
    mov rdx, rax
    mov ecx, 1
    mov r8d, 1
    call lex
    lea rbx, [rsp + FI_P]
    mov [rbx + P.toks], rax
    mov [rbx + P.ntoks], edx
    xor eax, eax
    mov [rbx + P.pos], eax
    mov [rbx + P.spec], eax
    mov [rbx + P.spec_jmp], rax
    mov [rbx + P.splits + V.data], rax
    mov [rbx + P.splits + V.len], rax
    mov [rbx + P.no_struct_lit], rax
    mov [rbx + P.rec], rax
    mov [rbx + P.member_rec], rax
    mov [rbx + P.top_rec], rax
    mov [rbx + P.quiet], rax        ; and resume
    mov [rbx + P.item_start], rax   ; and eof_err
    mov [rbx + P.cur_fn], rax
    mov edi, Module_size
    call xalloc
    mov r12, rax
    mov [rbx + P.mod], r12
    mov rdi, [rsp + FI_NAME]
    call intern
    mov [r12 + Module.name], rax
    mov edi, [rsp + FI_FILE]
    call src_path
    mov [r12 + Module.path], rax
    mov eax, [rsp + FI_FILE]
    mov [r12 + Module.file], eax
    mov al, [rsp + FI_ISLIB]
    mov [r12 + Module.is_lib], al
    mov [rsp + FI_TOPS + TP.m], r12
    xor eax, eax
    mov [rsp + FI_TOPS + TP.imports + V.data], rax
    mov [rsp + FI_TOPS + TP.imports + V.len], rax
    mov [rsp + FI_TOPS + TP.funcs + V.data], rax
    mov [rsp + FI_TOPS + TP.funcs + V.len], rax
    mov [rsp + FI_TOPS + TP.types + V.data], rax
    mov [rsp + FI_TOPS + TP.types + V.len], rax
    mov [rsp + FI_TOPS + TP.globals + V.data], rax
    mov [rsp + FI_TOPS + TP.globals + V.len], rax
    mov eax, [lex_errors]
    cmp eax, [rsp + FI_LEXB]
    jne .end
.decl:
    AT T_EOF
    je .end
    mov rdi, rbx
    mov esi, 2
    mov rdx, top_item
    lea rcx, [rsp + FI_TOPS]
    call guarded
    jmp .decl
.end:
    mov rax, [rsp + FI_TOPS + TP.imports + V.data]
    mov [r12 + Module.imports], rax
    mov eax, [rsp + FI_TOPS + TP.imports + V.len]
    mov [r12 + Module.nimports], eax
    mov rax, [rsp + FI_TOPS + TP.funcs + V.data]
    mov [r12 + Module.funcs], rax
    mov eax, [rsp + FI_TOPS + TP.funcs + V.len]
    mov [r12 + Module.nfuncs], eax
    mov rax, [rsp + FI_TOPS + TP.types + V.data]
    mov [r12 + Module.types], rax
    mov eax, [rsp + FI_TOPS + TP.types + V.len]
    mov [r12 + Module.ntypes], eax
    mov rax, [rsp + FI_TOPS + TP.globals + V.data]
    mov [r12 + Module.globals], rax
    mov eax, [rsp + FI_TOPS + TP.globals + V.len]
    mov [r12 + Module.nglobals], eax
    mov rax, r12
    FLEAVE

section .note.GNU-stack noalloc noexec nowrite progbits
