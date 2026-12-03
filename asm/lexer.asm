; lexer.asm: turns CSafe source text into tokens (replaces src/lexer.c; declarations in
; src/lexer.h).
;
; The Lexer of the C version is a stack structure that the helpers share by pointer; it
; is the same here (file-local layout Lexer_* below). Local helpers use the System V
; convention too, except the small character classifiers (is_digit, is_ident_start,
; is_ident_char, hexval), which take the character in edi, return in eax and change no
; other register.

%include "layouts.inc"
%include "macros.inc"

default rel
bits 64

extern xgrow, intern_n, error_at
extern strcmp, strlen, strtod, snprintf

global lex, tok_name, decode_char, lex_errors

; The lexer state, local to this file.
%define Lexer_file  0              ; int file
%define Lexer_p     8              ; const char *p       next unread byte
%define Lexer_end   16             ; const char *end
%define Lexer_line  24             ; int line
%define Lexer_col   28             ; int col
%define Lexer_tdata 32             ; VEC(Token) toks: data
%define Lexer_tlen  40             ;                  len
%define Lexer_tcap  44             ;                  cap
%define Lexer_size  48

; ---------------------------------------------------------------------------
; Tables. KW and PN append a string to .rodata and a pointer to it to the table that
; follows the label kw_names / punct_names (both tables must be written without any
; other .data in between).
; ---------------------------------------------------------------------------
%assign kw_count 0
%assign pn_count 0

%macro KW 1
    section .rodata
%%s: db %1, 0
    section .data
    dq %%s
    %assign kw_count kw_count+1
%endmacro

%macro PN 1
    section .rodata
%%s: db %1, 0
    section .data
    dq %%s
    %assign pn_count pn_count+1
%endmacro

section .data
align 8
kw_names:
    KW "as"
    KW "assert"
    KW "bool"
    KW "break"
    KW "byte"
    KW "case"
    KW "char"
    KW "check"
    KW "class"
    KW "continue"
    KW "decreases"
    KW "else"
    KW "ensures"
    KW "enum"
    KW "exists"
    KW "false"
    KW "fixed"
    KW "float"
    KW "for"
    KW "forall"
    KW "if"
    KW "import"
    KW "in"
    KW "int"
    KW "interface"
    KW "invariant"
    KW "lock"
    KW "map"
    KW "none"
    KW "override"
    KW "parallel"
    KW "private"
    KW "ptr"
    KW "reduce"
    KW "ref"
    KW "requires"
    KW "return"
    KW "set"
    KW "stream"
    KW "strict"
    KW "string"
    KW "struct"
    KW "super"
    KW "tail"
    KW "this"
    KW "true"
    KW "try"
    KW "var"
    KW "void"
    KW "weak"
    KW "while"
    KW "yield"
    KW "i8"
    KW "i16"
    KW "i32"
    KW "i64"
    KW "u8"
    KW "u16"
    KW "u32"
    KW "u64"
    KW "f32"
    KW "f64"
%if kw_count != K_F64 - K_AS + 1
%error "kw_names does not match the keyword tokens"
%endif

section .data
align 8
punct_names:
    PN "("
    PN ")"
    PN "{"
    PN "}"
    PN "["
    PN "]"
    PN ","
    PN ";"
    PN "."
    PN ".."
    PN ":"
    PN "?"
    PN "??"
    PN "=>"
    PN "+"
    PN "-"
    PN "*"
    PN "/"
    PN "%"
    PN "+%"
    PN "-%"
    PN "*%"
    PN "&"
    PN "|"
    PN "^"
    PN "~"
    PN "<<"
    PN ">>"
    PN "&&"
    PN "||"
    PN "!"
    PN "=="
    PN "!="
    PN "<"
    PN "<="
    PN ">"
    PN ">="
    PN "="
    PN "+="
    PN "-="
    PN "*="
    PN "/="
    PN "%="
    PN "+%="
    PN "-%="
    PN "*%="
    PN "&="
    PN "|="
    PN "^="
    PN "<<="
    PN ">>="
    PN "++"
    PN "--"
%if pn_count != T_COUNT - T_LPAREN
%error "punct_names does not match the punctuation tokens"
%endif

section .rodata
str_eof:        db "end of file", 0
str_a_name:     db "a name", 0
str_a_cap:      db "a capitalized name", 0
str_a_whole:    db "a whole number", 0
str_a_decimal:  db "a decimal number", 0
str_a_char:     db "a character", 0
str_text:       db "text", 0
str_qmark:      db "?", 0
str_empty:      db 0
str_pct_s:      db "%s", 0

msg_eol_text:   db "this text is not closed before the end of the line", 0
msg_text_open:  db "this text is not closed", 0
msg_digit:      db "this digit does not belong in the number", 0
msg_prefix:     db "a number needs digits after its prefix", 0
msg_too_large:  db "this number is too large", 0
msg_name_digit: db "a name cannot start with a digit", 0
msg_comment:    db "this comment is never closed", 0
msg_empty_char: db "an empty character", 0
msg_bad_char:   db "this character or escape is not valid", 0
msg_one_char:   db "a character holds exactly one character, between single quotes", 0
fmt_bad_char:   db "the character '%c' is not part of the language", 0
msg_bad_byte:   db "this character is not part of the language outside text and comments", 0

section .text

; ---------------------------------------------------------------------------
; Character classes
; ---------------------------------------------------------------------------

; bool is_digit(int c)                edi = c; eax = result
is_digit:
    xor eax, eax
    cmp edi, '0'
    jl .no
    cmp edi, '9'
    setle al
.no:
    ret

; bool is_ident_start(int c)          letters and underscore
is_ident_start:
    xor eax, eax
    cmp edi, '_'
    sete al
    jne .letter
    ret
.letter:
    cmp edi, 'A'
    jl .no
    cmp edi, 'Z'
    jle .yes
    cmp edi, 'a'
    jl .no
    cmp edi, 'z'
    jg .no
.yes:
    mov eax, 1
.no:
    ret

; bool is_ident_char(int c)           letters, underscore and digits
is_ident_char:
    call is_ident_start
    test eax, eax
    jne .out
    jmp is_digit
.out:
    ret

; int hexval(int c)                   edi = c; eax = value of a hexadecimal digit, else -1
hexval:
    mov eax, edi
    sub eax, '0'
    cmp eax, 9
    jbe .out
    mov eax, edi
    sub eax, 'a'
    cmp eax, 5
    jbe .letter
    mov eax, edi
    sub eax, 'A'
    cmp eax, 5
    jbe .letter
    mov eax, -1
    ret
.letter:
    add eax, 10
.out:
    ret

; ---------------------------------------------------------------------------
; const char *tok_name(Tok t)         edi = t; the text used in messages for a token kind
; ---------------------------------------------------------------------------
tok_name:
    lea rax, [str_eof]
    cmp edi, T_EOF
    je .out
    lea rax, [str_a_name]
    cmp edi, T_IDENT
    je .out
    lea rax, [str_a_cap]
    cmp edi, T_TYPENAME
    je .out
    lea rax, [str_a_whole]
    cmp edi, T_INT
    je .out
    lea rax, [str_a_decimal]
    cmp edi, T_FLOAT
    je .out
    lea rax, [str_a_char]
    cmp edi, T_CHAR
    je .out
    lea rax, [str_text]
    cmp edi, T_STRING
    je .out
    lea eax, [rdi-K_AS]               ; keywords: kw_names[t - K_AS]
    cmp eax, K_F64 - K_AS
    ja .not_kw
    lea rdx, [kw_names]
    mov rax, [rdx+rax*8]
    ret
.not_kw:
    lea eax, [rdi-T_LPAREN]           ; punctuation: punct_names[t - T_LPAREN]
    cmp eax, T_COUNT - T_LPAREN - 1
    ja .unknown
    lea rdx, [punct_names]
    mov rax, [rdx+rax*8]
    ret
.unknown:
    lea rax, [str_qmark]
.out:
    ret

; ---------------------------------------------------------------------------
; Lexer helpers
; ---------------------------------------------------------------------------

; static void adv(Lexer *lx, int n)   rdi = lx, esi = n
;   Moves n bytes forward (never past the end), keeping line and column up to date:
;   a newline starts a new line, UTF-8 continuation bytes do not count as a column.
adv:
    xor ecx, ecx                      ; i
.loop:
    cmp ecx, esi
    jge .done
    mov rax, [rdi+Lexer_p]
    cmp rax, [rdi+Lexer_end]
    jae .done
    movzx edx, byte [rax]
    cmp dl, 10
    jne .not_nl
    inc dword [rdi+Lexer_line]
    mov dword [rdi+Lexer_col], 1
    jmp .step
.not_nl:
    and edx, 0xC0
    cmp edx, 0x80
    je .step
    inc dword [rdi+Lexer_col]
.step:
    inc qword [rdi+Lexer_p]
    inc ecx
    jmp .loop
.done:
    ret

; int lex_errors: the number of mistakes in the characters reported so far.
section .data
lex_errors: dd 0
section .text

; static void lex_error(Loc loc, const char *msg)
;   rdi = loc.file | loc.line << 32, esi = loc.col, rdx = msg
;   Reports the error and counts it in lex_errors; the lexer goes on after it.
lex_error:
    sub rsp, 8
    mov rcx, rdx
    lea rdx, [str_pct_s]
    xor eax, eax
    call error_at
    inc dword [lex_errors]
    add rsp, 8
    ret

; static Token *push(Lexer *lx, Tok kind, Loc loc, const char *text, int len)
;   rdi = lx, esi = kind, rdx = loc.file | loc.line << 32, ecx = loc.col, r8 = text,
;   r9d = len. Appends a token (ival and fval zero) to lx->toks, which starts with room
;   for 8 and doubles; returns the address of the new token (the C version returns void).
;   rbx = lx; the token is built at [rsp] first.
push_tok:
    push rbp
    mov rbp, rsp
    push rbx
    sub rsp, 56                       ; the Token being built, at [rsp .. rsp+48)
    mov rbx, rdi
    mov [rsp+Token.kind], esi
    mov [rsp+Token.loc+Loc.file], rdx ; file and line in one store
    mov [rsp+Token.loc+Loc.col], ecx
    mov [rsp+Token.text], r8
    mov eax, r9d
    mov [rsp+Token.len], rax          ; len, with the padding after it cleared
    mov qword [rsp+Token.ival], 0
    mov qword [rsp+Token.fval], 0
    mov eax, [rbx+Lexer_tlen]
    cmp eax, [rbx+Lexer_tcap]
    jne .room
    mov ecx, [rbx+Lexer_tcap]         ; ncap = cap ? cap * 2 : 8
    add ecx, ecx
    jne .grow
    mov ecx, 8
.grow:
    mov [rsp+48], ecx                 ; ncap, kept across the call
    mov rdi, [rbx+Lexer_tdata]
    mov esi, [rbx+Lexer_tcap]
    imul rsi, rsi, Token_size
    mov edx, ecx
    imul rdx, rdx, Token_size
    call xgrow
    mov [rbx+Lexer_tdata], rax
    mov ecx, [rsp+48]
    mov [rbx+Lexer_tcap], ecx
.room:
    movsxd rax, dword [rbx+Lexer_tlen]
    imul rax, rax, Token_size
    add rax, [rbx+Lexer_tdata]        ; address of data[len]
    movups xmm0, [rsp]                ; data[len] = token
    movups [rax], xmm0
    movups xmm0, [rsp+16]
    movups [rax+16], xmm0
    movups xmm0, [rsp+32]
    movups [rax+32], xmm0
    inc dword [rbx+Lexer_tlen]
    mov rbx, [rbp-8]
    leave
    ret

; ---------------------------------------------------------------------------
; int64_t decode_char(const char *s, const char *end, int *advance, bool *is_byte)
;   rdi = s, rsi = end, rdx = advance, rcx = is_byte (may be NULL)
;   Decodes one escape sequence or UTF-8 character at s; stores its length in *advance
;   and returns the code point, or -1 when it is malformed. \xNN sets *is_byte.
;   r8 = i (index into s), r9 = value being built, r10d = number of digits
; ---------------------------------------------------------------------------
decode_char:
    test rcx, rcx
    je .no_flag
    mov byte [rcx], 0
.no_flag:
    movzx eax, byte [rdi]
    cmp al, '\'
    jne .plain
    lea rax, [rdi+1]
    cmp rax, rsi
    jae .bad
    mov dword [rdx], 2
    movzx eax, byte [rdi+1]
    cmp al, 'n'
    je .nl
    cmp al, 't'
    je .tab
    cmp al, 'r'
    je .cr
    cmp al, '0'
    je .zero
    cmp al, '\'
    je .same
    cmp al, '"'
    je .same
    cmp al, "'"
    je .same
    cmp al, '{'
    je .same
    cmp al, '}'
    je .same
    cmp al, 'x'
    je .hex2
    cmp al, 'u'
    je .unicode
    jmp .bad
.nl:
    mov eax, 10
    ret
.tab:
    mov eax, 9
    ret
.cr:
    mov eax, 13
    ret
.zero:
    xor eax, eax
    ret
.same:                                ; \\ \" \' \{ \} stand for themselves
    ret
.hex2:                                ; \xNN
    lea rax, [rdi+4]
    cmp rax, rsi
    ja .bad
    mov r8, rdi                       ; s; hexval takes its argument in edi
    movzx edi, byte [r8+2]
    call hexval
    test eax, eax
    js .bad
    shl eax, 4
    mov r9d, eax
    movzx edi, byte [r8+3]
    call hexval
    test eax, eax
    js .bad
    add eax, r9d
    mov dword [rdx], 4
    test rcx, rcx
    je .hex_done
    mov byte [rcx], 1
.hex_done:
    ret
.unicode:                             ; \u{H...}
    lea rax, [rdi+2]
    cmp rax, rsi
    jae .bad
    cmp byte [rdi+2], '{'
    jne .bad
    xor r9d, r9d                      ; v
    mov r8d, 3                        ; i
    xor r10d, r10d                    ; nd
.u_loop:
    lea rax, [rdi+r8]
    cmp rax, rsi
    jae .u_end
    movzx eax, byte [rax]
    cmp al, '}'
    je .u_end
    push rdi                          ; hexval needs edi
    mov edi, eax
    call hexval
    pop rdi
    test eax, eax
    js .bad
    shl r9, 4
    add r9, rax
    cmp r9, 0x10FFFF
    jg .bad
    inc r8d
    inc r10d
    jmp .u_loop
.u_end:
    lea rax, [rdi+r8]
    cmp rax, rsi
    jae .bad
    test r10d, r10d
    je .bad
    lea eax, [r8+1]
    mov [rdx], eax
    mov rax, r9
    ret
.plain:                               ; a UTF-8 encoded character
    cmp eax, 0x80
    jae .multi
    mov dword [rdx], 1
    ret
.multi:
    mov r8d, 4                        ; n: length from the lead byte
    cmp eax, 0xF0
    jae .have_n
    mov r8d, 3
    cmp eax, 0xE0
    jae .have_n
    mov r8d, 2
    cmp eax, 0xC0
    jae .have_n
    jmp .bad                          ; continuation byte or invalid lead byte
.have_n:
    movsxd r10, r8d
    lea r10, [rdi+r10]
    cmp r10, rsi
    ja .bad
    lea ecx, [r8+1]                   ; v = c & (0xFF >> (n + 1)); the count is in cl
    mov r9d, 0xFF
    shr r9d, cl
    and r9d, eax
    mov ecx, 1                        ; i
.m_loop:
    cmp ecx, r8d
    jge .m_done
    movzx eax, byte [rdi+rcx]
    mov r10d, eax
    and r10d, 0xC0
    cmp r10d, 0x80
    jne .bad
    and eax, 0x3F
    shl r9, 6
    or r9, rax
    inc ecx
    jmp .m_loop
.m_done:
    mov [rdx], r8d
    mov rax, r9
    ret
.bad:
    mov rax, -1
    ret

; ---------------------------------------------------------------------------
; static const char *skip_interp(Lexer *lx, const char *s, Loc start)
;   rdi = lx, rsi = s (just after the '{'), rdx = start.file | start.line << 32,
;   ecx = start.col. Returns the address just after the matching '}', or NULL if the
;   text is not closed (that has been reported then).
;   rbx = lx, r12 = s, r13 = start (file, line), r14d = start.col, r15d = depth
; static const char *skip_string(Lexer *lx, const char *s, Loc start)
;   the same arguments, s at the opening quote; returns the address after the closing
;   quote, or NULL as above. Interpolations may contain text again, so the two call
;   each other.
; ---------------------------------------------------------------------------
skip_interp:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14d, ecx
    mov r15d, 1
.loop:
    cmp r12, [rbx+Lexer_end]
    jae .unclosed
    movzx eax, byte [r12]
    cmp al, 10
    je .newline
    cmp al, '"'
    je .string
    cmp al, "'"
    je .char
    cmp al, '{'
    jne .not_open
    inc r15d
.not_open:
    cmp al, '}'
    jne .next
    dec r15d
    jne .next
    lea rax, [r12+1]
    jmp .out
.next:
    inc r12
    jmp .loop
.string:
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    mov ecx, r14d
    call skip_string
    test rax, rax                     ; not closed: NULL goes up
    je .out
    mov r12, rax
    jmp .loop
.char:                                ; a character literal inside the braces
    inc r12
.char_loop:
    cmp r12, [rbx+Lexer_end]
    jae .char_end
    movzx eax, byte [r12]
    cmp al, "'"
    je .char_end
    cmp al, 10
    je .char_end
    cmp al, '\'
    jne .char_step
    inc r12
.char_step:
    inc r12
    jmp .char_loop
.char_end:
    cmp r12, [rbx+Lexer_end]
    jae .loop
    inc r12
    jmp .loop
.newline:
    mov rdi, r13
    mov esi, r14d
    lea rdx, [msg_eol_text]
    call lex_error
    xor eax, eax
    jmp .out
.unclosed:
    mov rdi, r13
    mov esi, r14d
    lea rdx, [msg_text_open]
    call lex_error
    xor eax, eax
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

skip_string:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    lea r12, [rsi+1]                  ; past the opening quote
    mov r13, rdx
    mov r14d, ecx
.loop:
    cmp r12, [rbx+Lexer_end]
    jae .unclosed
    movzx eax, byte [r12]
    cmp al, 10
    je .unclosed
    cmp al, '\'
    jne .not_escape
    add r12, 2
    jmp .loop
.not_escape:
    cmp al, '{'
    jne .not_open
    mov rdi, rbx
    lea rsi, [r12+1]
    mov rdx, r13
    mov ecx, r14d
    call skip_interp
    test rax, rax                     ; not closed: NULL goes up
    je .out
    mov r12, rax
    jmp .loop
.not_open:
    cmp al, '"'
    jne .next
    lea rax, [r12+1]
    jmp .out
.next:
    inc r12
    jmp .loop
.unclosed:
    mov rdi, r13
    mov esi, r14d
    lea rdx, [msg_eol_text]
    call lex_error
    xor eax, eax
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static void skip_word(Lexer *lx, const char *s, const char *q)
;   rdi = lx, rsi = s, rdx = q. After a mistake in a number, the rest of the word goes
;   with it: q moves past the name characters, then adv(lx, q - s).
;   r8 = lx while the word is scanned
skip_word:
    mov r8, rdi
.loop:
    cmp rdx, [r8+Lexer_end]
    jae .done
    movzx edi, byte [rdx]
    call is_ident_char
    test eax, eax
    je .done
    inc rdx
    jmp .loop
.done:
    mov rdi, r8
    mov rax, rdx
    sub rax, rsi
    mov esi, eax
    jmp adv

; ---------------------------------------------------------------------------
; static void lex_number(Lexer *lx)   rdi = lx; lx->p is at the first digit.
;   Lexes 0x.. / 0b.. integers, decimal integers and decimal floats (underscores
;   allowed), pushes the token and moves past it.
;   rbx = lx, r12 = s (start of the number), r13 = v (integer value), r14 = q (end of the
;   number), r15d = overflow flag
; ---------------------------------------------------------------------------
LN_LOC   equ -56                      ; Loc loc (12 bytes)
LN_BASE  equ -60                      ; int base
LN_ND    equ -64                      ; digit count; later the length of buf
LN_FLOAT equ -68                      ; bool is_float
LN_BUF   equ -592                     ; char buf[512]

lex_number:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 552
    mov rbx, rdi
    mov eax, [rbx+Lexer_file]         ; Loc loc = here(lx)
    mov [rbp+LN_LOC+Loc.file], eax
    mov eax, [rbx+Lexer_line]
    mov [rbp+LN_LOC+Loc.line], eax
    mov eax, [rbx+Lexer_col]
    mov [rbp+LN_LOC+Loc.col], eax
    mov r12, [rbx+Lexer_p]
    xor r13d, r13d
    xor r15d, r15d
    cmp byte [r12], '0'               ; a prefix: 0x 0X 0b 0B
    jne .decimal
    lea rax, [r12+1]
    cmp rax, [rbx+Lexer_end]
    jae .decimal
    movzx eax, byte [r12+1]
    mov dword [rbp+LN_BASE], 16
    cmp al, 'x'
    je .prefixed
    cmp al, 'X'
    je .prefixed
    mov dword [rbp+LN_BASE], 2
    cmp al, 'b'
    je .prefixed
    cmp al, 'B'
    jne .decimal
.prefixed:
    lea r14, [r12+2]
    mov dword [rbp+LN_ND], 0
.pdigit:
    cmp r14, [rbx+Lexer_end]
    jae .pdone
    movzx edi, byte [r14]
    cmp edi, '_'
    je .pnext
    call hexval
    test eax, eax
    js .pdone                         ; not a digit: the number ends here
    cmp eax, [rbp+LN_BASE]
    jl .pok
    call is_ident_char                ; a digit too big for the base, or a letter
    test eax, eax
    je .pdone
    mov rdi, [rbp+LN_LOC]
    mov esi, [rbp+LN_LOC+Loc.col]
    lea rdx, [msg_digit]
    call lex_error
    jmp .skip_word
.pok:
    mov esi, eax                      ; d
    mov rax, -1                       ; overflow if v > (UINT64_MAX - d) / base
    sub rax, rsi
    mov ecx, [rbp+LN_BASE]
    xor edx, edx
    div rcx
    cmp r13, rax
    jbe .no_overflow
    mov r15d, 1
.no_overflow:
    imul r13, rcx                     ; v = v * base + d
    add r13, rsi
    inc dword [rbp+LN_ND]
.pnext:
    inc r14
    jmp .pdigit
.pdone:
    cmp dword [rbp+LN_ND], 0
    jne .have_digits
    mov rdi, [rbp+LN_LOC]
    mov esi, [rbp+LN_LOC+Loc.col]
    lea rdx, [msg_prefix]
    call lex_error
    jmp .skip_word
.have_digits:
    test r15d, r15d
    je .int_token
    mov rdi, [rbp+LN_LOC]
    mov esi, [rbp+LN_LOC+Loc.col]
    lea rdx, [msg_too_large]
    call lex_error
    jmp .int_token
.decimal:
    mov r14, r12                      ; q = s; digits and underscores
.int_part:
    cmp r14, [rbx+Lexer_end]
    jae .int_done
    movzx edi, byte [r14]
    cmp edi, '_'
    je .int_next
    call is_digit
    test eax, eax
    je .int_done
.int_next:
    inc r14
    jmp .int_part
.int_done:
    mov dword [rbp+LN_FLOAT], 0
    lea rax, [r14+1]                  ; a fraction: '.' followed by a digit
    cmp rax, [rbx+Lexer_end]
    jae .no_fraction
    cmp byte [r14], '.'
    jne .no_fraction
    movzx edi, byte [r14+1]
    call is_digit
    test eax, eax
    je .no_fraction
    mov dword [rbp+LN_FLOAT], 1
    inc r14
.frac_part:
    cmp r14, [rbx+Lexer_end]
    jae .no_fraction
    movzx edi, byte [r14]
    cmp edi, '_'
    je .frac_next
    call is_digit
    test eax, eax
    je .no_fraction
.frac_next:
    inc r14
    jmp .frac_part
.no_fraction:
    cmp r14, [rbx+Lexer_end]          ; an exponent: e or E, optional sign, digits
    jae .no_exponent
    movzx eax, byte [r14]
    cmp al, 'e'
    je .exponent
    cmp al, 'E'
    jne .no_exponent
.exponent:
    lea r8, [r14+1]                   ; r
    cmp r8, [rbx+Lexer_end]
    jae .no_sign
    movzx eax, byte [r8]
    cmp al, '+'
    je .sign
    cmp al, '-'
    jne .no_sign
.sign:
    inc r8
.no_sign:
    cmp r8, [rbx+Lexer_end]
    jae .no_exponent
    movzx edi, byte [r8]
    call is_digit
    test eax, eax
    je .no_exponent
    mov dword [rbp+LN_FLOAT], 1
.exp_digits:
    inc r8
    cmp r8, [rbx+Lexer_end]
    jae .exp_done
    movzx edi, byte [r8]
    call is_digit
    test eax, eax
    jne .exp_digits
.exp_done:
    mov r14, r8
.no_exponent:
    cmp r14, [rbx+Lexer_end]          ; "12abc" is an error
    jae .ends_clean
    movzx edi, byte [r14]
    call is_ident_start
    test eax, eax
    je .ends_clean
    mov rdi, [rbp+LN_LOC]
    mov esi, [rbp+LN_LOC+Loc.col]
    lea rdx, [msg_name_digit]
    call lex_error
    jmp .skip_word
.ends_clean:
    xor ecx, ecx                      ; buf = the text without underscores, n bytes
    mov rsi, r12
.copy:
    cmp rsi, r14
    jae .copied
    cmp ecx, 510
    jge .copied
    movzx eax, byte [rsi]
    inc rsi
    cmp al, '_'
    je .copy
    mov [rbp+LN_BUF+rcx], al
    inc ecx
    jmp .copy
.copied:
    mov byte [rbp+LN_BUF+rcx], 0
    mov [rbp+LN_ND], ecx
    cmp dword [rbp+LN_FLOAT], 0
    je .integer
    mov rdi, rbx                      ; push(T_FLOAT), fval = strtod(buf, NULL)
    mov esi, T_FLOAT
    mov rdx, [rbp+LN_LOC]
    mov ecx, [rbp+LN_LOC+Loc.col]
    mov r8, r12
    mov r9, r14
    sub r9, r12
    call push_tok
    mov r13, rax
    lea rdi, [rbp+LN_BUF]
    xor esi, esi
    ccall strtod
    movsd [r13+Token.fval], xmm0
    jmp .advance
.integer:
    xor r13d, r13d                    ; v = 0
    xor ecx, ecx                      ; i
    mov r9d, [rbp+LN_ND]
.dec_loop:
    cmp ecx, r9d
    jge .dec_done
    movsx esi, byte [rbp+LN_BUF+rcx]
    sub esi, '0'
    movsxd rsi, esi                   ; d, as a uint64_t
    mov rax, -1                       ; overflow if v > (UINT64_MAX - d) / 10
    sub rax, rsi
    xor edx, edx
    mov r10d, 10
    div r10
    cmp r13, rax
    jbe .dec_ok
    mov r15d, 1
.dec_ok:
    imul r13, r13, 10
    add r13, rsi
    inc ecx
    jmp .dec_loop
.dec_done:
    test r15d, r15d
    je .int_token
    mov rdi, [rbp+LN_LOC]
    mov esi, [rbp+LN_LOC+Loc.col]
    lea rdx, [msg_too_large]
    call lex_error
.int_token:                           ; push(T_INT), ival = v
    mov rdi, rbx
    mov esi, T_INT
    mov rdx, [rbp+LN_LOC]
    mov ecx, [rbp+LN_LOC+Loc.col]
    mov r8, r12
    mov r9, r14
    sub r9, r12
    call push_tok
    mov [rax+Token.ival], r13
.advance:
    mov rdi, rbx                      ; adv(lx, q - s)
    mov esi, r14d
    sub esi, r12d
    call adv
    jmp .out
.skip_word:                           ; after a mistake: skip_word(lx, s, q); return
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r14
    call skip_word
.out:
    add rsp, 552
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; ---------------------------------------------------------------------------
; TokenList lex(int file, const char *text, size_t len, int line, int col)
;   edi = file, rsi = text, rdx = len, ecx = line, r8d = col. Returns the tokens in
;   rax (data) and rdx (len), ending with T_EOF.
;   rbx = lx (the Lexer, in this frame), r12 = s (start of the current token),
;   r13d = c (its first byte), r14, r15 = scratch that survive calls
; ---------------------------------------------------------------------------
LX_L     equ -96                      ; Lexer L
LX_LOC   equ -112                     ; Loc loc (also the start of a comment)
LX_A     equ -116                     ; int a (length of a character literal's body)
LX_ISB   equ -120                     ; bool is_byte
LX_BEST  equ -124                     ; Tok best
LX_MSG   equ -208                     ; char msg[80]

lex:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 168
    lea rbx, [rbp+LX_L]
    mov [rbx+Lexer_file], edi
    mov [rbx+Lexer_p], rsi
    add rdx, rsi
    mov [rbx+Lexer_end], rdx
    mov [rbx+Lexer_line], ecx
    mov [rbx+Lexer_col], r8d
    mov qword [rbx+Lexer_tdata], 0
    mov qword [rbx+Lexer_tlen], 0     ; len and cap
.token:
.blanks:                              ; skip blanks and comments
    mov rax, [rbx+Lexer_p]
    cmp rax, [rbx+Lexer_end]
    jae .at_token
    movzx ecx, byte [rax]
    cmp cl, ' '
    je .blank
    cmp cl, 9
    je .blank
    cmp cl, 13
    je .blank
    cmp cl, 10
    je .blank
    cmp cl, '/'
    jne .at_token
    lea rdx, [rax+1]
    cmp rdx, [rbx+Lexer_end]
    jae .at_token
    cmp byte [rax+1], '/'
    je .line_comment
    cmp byte [rax+1], '*'
    je .block_comment
    jmp .at_token
.blank:
    mov rdi, rbx
    mov esi, 1
    call adv
    jmp .blanks
.line_comment:
    mov rax, [rbx+Lexer_p]
    cmp rax, [rbx+Lexer_end]
    jae .blanks
    cmp byte [rax], 10
    je .blanks
    mov rdi, rbx
    mov esi, 1
    call adv
    jmp .line_comment
.block_comment:
    mov eax, [rbx+Lexer_file]         ; start = here(lx)
    mov [rbp+LX_LOC+Loc.file], eax
    mov eax, [rbx+Lexer_line]
    mov [rbp+LX_LOC+Loc.line], eax
    mov eax, [rbx+Lexer_col]
    mov [rbp+LX_LOC+Loc.col], eax
    mov r14d, 1                       ; depth
    mov rdi, rbx
    mov esi, 2
    call adv
.comment_loop:
    test r14d, r14d
    jle .blanks
    mov rax, [rbx+Lexer_p]
    lea rcx, [rax+1]
    cmp rcx, [rbx+Lexer_end]
    jb .comment_in
    mov rdi, [rbp+LX_LOC]
    mov esi, [rbp+LX_LOC+Loc.col]
    lea rdx, [msg_comment]
    call lex_error
    mov rax, [rbx+Lexer_end]          ; lx->p = lx->end
    mov [rbx+Lexer_p], rax
    jmp .blanks
.comment_in:
    movzx edx, byte [rax]
    movzx ecx, byte [rax+1]
    cmp dl, '/'
    jne .not_open
    cmp cl, '*'
    jne .not_open
    inc r14d
    jmp .comment_two
.not_open:
    cmp dl, '*'
    jne .comment_one
    cmp cl, '/'
    jne .comment_one
    dec r14d
.comment_two:
    mov rdi, rbx
    mov esi, 2
    call adv
    jmp .comment_loop
.comment_one:
    mov rdi, rbx
    mov esi, 1
    call adv
    jmp .comment_loop

.at_token:
    mov eax, [rbx+Lexer_file]         ; Loc loc = here(lx)
    mov [rbp+LX_LOC+Loc.file], eax
    mov eax, [rbx+Lexer_line]
    mov [rbp+LX_LOC+Loc.line], eax
    mov eax, [rbx+Lexer_col]
    mov [rbp+LX_LOC+Loc.col], eax
    mov r12, [rbx+Lexer_p]
    cmp r12, [rbx+Lexer_end]
    jb .some
    mov rdi, rbx                      ; push(lx, T_EOF, loc, "", 0); done
    mov esi, T_EOF
    mov rdx, [rbp+LX_LOC]
    mov ecx, [rbp+LX_LOC+Loc.col]
    lea r8, [str_empty]
    xor r9d, r9d
    call push_tok
    mov rax, [rbx+Lexer_tdata]
    mov edx, [rbx+Lexer_tlen]
    add rsp, 168
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

.some:
    movzx r13d, byte [r12]            ; c
    mov edi, r13d
    call is_ident_start
    test eax, eax
    je .not_ident
    mov r14, r12                      ; q: end of the name
.name_loop:
    cmp r14, [rbx+Lexer_end]
    jae .name_end
    movzx edi, byte [r14]
    call is_ident_char
    test eax, eax
    je .name_end
    inc r14
    jmp .name_loop
.name_end:
    sub r14, r12                      ; n
    mov rdi, r12
    mov rsi, r14
    call intern_n
    mov r15, rax                      ; name
    mov esi, T_IDENT
    lea eax, [r13-'A']
    cmp eax, 'Z' - 'A'
    ja .keyword_scan
    mov esi, T_TYPENAME               ; capitalized: never a keyword
    jmp .push_name
.keyword_scan:
    mov [rbp+LX_BEST], esi
    xor esi, esi                      ; i; kind = K_AS + i on a match
    lea rdx, [kw_names]
.kw_loop:
    cmp esi, K_F64 - K_AS + 1
    jge .kw_none
    mov [rbp+LX_A], esi
    mov rdi, [rdx+rsi*8]
    mov rsi, r15
    call strcmp
    mov esi, [rbp+LX_A]
    lea rdx, [kw_names]
    test eax, eax
    je .kw_found
    inc esi
    jmp .kw_loop
.kw_found:
    add esi, K_AS
    jmp .push_name
.kw_none:
    mov esi, [rbp+LX_BEST]
.push_name:
    mov rdi, rbx                      ; push(lx, kind, loc, name, n)
    mov rdx, [rbp+LX_LOC]
    mov ecx, [rbp+LX_LOC+Loc.col]
    mov r8, r15
    mov r9d, r14d
    call push_tok
    mov rdi, rbx                      ; adv(lx, n)
    mov esi, r14d
    call adv
    jmp .token

.not_ident:
    mov edi, r13d
    call is_digit
    test eax, eax
    je .not_number
    mov rdi, rbx
    call lex_number
    jmp .token

.not_number:
    cmp r13d, '"'
    jne .not_string
    mov rdi, rbx                      ; e = skip_string(lx, s, loc)
    mov rsi, r12
    mov rdx, [rbp+LX_LOC]
    mov ecx, [rbp+LX_LOC+Loc.col]
    call skip_string
    test rax, rax                     ; not closed: the rest of the line goes with it
    je .skip_line
    mov r14, rax
    sub r14, r12                      ; e - s
    mov rdi, rbx                      ; push(lx, T_STRING, loc, s + 1, e - s - 2)
    mov esi, T_STRING
    mov rdx, [rbp+LX_LOC]
    mov ecx, [rbp+LX_LOC+Loc.col]
    lea r8, [r12+1]
    lea r9d, [r14-2]
    call push_tok
    mov rdi, rbx
    mov esi, r14d
    call adv
    jmp .token

.not_string:
    cmp r13d, "'"
    jne .punctuation
    mov dword [rbp+LX_A], 0
    lea rax, [r12+1]
    cmp rax, [rbx+Lexer_end]
    jae .empty_char
    cmp byte [r12+1], "'"
    je .empty_char
    cmp byte [r12+1], 10
    je .empty_char
    mov dword [rbp+LX_ISB], 0
    lea rdi, [r12+1]                  ; v = decode_char(s + 1, end, &a, &is_byte)
    mov rsi, [rbx+Lexer_end]
    lea rdx, [rbp+LX_A]
    lea rcx, [rbp+LX_ISB]
    call decode_char
    mov r14, rax                      ; v
    test rax, rax
    jns .char_decoded
    lea rdx, [msg_bad_char]
    jmp .bad_char
.char_decoded:
    movsxd rcx, dword [rbp+LX_A]
    lea rdx, [r12+rcx+1]              ; s + 1 + a: where the closing quote must be
    cmp rdx, [rbx+Lexer_end]
    jae .not_one
    cmp byte [rdx], "'"
    je .one_char
.not_one:
    lea rdx, [msg_one_char]
    jmp .bad_char
.one_char:
    mov rdi, rbx                      ; push(lx, T_CHAR, loc, s, a + 2), ival = v
    mov esi, T_CHAR
    mov rdx, [rbp+LX_LOC]
    mov ecx, [rbp+LX_LOC+Loc.col]
    mov r8, r12
    mov r9d, [rbp+LX_A]
    add r9d, 2
    call push_tok
    mov [rax+Token.ival], r14
    mov rdi, rbx
    mov esi, [rbp+LX_A]
    add esi, 2
    call adv
    jmp .token
.empty_char:
    lea rdx, [msg_empty_char]
.bad_char:                            ; rdx = the message. The quotes after it on this
    mov rdi, [rbp+LX_LOC]             ; line cannot be paired: the rest of the line
    mov esi, [rbp+LX_LOC+Loc.col]     ; goes with it
    call lex_error
.skip_line:                           ; while (p < end && *p != '\n') adv(lx, 1)
    mov rax, [rbx+Lexer_p]
    cmp rax, [rbx+Lexer_end]
    jae .token
    cmp byte [rax], 10
    je .token
    mov rdi, rbx
    mov esi, 1
    call adv
    jmp .skip_line

.punctuation:                         ; the longest punctuation text that matches
    xor r15d, r15d                    ; bestlen
    xor r14d, r14d                    ; index into punct_names
    mov dword [rbp+LX_BEST], T_EOF
    lea r8, [punct_names]
.punct_loop:
    cmp r14d, T_COUNT - T_LPAREN
    jge .punct_done
    mov rsi, [r8+r14*8]               ; pn
    xor ecx, ecx                      ; n = strlen(pn)
.pn_len:
    cmp byte [rsi+rcx], 0
    je .pn_len_done
    inc ecx
    jmp .pn_len
.pn_len_done:
    cmp ecx, r15d                     ; only a longer match can win
    jle .punct_next
    movsxd rdx, ecx
    lea rax, [r12+rdx]
    cmp rax, [rbx+Lexer_end]          ; and the text must fit
    ja .punct_next
    xor edi, edi
.pn_cmp:
    cmp edi, ecx
    jge .pn_match
    movzx eax, byte [rsi+rdi]
    cmp al, [r12+rdi]
    jne .punct_next
    inc edi
    jmp .pn_cmp
.pn_match:
    mov r15d, ecx
    lea eax, [r14+T_LPAREN]
    mov [rbp+LX_BEST], eax
.punct_next:
    inc r14d
    jmp .punct_loop
.punct_done:
    test r15d, r15d
    jne .punct_push
    cmp r13d, 32                      ; no punctuation matches: describe the character
    jl .unprintable
    cmp r13d, 127
    jge .unprintable
    lea rdi, [rbp+LX_MSG]
    mov esi, 80
    lea rdx, [fmt_bad_char]
    mov ecx, r13d
    xor eax, eax
    ccall snprintf
    jmp .report
.unprintable:
    lea rdi, [rbp+LX_MSG]
    mov esi, 80
    lea rdx, [msg_bad_byte]
    xor eax, eax
    ccall snprintf
.report:
    mov rdi, [rbp+LX_LOC]
    mov esi, [rbp+LX_LOC+Loc.col]
    lea rdx, [rbp+LX_MSG]
    call lex_error
    mov esi, 1                        ; n: one message for a run of the same character,
    mov rax, [rbx+Lexer_end]          ; or of characters outside ASCII
    cmp r13d, 0x80
    jae .run_high
.run_same:
    lea rcx, [r12+rsi]
    cmp rcx, rax
    jae .run_done
    cmp [rcx], r13b
    jne .run_done
    inc esi
    jmp .run_same
.run_high:
    lea rcx, [r12+rsi]
    cmp rcx, rax
    jae .run_done
    cmp byte [rcx], 0x80
    jb .run_done
    inc esi
    jmp .run_high
.run_done:
    mov rdi, rbx                      ; adv(lx, n)
    call adv
    jmp .token
.punct_push:
    mov rdi, rbx                      ; push(lx, best, loc, s, bestlen)
    mov esi, [rbp+LX_BEST]
    mov rdx, [rbp+LX_LOC]
    mov ecx, [rbp+LX_LOC+Loc.col]
    mov r8, r12
    mov r9d, r15d
    call push_tok
    mov rdi, rbx
    mov esi, r15d
    call adv
    jmp .token

section .note.GNU-stack noexec
