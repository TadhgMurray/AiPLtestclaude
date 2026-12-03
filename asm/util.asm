; util.asm: shared helpers of the CSafe compiler (replaces src/util.c; declarations in
; src/util.h): memory arena, interning, string builder, source files and messages.
;
; Notation: "rbx = b" in a comment means that register holds that C variable.
; Local helpers (sb_need, vreport, show_source, ...) are not global.

%include "layouts.inc"
%include "macros.inc"

default rel
bits 64

extern calloc, malloc, free, memcpy, memcmp, strlen, fopen, fclose, fseek, ftell, fread
extern fprintf, vfprintf, vsnprintf, fputc, fputs, exit, atexit, stderr
extern strcmp, strcasecmp, strcspn, getenv, isatty

global xalloc, xgrow, xstrndup, xfmt, intern, intern_n
global sb_putc, sb_puts, sb_putn, sb_printf, sb_str
global src_add, src_path, src_text, read_file
global error_at, warn_at, note_at, fatal, show_warnings
global error_count, warning_count, quiet_warnings, message_color, message_json
global near_start, near_try, near_word, near_help

; File-local structure layouts (the C ones are private to util.c).
%define InternEnt_s     0          ; const char *s
%define InternEnt_n     8          ; size_t n
%define InternEnt_next  16         ; struct InternEnt *next
%define InternEnt_size  24
%define INTERN_BUCKETS  8192
%define SrcFile_path    0          ; const char *path
%define SrcFile_text    8          ; const char *text
%define SrcFile_size    16
%define ARENA_CHUNK     (1 << 20)
%define Seen_loc        0          ; Loc loc: a place a message was given for
%define Seen_text       16         ; const char *text: the message, interned
%define Seen_size       24
%define NEAR_MAX        40         ; names longer than this are not compared

; ---------------------------------------------------------------------------
; Tables. OP and OTHER append their strings to .rodata and pointers to them to the
; table that follows the label mark_ops / other_names (each table must be written
; without any other .data in between).
; ---------------------------------------------------------------------------
%assign other_count 0

%macro OP 1
    section .rodata
%%s: db %1, 0
    section .data
    dq %%s
%endmacro

%macro OTHER 2
    section .rodata
%%from: db %1, 0
%%to:   db %2, 0
    section .data
    dq %%from, %%to
    %assign other_count other_count+1
%endmacro

section .data
align 8
; The operators of more than one character, longest first: the marker under a place
; covers the whole operator (mark_width). Ends with NULL.
mark_ops:
    OP "<<="
    OP ">>="
    OP "+%="
    OP "-%="
    OP "*%="
    OP "=="
    OP "!="
    OP "<="
    OP ">="
    OP "&&"
    OP "||"
    OP "+="
    OP "-="
    OP "*="
    OP "/="
    OP "%="
    OP "&="
    OP "|="
    OP "^="
    OP "<<"
    OP ">>"
    OP "+%"
    OP "-%"
    OP "*%"
    OP "++"
    OP "--"
    OP "=>"
    OP ".."
    OP "??"
    dq 0

; What people coming from other languages write, and what it is called here:
; const char *other_names[][2], other_count pairs.
other_names:
    OTHER "length", "len"
    OTHER "size", "len"
    OTHER "count", "len"
    OTHER "strlen", "len"
    OTHER "println", "print"
    OTHER "printf", "print"
    OTHER "puts", "print"
    OTHER "echo", "print"
    OTHER "input", "read_line"
    OTHER "readline", "read_line"
    OTHER "getline", "read_line"
    OTHER "gets", "read_line"
    OTHER "atoi", "parse_int"
    OTHER "stoi", "parse_int"
    OTHER "parseInt", "parse_int"
    OTHER "to_int", "parse_int"
    OTHER "atof", "parse_float"
    OTHER "stof", "parse_float"
    OTHER "parseFloat", "parse_float"
    OTHER "to_float", "parse_float"
    OTHER "append", "push"
    OTHER "push_back", "push"
    OTHER "add", "push"
    OTHER "pop_back", "pop"
    OTHER "has", "contains"
    OTHER "includes", "contains"
    OTHER "has_key", "contains"
    OTHER "erase", "remove"
    OTHER "delete", "remove"
    OTHER "discard", "remove"
    OTHER "erase", "remove_at"
    OTHER "delete", "remove_at"
    OTHER "remove", "remove_at"
    OTHER "indexOf", "index_of"
    OTHER "index", "index_of"
    OTHER "find", "index_of"
    OTHER "indexOf", "find"
    OTHER "index", "find"
    OTHER "front", "first"
    OTHER "head", "first"
    OTHER "back", "last"
    OTHER "toUpperCase", "upper"
    OTHER "toupper", "upper"
    OTHER "to_upper", "upper"
    OTHER "uppercase", "upper"
    OTHER "toLowerCase", "lower"
    OTHER "tolower", "lower"
    OTHER "to_lower", "lower"
    OTHER "lowercase", "lower"
    OTHER "strip", "trim"
    OTHER "startsWith", "starts_with"
    OTHER "startswith", "starts_with"
    OTHER "endsWith", "ends_with"
    OTHER "endswith", "ends_with"
    OTHER "fold", "reduce"
    OTHER "forEach", "map"
    OTHER "String", "string"
    OTHER "str", "string"
    OTHER "Int", "int"
    OTHER "Integer", "int"
    OTHER "integer", "int"
    OTHER "long", "int"
    OTHER "Float", "float"
    OTHER "Double", "float"
    OTHER "double", "float"
    OTHER "Bool", "bool"
    OTHER "Boolean", "bool"
    OTHER "boolean", "bool"
    OTHER "Char", "char"
    OTHER "Byte", "byte"
    OTHER "Void", "void"
    OTHER "short", "i16"
    OTHER "unsigned", "u64"
    OTHER "size_t", "int"
    OTHER "int8_t", "i8"
    OTHER "int16_t", "i16"
    OTHER "int32_t", "i32"
    OTHER "int64_t", "int"
    OTHER "uint8_t", "u8"
    OTHER "uint16_t", "u16"
    OTHER "uint32_t", "u32"
    OTHER "uint64_t", "u64"
    OTHER "null", "none"
    OTHER "nil", "none"
    OTHER "None", "none"
    OTHER "Null", "none"
    OTHER "Nil", "none"
    OTHER "nullptr", "none"
    OTHER "NULL", "none"
    OTHER "True", "true"
    OTHER "False", "false"
    OTHER "TRUE", "true"
    OTHER "FALSE", "false"
    OTHER "self", "this"

section .rodata
str_oom:        db "csafe: out of memory", 10, 0
str_rb:         db "rb", 0
str_qmark:      db "?", 0
str_empty:      db 0
; messages: the kinds, and what decides on colour
str_error:      db "error", 0
str_warning:    db "warning", 0
str_note:       db "note", 0
str_help:       db "help", 0
str_help_colon: db "help: ", 0
str_note_colon: db "note: ", 0
str_csafe:      db "csafe: ", 0
str_nl:         db 10, 0
str_s:          db "s", 0
str_term:       db "TERM", 0
str_no_color:   db "NO_COLOR", 0
str_dumb:       db "dumb", 0
; the colours (paint gives "" in their place when colour is off)
c_reset:        db 27, "[0m", 0
c_bold:         db 27, "[1m", 0
c_edge:         db 27, "[1;34m", 0
c_error:        db 27, "[1;31m", 0
c_warning:      db 27, "[1;33m", 0
c_help:         db 27, "[1;32m", 0
c_other:        db 27, "[1;36m", 0
; messages as text
f_where:        db "%s%s:%d:%d: %s", 0
f_nowhere:      db "%scsafe: %s", 0
f_head:         db "%s%s:%s %s%.*s%s", 10, 0
f_edge:         db "%s%*s |%s", 10, 0
f_source:       db "%s%*d |%s %.*s", 10, 0
f_under:        db "%s%*s |%s ", 0
f_line:         db "%s", 10, 0
f_extra:        db "%s%*s =%s ", 0
f_extra_kind:   db "%s%s%s%.*s", 10, 0
f_extra_plain:  db "%.*s", 10, 0
f_summary:      db 10, "%scsafe: %d error%s%s", 10, 0
str_toomany:    db 10, "csafe: too many errors, giving up", 10, 0
; messages as JSON (NASM leaves a backslash between double quotes as it is)
f_json_kind:    db '{"kind":"%s",', 0
j_file:         db '"file":', 0
f_json_place:   db ',"line":%d,"column":%d,"width":%d,"message":', 0
j_help:         db ',"lines":[', 0
j_notes:        db '],"notes":[', 0
j_close:        db "]}", 10, 0
j_stopped:      db '{"kind":"stopped","message":"too many errors, giving up"}', 10, 0
j_fatal:        db '{"kind":"fatal",', 0
j_fatal_end:    db ',"lines":[],"notes":[', 0
j_newline:      db "\n", 0
j_tab:          db "\t", 0
f_json_u:       db "\u%04x", 0
; the closest name
f_near_other:   db 10, "help: `%s` is called `%s` in CSafe", 0
f_near_mean:    db 10, "help: did you mean `%s`?", 0

section .data
arena_cur:      dq 0               ; next free byte of the current arena chunk
arena_left:     dq 0               ; bytes left in it
error_count:    dd 0
warning_count:  dd 0
message_color:  dd 0               ; 0: colour when writing to a terminal, 1: always, 2: never
use_color:      dd -1              ; what paint decided: 1 or 0; -1 before the first message
quiet_warnings: db 0
message_json:   db 0               ; one JSON object per message instead of text

section .bss
align 8
intern_tab:     resq INTERN_BUCKETS  ; heads of the intern hash chains
srcs_data:      resq 1               ; VEC(SrcFile): data, len, cap
srcs_len:       resd 1
srcs_cap:       resd 1
held:           resb SB_size         ; SB: the warnings so far
json:           resb SB_size         ; SB: the message being put together, in JSON mode
seen_data:      resq 1               ; VEC(Seen): data, len, cap
seen_len:       resd 1
seen_cap:       resd 1
near_name:      resq 1               ; the name that was not found (NULL: no search going on)
near_best:      resq 1               ; the closest name allowed there so far, or NULL
near_best_d:    resd 1               ; how far away it is
shown_errors:   resd 1               ; errors printed (error_count also counts repeated ones)
last_hidden:    resb 1               ; the last message was not printed, so its notes are not either
last_warning:   resb 1               ; the last message was a warning, so its notes wait with it
at_exit_set:    resb 1               ; messages_end has been registered with atexit
near_other:     resb 1               ; the best match is another language's name for the same thing

section .text

; ---------------------------------------------------------------------------
; Memory arena
; ---------------------------------------------------------------------------

; void *xalloc(size_t n)          rdi = n; returns zero-filled memory, 16-byte granular
;   rbx = n rounded up to 16, r12 = size of the chunk to allocate
xalloc:
    push rbx
    push r12
    push r13
    add rdi, 15
    and rdi, -16
    mov rbx, rdi
    cmp rbx, [arena_left]
    jbe .have
    mov r12, ARENA_CHUNK              ; chunk = n > 1 MiB ? n : 1 MiB
    cmp rbx, r12
    cmova r12, rbx
    mov edi, 1
    mov rsi, r12
    ccall calloc
    mov [arena_cur], rax
    test rax, rax
    jne .got
    mov rdi, [rel stderr]
    lea rsi, [str_oom]
    xor eax, eax
    ccall fprintf
    mov edi, 2
    ccall exit
.got:
    mov [arena_left], r12
.have:
    mov rax, [arena_cur]              ; p = arena_cur; arena_cur += n; arena_left -= n
    lea rdx, [rax+rbx]
    mov [arena_cur], rdx
    sub [arena_left], rbx
    pop r13
    pop r12
    pop rbx
    ret

; void *xgrow(void *p, size_t oldn, size_t newn)     rdi = p, rsi = oldn, rdx = newn
;   a fresh arena block of newn bytes holding a copy of the old contents
;   rbx = p, r12 = oldn, r13 = q
xgrow:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rdx
    call xalloc
    mov r13, rax
    test rbx, rbx
    je .done
    test r12, r12
    je .done
    mov rdi, r13
    mov rsi, rbx
    mov rdx, r12
    ccall memcpy
.done:
    mov rax, r13
    pop r13
    pop r12
    pop rbx
    ret

; char *xstrndup(const char *s, size_t n)            rdi = s, rsi = n
;   rbx = s, r12 = n, r13 = p
xstrndup:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    lea rdi, [rsi+1]
    call xalloc
    mov r13, rax
    mov rdi, rax
    mov rsi, rbx
    mov rdx, r12
    ccall memcpy
    mov byte [r13+r12], 0
    mov rax, r13
    pop r13
    pop r12
    pop rbx
    ret

; char *xfmt(const char *fmt, ...)                   rdi = fmt, variadic
;   [rbp+VA_REGS] = fmt, ap = the unnamed arguments, ap2 = a copy of it,
;   [rbp+VA_LOCAL1] = n + 1, [rbp+VA_LOCAL2] = p
xfmt:
    VA_SAVE 1
    VA_COPY
    xor edi, edi                      ; n = vsnprintf(NULL, 0, fmt, ap)
    xor esi, esi
    mov rdx, [rbp+VA_REGS]
    lea rcx, [rbp+VA_AP]
    ccall vsnprintf
    movsxd rax, eax
    inc rax
    mov [rbp+VA_LOCAL1], rax
    mov rdi, rax
    call xalloc                       ; p = xalloc(n + 1)
    mov [rbp+VA_LOCAL2], rax
    mov rdi, rax                      ; vsnprintf(p, n + 1, fmt, ap2)
    mov rsi, [rbp+VA_LOCAL1]
    mov rdx, [rbp+VA_REGS]
    lea rcx, [rbp+VA_AP2]
    ccall vsnprintf
    mov rax, [rbp+VA_LOCAL2]
    leave
    ret

; ---------------------------------------------------------------------------
; Interning
; ---------------------------------------------------------------------------

; const char *intern_n(const char *s, size_t n)      rdi = s, rsi = n
;   FNV-1a over the bytes picks one of 8192 chains; the chain is searched for an
;   entry of the same length and text, otherwise a new entry is pushed on its head.
;   rbx = s, r12 = n, r13 = address of the bucket, r14 = e
intern_n:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    mov rax, 1469598103934665603      ; h = FNV offset basis
    mov r8, 1099511628211             ; FNV prime
    xor ecx, ecx                      ; i
.hash:
    cmp rcx, r12
    jae .hashed
    movzx edx, byte [rbx+rcx]
    xor rax, rdx
    imul rax, r8
    inc rcx
    jmp .hash
.hashed:
    and eax, INTERN_BUCKETS - 1       ; h % INTERN_BUCKETS
    lea rdx, [intern_tab]
    lea r13, [rdx+rax*8]
    mov r14, [r13]
.search:
    test r14, r14
    je .create
    cmp [r14+InternEnt_n], r12
    jne .next
    mov rdi, [r14+InternEnt_s]
    mov rsi, rbx
    mov rdx, r12
    ccall memcmp
    test eax, eax
    jne .next
    mov rax, [r14+InternEnt_s]
    jmp .out
.next:
    mov r14, [r14+InternEnt_next]
    jmp .search
.create:
    mov edi, InternEnt_size
    call xalloc
    mov r14, rax                      ; e = xalloc(sizeof *e)
    mov rdi, rbx
    mov rsi, r12
    call xstrndup
    mov [r14+InternEnt_s], rax
    mov [r14+InternEnt_n], r12
    mov rdx, [r13]
    mov [r14+InternEnt_next], rdx
    mov [r13], r14
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; const char *intern(const char *s)                  rdi = s
intern:
    push rdi
    ccall strlen
    mov rsi, rax
    pop rdi
    jmp intern_n

; ---------------------------------------------------------------------------
; String builder (SB: data, len, cap)
; ---------------------------------------------------------------------------

; static void sb_need(SB *b, size_t extra)           rdi = b, rsi = extra
;   Makes room for extra more bytes and the terminating NUL; the capacity starts at
;   256 and doubles until it is large enough.
;   rbx = b, r12 = needed size, r13 = new capacity, r14 = new block, r15 = old block
sb_need:
    mov rax, [rdi+SB.len]
    add rax, rsi
    inc rax                           ; len + extra + 1
    cmp rax, [rdi+SB.cap]
    jbe .enough
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rax
    mov r13, [rbx+SB.cap]
    add r13, r13                      ; cap ? cap * 2 : 256
    jne .double
    mov r13d, 256
.double:
    cmp r13, r12                      ; while (ncap < needed) ncap *= 2
    jae .sized
    add r13, r13
    jmp .double
.sized:
    mov rdi, r13
    ccall malloc
    mov r14, rax
    test rax, rax
    jne .have
    mov rdi, [rel stderr]
    lea rsi, [str_oom]
    xor eax, eax
    ccall fprintf
    mov edi, 2
    ccall exit
.have:
    mov r15, [rbx+SB.data]
    test r15, r15
    je .install
    mov rdi, r14
    mov rsi, r15
    mov rdx, [rbx+SB.len]
    ccall memcpy
    mov rdi, r15
    ccall free
.install:
    mov [rbx+SB.data], r14
    mov [rbx+SB.cap], r13
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
.enough:
    ret

; void sb_putc(SB *b, char c)                        rdi = b, sil = c
;   rbx = b, r12b = c
sb_putc:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12d, esi
    mov esi, 1
    call sb_need
    mov rax, [rbx+SB.len]
    mov rdx, [rbx+SB.data]
    mov [rdx+rax], r12b
    inc rax
    mov [rbx+SB.len], rax
    mov byte [rdx+rax], 0
    pop r13
    pop r12
    pop rbx
    ret

; void sb_putn(SB *b, const char *s, size_t n)       rdi = b, rsi = s, rdx = n
;   rbx = b, r12 = s, r13 = n
sb_putn:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rsi, rdx
    call sb_need
    mov rdi, [rbx+SB.data]
    add rdi, [rbx+SB.len]
    mov rsi, r12
    mov rdx, r13
    ccall memcpy
    mov rax, [rbx+SB.len]
    add rax, r13
    mov [rbx+SB.len], rax
    mov rdx, [rbx+SB.data]
    mov byte [rdx+rax], 0
    pop r13
    pop r12
    pop rbx
    ret

; void sb_puts(SB *b, const char *s)                 rdi = b, rsi = s
;   rbx = b, r12 = s
sb_puts:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rsi
    ccall strlen
    mov rdi, rbx
    mov rsi, r12
    mov rdx, rax
    call sb_putn
    pop r13
    pop r12
    pop rbx
    ret

; void sb_printf(SB *b, const char *fmt, ...)        rdi = b, rsi = fmt, variadic
;   [rbp+VA_REGS] = b, [rbp+VA_REGS+8] = fmt, [rbp+VA_LOCAL1] = n
sb_printf:
    VA_SAVE 2
    VA_COPY
    xor edi, edi                      ; n = vsnprintf(NULL, 0, fmt, ap)
    xor esi, esi
    mov rdx, [rbp+VA_REGS+8]
    lea rcx, [rbp+VA_AP]
    ccall vsnprintf
    movsxd rax, eax
    mov [rbp+VA_LOCAL1], rax
    mov rdi, [rbp+VA_REGS]            ; sb_need(b, n)
    mov rsi, rax
    call sb_need
    mov rax, [rbp+VA_REGS]            ; vsnprintf(b->data + b->len, n + 1, fmt, ap2)
    mov rdi, [rax+SB.data]
    add rdi, [rax+SB.len]
    mov rsi, [rbp+VA_LOCAL1]
    inc rsi
    mov rdx, [rbp+VA_REGS+8]
    lea rcx, [rbp+VA_AP2]
    ccall vsnprintf
    mov rax, [rbp+VA_REGS]            ; b->len += n
    mov rdx, [rbp+VA_LOCAL1]
    add [rax+SB.len], rdx
    leave
    ret

; char *sb_str(SB *b)                                rdi = b; NUL-terminated contents
sb_str:
    push rbx
    mov rbx, rdi
    xor esi, esi
    call sb_need
    mov rax, [rbx+SB.data]
    mov rdx, [rbx+SB.len]
    mov byte [rax+rdx], 0
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Source files
; ---------------------------------------------------------------------------

; int src_add(const char *path, const char *text)    rdi = path, rsi = text
;   Appends {intern(path), text} to the table (capacity 8, then doubling, grown with
;   xgrow); returns its index.   rbx = interned path, r12 = text, r13d = new capacity
src_add:
    push rbx
    push r12
    push r13
    mov r12, rsi
    call intern
    mov rbx, rax
    mov eax, [srcs_len]
    cmp eax, [srcs_cap]
    jne .room
    mov r13d, [srcs_cap]              ; ncap = cap ? cap * 2 : 8
    add r13d, r13d
    jne .grow
    mov r13d, 8
.grow:
    mov rdi, [srcs_data]
    mov esi, [srcs_cap]
    shl rsi, 4                        ; sizeof(SrcFile) * cap
    mov edx, r13d
    shl rdx, 4                        ; sizeof(SrcFile) * ncap
    call xgrow
    mov [srcs_data], rax
    mov [srcs_cap], r13d
.room:
    movsxd rax, dword [srcs_len]
    shl rax, 4
    add rax, [srcs_data]
    mov [rax+SrcFile_path], rbx
    mov [rax+SrcFile_text], r12
    mov eax, [srcs_len]
    inc eax
    mov [srcs_len], eax
    dec eax                           ; index of the new entry
    pop r13
    pop r12
    pop rbx
    ret

; const char *src_path(int file)                     edi = file; "?" when out of range
src_path:
    lea rax, [str_qmark]
    test edi, edi
    js .out
    cmp edi, [srcs_len]
    jge .out
    mov eax, edi
    shl rax, 4
    add rax, [srcs_data]
    mov rax, [rax+SrcFile_path]
.out:
    ret

; const char *src_text(int file)                     edi = file; "" when out of range
src_text:
    lea rax, [str_empty]
    test edi, edi
    js .out
    cmp edi, [srcs_len]
    jge .out
    mov eax, edi
    shl rax, 4
    add rax, [srcs_data]
    mov rax, [rax+SrcFile_text]
.out:
    ret

; char *read_file(const char *path)                  rdi = path; NULL if unreadable
;   rbx = FILE *f, r12 = size, r13 = buffer, r14 = bytes read
read_file:
    push rbx
    push r12
    push r13
    push r14
    push r15
    lea rsi, [str_rb]
    ccall fopen
    mov rbx, rax
    test rax, rax
    je .fail
    mov rdi, rbx                      ; fseek(f, 0, SEEK_END)
    xor esi, esi
    mov edx, 2
    ccall fseek
    mov rdi, rbx
    ccall ftell
    mov r12, rax
    mov rdi, rbx                      ; fseek(f, 0, SEEK_SET)
    xor esi, esi
    xor edx, edx
    ccall fseek
    test r12, r12
    jns .sized
    mov rdi, rbx
    ccall fclose
    jmp .fail
.sized:
    lea rdi, [r12+1]
    call xalloc
    mov r13, rax
    mov rdi, rax                      ; got = fread(buf, 1, n, f)
    mov esi, 1
    mov rdx, r12
    mov rcx, rbx
    ccall fread
    mov r14, rax
    mov rdi, rbx
    ccall fclose
    mov byte [r13+r14], 0
    mov rax, r13
    jmp .out
.fail:
    xor eax, eax
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Messages
;
; A message is a headline, the line of source it is about with a marker under the
; problem, and any number of extra lines. The text handed to error_at or warn_at may
; hold several lines: the first is the headline, and each later one ("help: ..." or
; "note: ...") is printed under the source line. note_at adds a second place to the
; message before it. Warnings are held back and printed only if there is no error.
;
; A Loc (12 bytes) is passed in two registers: file in the low half and line in the
; high half of the first, col in the low half of the second.
; ---------------------------------------------------------------------------

; static const char *paint(const char *code)         rdi = code
;   The escape sequence itself when messages are coloured, "" when they are not. The
;   first call decides: --color always, or --color auto with text messages going to a
;   terminal, NO_COLOR not set and TERM not "dumb".
;   rbx = code, r12 = term, r13d = the decision
paint:
    cmp dword [use_color], 0
    jl .decide
.decided:
    lea rax, [str_empty]
    cmp dword [use_color], 0
    cmovne rax, rdi
    ret
.decide:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    lea rdi, [str_term]
    ccall getenv
    mov r12, rax
    mov r13d, 1
    mov eax, [message_color]
    cmp eax, 1
    je .set
    xor r13d, r13d
    test eax, eax
    jne .set
    cmp byte [message_json], 0
    jne .set
    mov edi, 2
    ccall isatty
    test eax, eax
    je .set
    lea rdi, [str_no_color]
    ccall getenv
    test rax, rax
    jne .set
    test r12, r12
    je .colour
    mov rdi, r12
    lea rsi, [str_dumb]
    ccall strcmp
    test eax, eax
    je .set
.colour:
    mov r13d, 1
.set:
    mov [use_color], r13d
    mov rdi, rbx
    pop r13
    pop r12
    pop rbx
    jmp .decided

; static const char *kind_color(const char *kind)    rdi = kind
;   The colour of "error", "warning", "help" and anything else (told apart by the
;   first letter), through paint.
kind_color:
    movzx eax, byte [rdi]
    lea rdi, [c_error]
    cmp al, 'e'
    je paint
    lea rdi, [c_warning]
    cmp al, 'w'
    je paint
    lea rdi, [c_help]
    cmp al, 'h'
    je paint
    lea rdi, [c_other]
    jmp paint

; static bool source_line(Loc loc, const char **start, const char **end)
;   rdi = loc.file | loc.line << 32, esi = loc.col, rdx = start, rcx = end
;   The line of source a place is on. False if the place has no line.
;   ebx = loc.line, r12 = start, r13 = end, rax = t then e, ecx = line
source_line:
    push rbx
    push r12
    push r13
    mov rax, rdi
    shr rax, 32
    test eax, eax
    jle .none
    mov ebx, eax
    mov r12, rdx
    mov r13, rcx
    call src_text                     ; edi still holds loc.file
    mov ecx, 1
.skip:                                ; walk to the start of line loc.line
    movzx edx, byte [rax]
    test dl, dl
    je .skipped
    cmp ecx, ebx
    jge .skipped
    cmp dl, 10
    jne .not_nl
    inc ecx
.not_nl:
    inc rax
    jmp .skip
.skipped:
    cmp ecx, ebx
    jne .none
    mov [r12], rax
.eol:                                 ; and on to its end
    movzx edx, byte [rax]
    test dl, dl
    je .found
    cmp dl, 10
    je .found
    inc rax
    jmp .eol
.found:
    mov [r13], rax
    mov eax, 1
    jmp .out
.none:
    xor eax, eax
.out:
    pop r13
    pop r12
    pop rbx
    ret

; static bool word_char(char c)                      dil = c; al = 1 or 0
;   Letters, digits, '_' and every byte of a character outside ASCII.
;   Changes no register but rax.
word_char:
    movzx eax, dil
    test al, 0x80
    jne .yes
    cmp al, '_'
    je .yes
    sub al, '0'
    cmp al, 9
    jbe .yes
    sub al, 'A' - '0'
    cmp al, 25
    jbe .yes
    sub al, 'a' - 'A'
    cmp al, 25
    jbe .yes
    xor eax, eax
    ret
.yes:
    mov eax, 1
    ret

; static int mark_width(const char *p, const char *e)        rdi = p, rsi = e
;   How many characters the marker under a place covers: the whole word, number, text
;   or operator that starts at p (e = the end of the line).
;   rbx = p, r12 = e, r13 = q (the end of what is marked), r14 = place in mark_ops,
;   r15 = the operator there, then its length
mark_width:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    mov eax, 1
    cmp rbx, r12
    jae .out
    mov r13, rbx
    movzx eax, byte [rbx]
    lea ecx, [rax-'0']
    cmp ecx, 9
    ja .not_number
.number:                              ; a number: word characters, a '.' before a digit, and
    cmp r13, r12                      ; the sign of an exponent, as in 1.5e-3
    jae .count
    movzx edi, byte [r13]
    call word_char
    test al, al
    jne .number_next
    lea rax, [r13+1]                  ; q + 1 < e && q[1] is a digit
    cmp rax, r12
    jae .count
    movzx eax, byte [r13+1]
    sub eax, '0'
    cmp eax, 9
    ja .count
    movzx eax, byte [r13]
    cmp al, '.'
    je .number_next
    cmp al, '-'
    je .number_sign
    cmp al, '+'
    jne .count
.number_sign:
    movzx eax, byte [r13-1]           ; q[-1] == 'e' || q[-1] == 'E'
    or al, 0x20
    cmp al, 'e'
    jne .count
    cmp byte [rbx], '0'               ; but not in a number that starts 0x or 0X
    jne .number_next
    lea rax, [rbx+1]
    cmp rax, r12
    jae .number_next
    movzx eax, byte [rbx+1]
    or al, 0x20
    cmp al, 'x'
    je .count
.number_next:
    inc r13
    jmp .number
.not_number:
    mov edi, eax
    call word_char
    test al, al
    je .not_word
.word:
    cmp r13, r12
    jae .count
    movzx edi, byte [r13]
    call word_char
    test al, al
    je .count
    inc r13
    jmp .word
.not_word:
    movzx eax, byte [rbx]             ; al = *p
    cmp al, '"'
    je .text
    cmp al, 39                        ; '\''
    jne .operator
.text:                                ; a text: up to and with the closing quote
    inc r13
.text_next:
    cmp r13, r12
    jae .count
    movzx ecx, byte [r13]
    cmp cl, al
    je .text_closed
    cmp cl, '\'
    jne .text_step
    lea rdx, [r13+1]
    cmp rdx, r12
    jae .text_step
    inc r13                           ; the character after a backslash is skipped
.text_step:
    inc r13
    jmp .text_next
.text_closed:
    inc r13
    jmp .count
.operator:                            ; one character, or a longer operator of mark_ops
    inc r13
    lea r14, [mark_ops]
.op_next:
    mov r15, [r14]
    test r15, r15
    je .count
    mov rdi, r15
    ccall strlen
    mov rdx, r12
    sub rdx, rbx
    cmp rdx, rax                      ; (size_t)(e - p) >= n
    jb .op_step
    mov rdi, rbx
    mov rsi, r15
    mov rdx, rax
    mov r15, rax
    ccall memcmp
    test eax, eax
    jne .op_step
    lea r13, [rbx+r15]
    jmp .count
.op_step:
    add r14, 8
    jmp .op_next
.count:                               ; n = characters (not bytes) in p .. q
    xor eax, eax
.count_next:
    cmp rbx, r13
    jae .counted
    movzx ecx, byte [rbx]
    and ecx, 0xC0
    cmp ecx, 0x80
    je .count_step
    inc eax
.count_step:
    inc rbx
    jmp .count_next
.counted:
    test eax, eax
    jg .out
    mov eax, 1
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static const char *mark_start(Loc loc, const char *t, const char *e)
;   rdi = loc.file | loc.line << 32, esi = loc.col, rdx = t, rcx = e
;   The byte a place's column points at. The column counts characters, not bytes.
;   rax = t, edx = i
mark_start:
    mov rax, rdx
    mov edx, 1
.next:
    cmp edx, esi
    jge .out
    cmp rax, rcx
    jae .out
    inc rax
.rest:                                ; over the other bytes of the same character
    cmp rax, rcx
    jae .step
    movzx edi, byte [rax]
    and edi, 0xC0
    cmp edi, 0x80
    jne .step
    inc rax
    jmp .rest
.step:
    inc edx
    jmp .next
.out:
    ret

; static int show_source(SB *o, Loc loc, const char *kind)
;   rdi = o, rsi = loc.file | loc.line << 32, edx = loc.col, rcx = kind
;   The source line with its number, and the marker under it. Returns the width of
;   the left edge.
;   rbx = o, r12 = loc (file, line), then p and k, r13d = col, r14 = kind, r15d = w
%define SS_t      -48                 ; const char *t: start of the line
%define SS_e      -56                 ; const char *e: its end
%define SS_m      -64                 ; const char *m: where the marker starts
%define SS_edge   -72                 ; C_EDGE
%define SS_reset  -80                 ; C_RESET
show_source:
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
    mov r13d, edx
    mov r14, rcx
    mov r15d, 1
    mov rdi, r12
    mov esi, r13d
    lea rdx, [rbp+SS_t]
    lea rcx, [rbp+SS_e]
    call source_line
    test al, al
    je .out
    mov rax, r12                      ; one more column for every further digit of the line number
    shr rax, 32
    mov ecx, 10
.digits:
    cmp eax, 10
    jl .measured
    inc r15d
    xor edx, edx
    div ecx
    jmp .digits
.measured:
    lea rdi, [c_edge]
    call paint
    mov [rbp+SS_edge], rax
    lea rdi, [c_reset]
    call paint
    mov [rbp+SS_reset], rax
    mov rdi, rbx                      ; sb_printf(o, "%s%*s |%s\n", C_EDGE, w, "", C_RESET)
    lea rsi, [f_edge]
    mov rdx, [rbp+SS_edge]
    mov ecx, r15d
    lea r8, [str_empty]
    mov r9, [rbp+SS_reset]
    xor eax, eax
    call sb_printf
    mov rax, [rbp+SS_t]               ; sb_printf(o, "%s%*d |%s %.*s\n", C_EDGE, w, loc.line,
    push rax                          ;           C_RESET, (int)(e - t), t)
    mov rdx, [rbp+SS_e]
    sub rdx, rax
    push rdx
    mov rdi, rbx
    lea rsi, [f_source]
    mov rdx, [rbp+SS_edge]
    mov ecx, r15d
    mov r8, r12
    shr r8, 32
    mov r9, [rbp+SS_reset]
    xor eax, eax
    call sb_printf
    add rsp, 16
    mov rdi, rbx                      ; sb_printf(o, "%s%*s |%s ", C_EDGE, w, "", C_RESET)
    lea rsi, [f_under]
    mov rdx, [rbp+SS_edge]
    mov ecx, r15d
    lea r8, [str_empty]
    mov r9, [rbp+SS_reset]
    xor eax, eax
    call sb_printf
    mov rdi, r12                      ; m = mark_start(loc, t, e)
    mov esi, r13d
    mov rdx, [rbp+SS_t]
    mov rcx, [rbp+SS_e]
    call mark_start
    mov [rbp+SS_m], rax
    mov r12, [rbp+SS_t]               ; for (p = t; p < m; p++)
.pad:
    cmp r12, [rbp+SS_m]
    jae .padded
    movzx eax, byte [r12]
    cmp al, 9
    jne .not_tab
    mov rdi, rbx                      ; tabs stay tabs so the marker lines up
    mov esi, 9
    call sb_putc
    jmp .pad_step
.not_tab:
    and eax, 0xC0                     ; one blank for a character, however many bytes
    cmp eax, 0x80
    je .pad_step
    mov rdi, rbx
    mov esi, ' '
    call sb_putc
.pad_step:
    inc r12
    jmp .pad
.padded:
    mov rdi, r14
    call kind_color
    mov rdi, rbx
    mov rsi, rax
    call sb_puts
    mov rdi, [rbp+SS_m]               ; for (k = mark_width(m, e); k > 0; k--)
    mov rsi, [rbp+SS_e]
    call mark_width
    mov r12d, eax
.marker:
    test r12d, r12d
    jle .marked
    mov rdi, rbx
    mov esi, '^'
    call sb_putc
    dec r12d
    jmp .marker
.marked:
    mov rdi, rbx                      ; sb_printf(o, "%s\n", C_RESET)
    lea rsi, [f_line]
    mov rdx, [rbp+SS_reset]
    xor eax, eax
    call sb_printf
.out:
    mov eax, r15d
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static void show_extra(SB *o, int w, const char *line, size_t n)
;   rdi = o, esi = w, rdx = line, rcx = n
;   An extra line of a message. The word of a "help: ..." or "note: ..." line is coloured.
;   rbx = o, r12d = w, then C_RESET, r13 = line, r14 = n, r15 = kind ("help", "note" or NULL),
;   [rsp] = C_EDGE
show_extra:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 16
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov r14, rcx
    xor r15d, r15d
    cmp r14, 6
    jbe .kind_known
    mov rdi, r13
    lea rsi, [str_help_colon]
    mov edx, 6
    ccall memcmp
    lea r15, [str_help]
    test eax, eax
    je .kind_known
    mov rdi, r13
    lea rsi, [str_note_colon]
    mov edx, 6
    ccall memcmp
    lea r15, [str_note]
    test eax, eax
    je .kind_known
    xor r15d, r15d
.kind_known:
    lea rdi, [c_edge]                 ; sb_printf(o, "%s%*s =%s ", C_EDGE, w, "", C_RESET)
    call paint
    mov [rsp], rax
    lea rdi, [c_reset]
    call paint
    mov rdi, rbx
    lea rsi, [f_extra]
    mov rdx, [rsp]
    mov ecx, r12d
    lea r8, [str_empty]
    mov r9, rax
    mov r12, rax
    xor eax, eax
    call sb_printf
    test r15, r15
    je .plain
    mov rdi, r15                      ; sb_printf(o, "%s%s%s%.*s\n", kind_color(kind), kind,
    call kind_color                   ;           C_RESET, (int)n - 4, line + 4)
    mov rdx, rax
    sub rsp, 8
    lea rax, [r13+4]
    push rax
    mov rdi, rbx
    lea rsi, [f_extra_kind]
    mov rcx, r15
    mov r8, r12
    lea r9d, [r14-4]
    xor eax, eax
    call sb_printf
    add rsp, 16
    jmp .out
.plain:
    mov rdi, rbx                      ; sb_printf(o, "%.*s\n", (int)n, line)
    lea rsi, [f_extra_plain]
    mov edx, r14d
    mov rcx, r13
    xor eax, eax
    call sb_printf
.out:
    add rsp, 16
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static void json_text(const char *s, size_t n)     rdi = s, rsi = n
;   Appends the n bytes at s to the JSON message as a JSON string.
;   rbx = s, r12 = n, r13 = i
json_text:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    xor r13d, r13d
    lea rdi, [json]
    mov esi, '"'
    call sb_putc
.next:
    cmp r13, r12
    jae .done
    movzx esi, byte [rbx+r13]
    inc r13
    cmp esi, '"'
    je .escaped
    cmp esi, '\'
    je .escaped
    cmp esi, 10
    je .newline
    cmp esi, 9
    je .tab
    cmp esi, 0x20
    jb .control
    lea rdi, [json]
    call sb_putc
    jmp .next
.escaped:                             ; a backslash before '"' and '\'
    lea rdi, [json]
    mov esi, '\'
    call sb_putc
    lea rdi, [json]
    movzx esi, byte [rbx+r13-1]
    call sb_putc
    jmp .next
.newline:
    lea rdi, [json]
    lea rsi, [j_newline]
    call sb_puts
    jmp .next
.tab:
    lea rdi, [json]
    lea rsi, [j_tab]
    call sb_puts
    jmp .next
.control:                             ; sb_printf(&json, "\\u%04x", c)
    mov edx, esi
    lea rdi, [json]
    lea rsi, [f_json_u]
    xor eax, eax
    call sb_printf
    jmp .next
.done:
    lea rdi, [json]
    mov esi, '"'
    call sb_putc
    pop r13
    pop r12
    pop rbx
    ret

; static void json_place(Loc loc)         rdi = loc.file | loc.line << 32, esi = loc.col
;   Appends "file", "line", "column" and "width" of a place to the JSON message, and
;   the key of the message text that follows.
;   rbx = loc (file, line), r12d = col, r13d = width, r14 = path,
;   [rbp-40] = t, [rbp-48] = e: the line of source
json_place:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 16
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
    lea rdx, [rbp-40]
    lea rcx, [rbp-48]
    call source_line
    test al, al
    je .measured
    mov rdi, rbx                      ; width = mark_width(mark_start(loc, t, e), e)
    mov esi, r12d
    mov rdx, [rbp-40]
    mov rcx, [rbp-48]
    call mark_start
    mov rdi, rax
    mov rsi, [rbp-48]
    call mark_width
    mov r13d, eax
.measured:
    lea r14, [str_empty]              ; path = loc.line > 0 ? src_path(loc.file) : ""
    mov rax, rbx
    shr rax, 32
    test eax, eax
    jle .have_path
    mov edi, ebx
    call src_path
    mov r14, rax
.have_path:
    lea rdi, [json]
    lea rsi, [j_file]
    call sb_puts
    mov rdi, r14
    ccall strlen
    mov rdi, r14
    mov rsi, rax
    call json_text
    mov rdx, rbx                      ; line and column, or 0 and 0 without a line
    shr rdx, 32
    mov ecx, r12d
    test edx, edx
    jg .place
    xor edx, edx
    xor ecx, ecx
.place:
    lea rdi, [json]
    lea rsi, [f_json_place]
    mov r8d, r13d
    xor eax, eax
    call sb_printf
    lea rsp, [rbp-32]
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static void json_end(void)
;   Closes the JSON message being put together and prints it, or holds it if it is a
;   warning.
json_end:
    cmp qword [json+SB.len], 0
    je .out
    sub rsp, 8
    lea rdi, [json]
    lea rsi, [j_close]
    call sb_puts
    lea rdi, [json]
    call sb_str
    cmp byte [last_warning], 0
    je .print
    lea rdi, [held]
    mov rsi, rax
    call sb_puts
    jmp .printed
.print:
    mov rdi, rax
    mov rsi, [rel stderr]
    ccall fputs
.printed:
    mov qword [json+SB.len], 0
    add rsp, 8
.out:
    ret

; void show_warnings(void)
;   Prints the warnings held back so far, unless an error was printed: then they would
;   only be in the way. Called once the program has been checked, and again when the
;   compiler exits.
show_warnings:
    sub rsp, 8
    cmp byte [message_json], 0
    je .held
    call json_end
.held:
    cmp qword [held+SB.len], 0
    je .clear
    cmp dword [shown_errors], 0
    jne .clear
    lea rdi, [held]
    call sb_str
    mov rdi, rax
    mov rsi, [rel stderr]
    ccall fputs
.clear:
    mov qword [held+SB.len], 0
    add rsp, 8
    ret

; static void messages_end(void)
;   The exit handler (registered by the first message): the warnings still held, then
;   "csafe: N error(s)" when errors were printed as text.
;   rbx = C_BOLD
messages_end:
    push rbx
    call show_warnings
    cmp dword [shown_errors], 0
    je .out
    cmp byte [message_json], 0
    jne .out
    lea rdi, [c_bold]
    call paint
    mov rbx, rax
    lea rdi, [c_reset]
    call paint
    mov r9, rax
    lea r8, [str_empty]               ; "" for one error, "s" for more
    lea rax, [str_s]
    cmp dword [shown_errors], 1
    cmovne r8, rax
    mov rdi, [rel stderr]
    lea rsi, [f_summary]
    mov rdx, rbx
    mov ecx, [shown_errors]
    xor eax, eax
    ccall fprintf
.out:
    pop rbx
    ret

; static char *xvfmt(const char *fmt, va_list ap)    rdi = fmt, rsi = ap
;   The formatted text, in the arena.
;   rbx = fmt, r12 = n + 1, r13 = ap, then p, [rbp-48 .. rbp-25] = ap2 (a copy of ap)
xvfmt:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    sub rsp, 40
    mov rbx, rdi
    mov r13, rsi
    mov rax, [rsi]                    ; va_copy(ap2, ap)
    mov [rbp-48], rax
    mov rax, [rsi+8]
    mov [rbp-40], rax
    mov rax, [rsi+16]
    mov [rbp-32], rax
    xor edi, edi                      ; n = vsnprintf(NULL, 0, fmt, ap)
    xor esi, esi
    mov rdx, rbx
    mov rcx, r13
    ccall vsnprintf
    movsxd r12, eax
    inc r12
    mov rdi, r12
    call xalloc                       ; p = xalloc(n + 1)
    mov r13, rax
    mov rdi, rax                      ; vsnprintf(p, n + 1, fmt, ap2)
    mov rsi, r12
    mov rdx, rbx
    lea rcx, [rbp-48]
    ccall vsnprintf
    mov rax, r13
    lea rsp, [rbp-24]
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; static bool vreport(Loc loc, const char *kind, const char *fmt, va_list ap)
;   rdi = loc.file | loc.line << 32, esi = loc.col, rdx = kind, rcx = fmt, r8 = ap
;   Puts one message together and prints or holds it. False if the same message was
;   already given for the same place.
;   rbx = loc (file, line), r12d = col, r13 = kind, r14 = msg, then p (the extra lines),
;   r15 = head (length of the headline), then n (length of an extra line)
%define VR_o        -64               ; SB o: the message as text (24 bytes)
%define VR_key      -72               ; const char *key: the interned message
%define VR_w        -72               ; int w: width of the left edge (after key is done with)
%define VR_is_note  -80               ; bool is_note
%define VR_bold     -88               ; C_BOLD
%define VR_reset    -96               ; C_RESET
vreport:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 72
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov rdi, rcx                      ; msg = xvfmt(fmt, ap)
    mov rsi, r8
    call xvfmt
    mov r14, rax
    cmp byte [r13], 'n'
    sete byte [rbp+VR_is_note]
    cmp byte [at_exit_set], 0
    jne .registered
    mov byte [at_exit_set], 1
    lea rdi, [messages_end]
    ccall atexit
.registered:
    cmp byte [rbp+VR_is_note], 0
    jne .fresh
    mov rdi, r14                      ; key = intern(msg)
    call intern
    mov [rbp+VR_key], rax
    mov rdx, [seen_data]              ; rdx = s = &seen.data[i], ecx = i
    xor ecx, ecx
.seen_next:
    cmp ecx, [seen_len]
    jge .remember
    cmp [rdx+Seen_text], rax
    jne .seen_step
    cmp [rdx+Seen_loc+Loc.file], rbx  ; file and line at once
    jne .seen_step
    cmp [rdx+Seen_loc+Loc.col], r12d
    jne .seen_step
    xor eax, eax                      ; said before: return false
    jmp .out
.seen_step:
    add rdx, Seen_size
    inc ecx
    jmp .seen_next
.remember:                            ; vec_push(seen, (Seen){ loc, key })
    mov eax, [seen_len]
    cmp eax, [seen_cap]
    jne .room
    mov r15d, [seen_cap]              ; ncap = cap ? cap * 2 : 8
    add r15d, r15d
    jne .grow
    mov r15d, 8
.grow:
    mov rdi, [seen_data]
    mov esi, [seen_cap]
    imul rsi, rsi, Seen_size
    mov edx, r15d
    imul rdx, rdx, Seen_size
    call xgrow
    mov [seen_data], rax
    mov [seen_cap], r15d
.room:
    movsxd rax, dword [seen_len]
    imul rax, rax, Seen_size
    add rax, [seen_data]
    mov [rax+Seen_loc+Loc.file], rbx
    mov [rax+Seen_loc+Loc.col], r12d
    mov rdx, [rbp+VR_key]
    mov [rax+Seen_text], rdx
    inc dword [seen_len]
.fresh:
    mov rdi, r14                      ; head = strcspn(msg, "\n")
    lea rsi, [str_nl]
    ccall strcspn
    mov r15, rax
    cmp byte [message_json], 0
    je .text

    ; as JSON: {"kind":K, place, "message":M, "lines":[...], "notes":[{place, "message":M}, ...]}
    cmp byte [rbp+VR_is_note], 0
    jne .json_note
    call json_end                     ; the message before this one is complete
    cmp byte [r13], 'w'
    sete byte [last_warning]
    lea rdi, [json]                   ; sb_printf(&json, "{\"kind\":\"%s\",", kind)
    lea rsi, [f_json_kind]
    mov rdx, r13
    xor eax, eax
    call sb_printf
    jmp .json_where
.json_note:
    mov rax, [json+SB.len]            ; a note without a message to belong to: return false
    test rax, rax
    je .out
    mov rdx, [json+SB.data]
    cmp byte [rdx+rax-1], '['
    je .json_open
    lea rdi, [json]
    mov esi, ','
    call sb_putc
.json_open:
    lea rdi, [json]
    mov esi, '{'
    call sb_putc
.json_where:
    mov rdi, rbx
    mov esi, r12d
    call json_place
    mov rdi, r14
    mov rsi, r15
    call json_text
    cmp byte [rbp+VR_is_note], 0
    je .json_help
    lea rdi, [json]
    mov esi, '}'
    call sb_putc
    mov eax, 1
    jmp .out
.json_help:
    lea rdi, [json]
    lea rsi, [j_help]
    call sb_puts
    lea rbx, [r14+r15+1]              ; rbx = msg + head + 1: where the first extra line starts
    add r14, r15                      ; p = msg + head
.json_extra:
    cmp byte [r14], 0
    je .json_extras_done
    inc r14
    mov rdi, r14                      ; n = strcspn(p, "\n")
    lea rsi, [str_nl]
    ccall strcspn
    mov r15, rax
    cmp r14, rbx
    je .json_first
    lea rdi, [json]
    mov esi, ','
    call sb_putc
.json_first:
    mov rdi, r14
    mov rsi, r15
    call json_text
    add r14, r15
    jmp .json_extra
.json_extras_done:
    lea rdi, [json]
    lea rsi, [j_notes]
    call sb_puts
    mov eax, 1
    jmp .out

    ; as text
.text:
    cmp byte [rbp+VR_is_note], 0
    jne .start
    cmp byte [r13], 'w'
    sete byte [last_warning]
.start:
    xor eax, eax                      ; SB o = {0}
    mov [rbp+VR_o+SB.data], rax
    mov [rbp+VR_o+SB.len], rax
    mov [rbp+VR_o+SB.cap], rax
    cmp byte [rbp+VR_is_note], 0      ; an empty line between messages of the same stream
    jne .no_gap
    cmp byte [last_warning], 0
    je .gap_errors
    cmp qword [held+SB.len], 0
    je .no_gap
    jmp .gap
.gap_errors:
    cmp dword [shown_errors], 0
    je .no_gap
.gap:
    lea rdi, [rbp+VR_o]
    mov esi, 10
    call sb_putc
.no_gap:
    lea rdi, [c_bold]
    call paint
    mov [rbp+VR_bold], rax
    lea rdi, [c_reset]
    call paint
    mov [rbp+VR_reset], rax
    mov rax, rbx
    shr rax, 32
    test eax, eax
    jle .nowhere
    mov edi, ebx                      ; sb_printf(&o, "%s%s:%d:%d: %s", C_BOLD, src_path(loc.file),
    call src_path                     ;           loc.line, loc.col, C_RESET)
    mov rcx, rax
    sub rsp, 8
    push qword [rbp+VR_reset]
    lea rdi, [rbp+VR_o]
    lea rsi, [f_where]
    mov rdx, [rbp+VR_bold]
    mov r8, rbx
    shr r8, 32
    mov r9d, r12d
    xor eax, eax
    call sb_printf
    add rsp, 16
    jmp .headline
.nowhere:
    lea rdi, [rbp+VR_o]               ; sb_printf(&o, "%scsafe: %s", C_BOLD, C_RESET)
    lea rsi, [f_nowhere]
    mov rdx, [rbp+VR_bold]
    mov rcx, [rbp+VR_reset]
    xor eax, eax
    call sb_printf
.headline:
    mov rdi, r13                      ; sb_printf(&o, "%s%s:%s %s%.*s%s\n", kind_color(kind), kind,
    call kind_color                   ;           C_RESET, C_BOLD, (int)head, msg, C_RESET)
    mov rdx, rax
    sub rsp, 8
    push qword [rbp+VR_reset]
    push r14
    push r15
    lea rdi, [rbp+VR_o]
    lea rsi, [f_head]
    mov rcx, r13
    mov r8, [rbp+VR_reset]
    mov r9, [rbp+VR_bold]
    xor eax, eax
    call sb_printf
    add rsp, 32
    lea rdi, [rbp+VR_o]               ; w = show_source(&o, loc, kind)
    mov rsi, rbx
    mov edx, r12d
    mov rcx, r13
    call show_source
    mov [rbp+VR_w], eax
    add r14, r15                      ; p = msg + head
.extra:
    cmp byte [r14], 0
    je .extras_done
    inc r14
    mov rdi, r14                      ; n = strcspn(p, "\n")
    lea rsi, [str_nl]
    ccall strcspn
    mov r15, rax
    lea rdi, [rbp+VR_o]
    mov esi, [rbp+VR_w]
    mov rdx, r14
    mov rcx, r15
    call show_extra
    add r14, r15
    jmp .extra
.extras_done:
    lea rdi, [rbp+VR_o]
    call sb_str
    cmp byte [last_warning], 0
    je .print
    lea rdi, [held]                   ; a warning (or a note of one) waits
    mov rsi, rax
    call sb_puts
    jmp .printed
.print:
    mov rdi, rax
    mov rsi, [rel stderr]
    ccall fputs
.printed:
    mov rdi, [rbp+VR_o+SB.data]
    ccall free
    mov eax, 1
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; void error_at(Loc loc, const char *fmt, ...)
;   rdi = loc.file | loc.line << 32, esi = loc.col, rdx = fmt, variadic.
;   Reports the error; the 20th error shown ends the run with exit status 1 (a message
;   that was not shown again does not count).
error_at:
    VA_SAVE 3
    mov rdi, [rbp+VA_REGS]
    mov esi, [rbp+VA_REGS+8]
    lea rdx, [str_error]
    mov rcx, [rbp+VA_REGS+16]
    lea r8, [rbp+VA_AP]
    call vreport
    test al, al                       ; last_hidden = !vreport(...)
    sete byte [last_hidden]
    inc dword [error_count]
    cmp byte [last_hidden], 0
    jne .out
    mov eax, [shown_errors]           ; ++shown_errors >= 20
    inc eax
    mov [shown_errors], eax
    cmp eax, 20
    jl .out
    lea rdi, [str_toomany]
    cmp byte [message_json], 0
    je .give_up
    call json_end
    lea rdi, [j_stopped]
.give_up:
    mov rsi, [rel stderr]
    ccall fputs
    mov edi, 1
    ccall exit
.out:
    leave
    ret

; void warn_at(Loc loc, const char *fmt, ...)       same arguments as error_at
;   Counted always, reported unless quiet_warnings is set.
warn_at:
    VA_SAVE 3
    inc dword [warning_count]
    mov byte [last_hidden], 1
    cmp byte [quiet_warnings], 0
    jne .out
    mov rdi, [rbp+VA_REGS]
    mov esi, [rbp+VA_REGS+8]
    lea rdx, [str_warning]
    mov rcx, [rbp+VA_REGS+16]
    lea r8, [rbp+VA_AP]
    call vreport
    test al, al                       ; last_hidden = !vreport(...)
    sete byte [last_hidden]
.out:
    leave
    ret

; void note_at(Loc loc, const char *fmt, ...)       same arguments as error_at
;   A second place that belongs to the message given just before. Nothing when that
;   message was not printed, or the place has no line.
note_at:
    VA_SAVE 3
    cmp byte [last_hidden], 0
    jne .out
    mov rax, [rbp+VA_REGS]
    shr rax, 32
    test eax, eax
    jle .out
    mov rdi, [rbp+VA_REGS]
    mov esi, [rbp+VA_REGS+8]
    lea rdx, [str_note]
    mov rcx, [rbp+VA_REGS+16]
    lea r8, [rbp+VA_AP]
    call vreport
.out:
    leave
    ret

; _Noreturn void fatal(const char *fmt, ...)        rdi = fmt, variadic
;   "csafe: " + message + newline on stderr, or a JSON message of kind "fatal";
;   then exit(2).   [rbp+VA_LOCAL1] = msg (JSON only)
fatal:
    VA_SAVE 1
    cmp byte [message_json], 0
    je .text
    mov rdi, [rbp+VA_REGS]            ; msg = xvfmt(fmt, ap)
    lea rsi, [rbp+VA_AP]
    call xvfmt
    mov [rbp+VA_LOCAL1], rax
    call json_end
    mov byte [last_warning], 0
    lea rdi, [json]
    lea rsi, [j_fatal]
    call sb_puts
    xor edi, edi                      ; json_place((Loc){ 0, 0, 0 })
    xor esi, esi
    call json_place
    mov rdi, [rbp+VA_LOCAL1]
    ccall strlen
    mov rdi, [rbp+VA_LOCAL1]
    mov rsi, rax
    call json_text
    lea rdi, [json]
    lea rsi, [j_fatal_end]
    call sb_puts
    call json_end
    jmp .exit
.text:
    mov rdi, [rel stderr]
    lea rsi, [str_csafe]
    xor eax, eax
    ccall fprintf
    mov rdi, [rel stderr]
    mov rsi, [rbp+VA_REGS]
    lea rdx, [rbp+VA_AP]
    ccall vfprintf
    mov edi, 10
    mov rsi, [rel stderr]
    ccall fputc
.exit:
    mov edi, 2
    ccall exit

; ---------------------------------------------------------------------------
; The closest name
;
; When a name is not found, the checker offers every name that would have been allowed
; there (near_start, then near_try for each), and the closest one is suggested
; (near_help).
; ---------------------------------------------------------------------------

; void near_start(const char *name)                  rdi = the name that was not found
near_start:
    mov [near_name], rdi
    mov qword [near_best], 0
    mov dword [near_best_d], 1000
    mov byte [near_other], 0
    ret

; void near_word(const char *cand)                   rdi = a reserved word
;   A reserved word: suggested only when the name is another language's word for it
;   (`null` for `none`), never for being spelled alike. The first name found this way
;   stays.
;   rbx = cand, r12 = near_name, r13 = place in other_names, r14d = pairs left
near_word:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov r12, [near_name]
    test r12, r12
    je .out
    cmp byte [near_other], 0
    jne .out
    lea r13, [other_names]
    mov r14d, other_count
.other:
    mov rdi, [r13]
    mov rsi, r12
    ccall strcmp
    test eax, eax
    jne .other_step
    mov rdi, [r13+8]
    mov rsi, rbx
    ccall strcmp
    test eax, eax
    jne .other_step
    mov [near_best], rbx              ; another language's name for cand
    mov dword [near_best_d], -1
    mov byte [near_other], 1
    jmp .out
.other_step:
    add r13, 16
    dec r14d
    jne .other
.out:
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static int near_distance(const char *a, const char *b)     rdi = a, rsi = b
;   How many single changes turn a into b: a letter added, dropped or replaced, or two
;   neighbours swapped. 0 when they differ in case only; 99 when one is longer than
;   NEAR_MAX or they are too far apart for one to be a slip of the hand (more than a
;   third of the longer name).
;   rbx = b, r12 = a, r13d = n = strlen(a), r14d = m = strlen(b);
;   in the distance rows r8d = i, r9d = j, ecx = v
;   The three rows of the distance table, int[42] each:
%define NT_cur   -208                 ; row i
%define NT_prev  -376                 ; row i - 1
%define NT_back  -544                 ; row i - 2
near_distance:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 520
    mov r12, rdi
    mov rbx, rsi
    ccall strlen
    mov r13d, eax
    mov rdi, rbx
    ccall strlen
    mov r14d, eax
    cmp r13d, NEAR_MAX
    jg .far
    cmp r14d, NEAR_MAX
    jg .far
    mov rdi, r12                      ; the same but for case: 0
    mov rsi, rbx
    ccall strcasecmp
    test eax, eax
    jne .table
    xor eax, eax
    jmp .out
.table:
    xor ecx, ecx                      ; for (j = 0; j <= m; j++) { prev[j] = j; back[j] = 0; }
.first_row:
    cmp ecx, r14d
    jg .rows
    mov [rbp+NT_prev+rcx*4], ecx
    mov dword [rbp+NT_back+rcx*4], 0
    inc ecx
    jmp .first_row
.rows:
    mov r8d, 1
.row:
    cmp r8d, r13d
    jg .rows_done
    mov [rbp+NT_cur], r8d             ; cur[0] = i
    mov r9d, 1
.cell:
    cmp r9d, r14d
    jg .row_done
    movzx eax, byte [r12+r8-1]        ; al = a[i - 1], dl = b[j - 1]
    movzx edx, byte [rbx+r9-1]
    xor ecx, ecx                      ; v = prev[j - 1] + (a[i - 1] != b[j - 1])
    cmp al, dl
    setne cl
    add ecx, [rbp+NT_prev+r9*4-4]
    mov esi, [rbp+NT_prev+r9*4]       ; prev[j] + 1
    inc esi
    cmp esi, ecx
    cmovl ecx, esi
    mov esi, [rbp+NT_cur+r9*4-4]      ; cur[j - 1] + 1
    inc esi
    cmp esi, ecx
    cmovl ecx, esi
    cmp r8d, 1                        ; two neighbouring letters swapped: back[j - 2] + 1
    jle .store
    cmp r9d, 1
    jle .store
    cmp al, [rbx+r9-2]                ; a[i - 1] == b[j - 2]
    jne .store
    cmp dl, [r12+r8-2]                ; a[i - 2] == b[j - 1]
    jne .store
    mov esi, [rbp+NT_back+r9*4-8]
    inc esi
    cmp esi, ecx
    cmovl ecx, esi
.store:
    mov [rbp+NT_cur+r9*4], ecx        ; cur[j] = v
    inc r9d
    jmp .cell
.row_done:
    xor ecx, ecx                      ; for (j = 0; j <= m; j++) { back[j] = prev[j]; prev[j] = cur[j]; }
.shift:
    cmp ecx, r14d
    jg .shifted
    mov eax, [rbp+NT_prev+rcx*4]
    mov [rbp+NT_back+rcx*4], eax
    mov eax, [rbp+NT_cur+rcx*4]
    mov [rbp+NT_prev+rcx*4], eax
    inc ecx
    jmp .shift
.shifted:
    inc r8d
    jmp .row
.rows_done:
    mov esi, [rbp+NT_prev+r14*4]      ; esi = prev[m]
    mov eax, r13d                     ; too far apart to be a slip of the hand:
    cmp r14d, eax                     ; prev[m] > (n > m ? n : m) / 3
    cmovg eax, r14d
    cdq
    mov ecx, 3
    idiv ecx
    cmp esi, eax
    jg .far
    mov eax, esi
    jmp .out
.far:
    mov eax, 99
.out:
    lea rsp, [rbp-40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret

; void near_try(const char *cand)                    rdi = a name allowed there
;   Keeps cand if it is closer to the name than the best so far: another language's
;   name for it (other_names, through near_word) is closest of all, then a difference
;   in case only, then the distance of near_distance. A name one slip away from
;   another language's word of six letters or more for cand is at distance 1 (`lenght`
;   is `length`, which is `len`). Candidates that do not start with a letter are
;   ignored.
;   rbx = cand, r12 = near_name, r13d = d, r14 = place in other_names, r15d = pairs left
near_try:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, [near_name]
    test r12, r12
    je .out
    test rbx, rbx
    je .out
    movzx eax, byte [rbx]             ; cand[0] must be a letter
    or al, 0x20
    sub al, 'a'
    cmp al, 25
    ja .out
    mov rdi, rbx
    mov rsi, r12
    ccall strcmp
    test eax, eax
    je .out
    mov rdi, rbx
    call near_word
    cmp [near_best], rbx
    je .out
    mov rdi, r12                      ; d = near_distance(near_name, cand)
    mov rsi, rbx
    call near_distance
    mov r13d, eax
    cmp r13d, 1                       ; more than one slip is believed only when the first
    jle .first_ok                     ; letter is right: (near_name[0] ^ cand[0]) & ~0x20
    movzx eax, byte [r12]
    xor al, [rbx]
    and al, 0xDF
    je .first_ok
    mov r13d, 99
.first_ok:
    lea r14, [other_names]
    mov r15d, other_count
.other:
    cmp r13d, 1                       ; d > 1 (once d is 1 no later pair changes it)
    jle .decide
    mov rdi, [r14]                    ; strlen(other_names[i][0]) >= 6
    ccall strlen
    cmp rax, 6
    jb .other_step
    mov rdi, [r14+8]                  ; strcmp(other_names[i][1], cand) == 0
    mov rsi, rbx
    ccall strcmp
    test eax, eax
    jne .other_step
    mov rdi, r12                      ; near_distance(near_name, other_names[i][0]) <= 1
    mov rsi, [r14]
    call near_distance
    cmp eax, 1
    jg .other_step
    mov r13d, 1
.other_step:
    add r14, 16
    dec r15d
    jne .other
.decide:
    cmp r13d, 99
    jge .out
    cmp r13d, [near_best_d]
    jge .out
    mov [near_best], rbx
    mov [near_best_d], r13d
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; const char *near_help(void)
;   An extra line for the message ("\nhelp: ..."), or "" when no name was close. Ends
;   the search.   rsi = the name, rdx = the best match
near_help:
    mov rsi, [near_name]
    mov rdx, [near_best]
    mov qword [near_name], 0
    mov qword [near_best], 0
    lea rax, [str_empty]
    test rdx, rdx
    je .out
    sub rsp, 8
    cmp byte [near_other], 0
    je .mean
    lea rdi, [f_near_other]           ; xfmt("\nhelp: `%s` is called `%s` in CSafe", name, best)
    xor eax, eax
    call xfmt
    jmp .done
.mean:
    lea rdi, [f_near_mean]            ; xfmt("\nhelp: did you mean `%s`?", best)
    mov rsi, rdx
    xor eax, eax
    call xfmt
.done:
    add rsp, 8
.out:
    ret

section .note.GNU-stack noexec
