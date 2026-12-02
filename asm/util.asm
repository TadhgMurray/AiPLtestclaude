; util.asm: shared helpers of the CSafe compiler (replaces src/util.c; declarations in
; src/util.h): memory arena, interning, string builder, source files and messages.
;
; Notation: "rbx = b" in a comment means that register holds that C variable.
; Local helpers (sb_need, vreport, show_source) are not global.

%include "layouts.inc"
%include "macros.inc"

default rel
bits 64

extern calloc, malloc, free, memcpy, memcmp, strlen, fopen, fclose, fseek, ftell, fread
extern fprintf, vfprintf, vsnprintf, fputc, exit, stderr

global xalloc, xgrow, xstrndup, xfmt, intern, intern_n
global sb_putc, sb_puts, sb_putn, sb_printf, sb_str
global src_add, src_path, src_text, read_file
global error_at, warn_at, note, fatal
global error_count, warning_count, quiet_warnings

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

section .rodata
str_oom:        db "csafe: out of memory", 10, 0
str_show:       db "    %.*s", 10, "    ", 0
str_caret:      db "^", 10, 0
str_where:      db "%s:%d:%d: %s: ", 0
str_noloc:      db "csafe: %s: ", 0
str_error:      db "error", 0
str_warning:    db "warning", 0
str_toomany:    db "csafe: too many errors, giving up", 10, 0
str_two:        db "  ", 0
str_csafe:      db "csafe: ", 0
str_rb:         db "rb", 0
str_qmark:      db "?", 0
str_empty:      db 0

section .data
arena_cur:      dq 0               ; next free byte of the current arena chunk
arena_left:     dq 0               ; bytes left in it
error_count:    dd 0
warning_count:  dd 0
quiet_warnings: db 0

section .bss
align 8
intern_tab:     resq INTERN_BUCKETS  ; heads of the intern hash chains
srcs_data:      resq 1               ; VEC(SrcFile): data, len, cap
srcs_len:       resd 1
srcs_cap:       resd 1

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
; ---------------------------------------------------------------------------

; static void show_source(Loc loc)    rdi = loc.file | loc.line << 32, esi = loc.col
;   Prints the source line of loc indented by four spaces, then a caret line.
;   rbx = start of the line, r12 = its end, r13d = column, r14d = line wanted / index i,
;   r15d = number of the line rbx is on
show_source:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rax, rdi
    shr rax, 32                       ; loc.line
    test eax, eax
    jle .out
    mov r14d, eax
    mov r13d, esi
    call src_text                     ; edi still holds loc.file
    mov rbx, rax
    mov r15d, 1
.skip:                                ; walk to the start of line loc.line
    movzx eax, byte [rbx]
    test al, al
    je .skipped
    cmp r15d, r14d
    jge .skipped
    cmp al, 10
    jne .not_nl
    inc r15d
.not_nl:
    inc rbx
    jmp .skip
.skipped:
    cmp r15d, r14d
    jne .out
    mov r12, rbx                      ; e = end of that line
.eol:
    movzx eax, byte [r12]
    test al, al
    je .found
    cmp al, 10
    je .found
    inc r12
    jmp .eol
.found:
    mov rdi, [rel stderr]
    lea rsi, [str_show]
    mov rdx, r12
    sub rdx, rbx                      ; (int)(e - t)
    mov rcx, rbx
    xor eax, eax
    ccall fprintf
    mov r14d, 1                       ; i = 1
.pad:                                 ; for (; i < col && t + i - 1 < e; i++)
    cmp r14d, r13d
    jge .caret
    mov eax, r14d
    lea rax, [rbx+rax-1]
    cmp rax, r12
    jae .caret
    movzx edi, byte [rax]             ; tabs stay tabs so the caret lines up
    mov esi, ' '
    cmp edi, 9
    mov edi, 9
    cmovne edi, esi
    mov rsi, [rel stderr]
    ccall fputc
    inc r14d
    jmp .pad
.caret:
    mov rdi, [rel stderr]
    lea rsi, [str_caret]
    xor eax, eax
    ccall fprintf
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; static void vreport(Loc loc, const char *kind, const char *fmt, va_list ap)
;   rdi = loc.file | loc.line << 32, esi = loc.col, rdx = kind, rcx = fmt, r8 = ap
;   "file:line:col: kind: message" (or "csafe: kind: message" without a line), a newline,
;   then the source line with the caret.
;   rbx = loc (file, line), r12d = col, r13 = kind, r14 = fmt, r15 = ap
vreport:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov r14, rcx
    mov r15, r8
    mov rax, rbx
    shr rax, 32
    test eax, eax
    jle .noloc
    mov edi, ebx
    call src_path
    mov rdx, rax                      ; fprintf(stderr, "%s:%d:%d: %s: ", path, line, col, kind)
    mov rcx, rbx
    shr rcx, 32
    mov r8d, r12d
    mov r9, r13
    lea rsi, [str_where]
    jmp .print_head
.noloc:
    mov rdx, r13                      ; fprintf(stderr, "csafe: %s: ", kind)
    lea rsi, [str_noloc]
.print_head:
    mov rdi, [rel stderr]
    xor eax, eax
    ccall fprintf
    mov rdi, [rel stderr]             ; vfprintf(stderr, fmt, ap)
    mov rsi, r14
    mov rdx, r15
    ccall vfprintf
    mov edi, 10
    mov rsi, [rel stderr]
    ccall fputc
    mov rdi, rbx
    mov esi, r12d
    call show_source
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; void error_at(Loc loc, const char *fmt, ...)
;   rdi = loc.file | loc.line << 32, esi = loc.col, rdx = fmt, variadic.
;   Reports the error; the 20th error ends the run with exit status 1.
error_at:
    VA_SAVE 3
    mov rdi, [rbp+VA_REGS]
    mov esi, [rbp+VA_REGS+8]
    lea rdx, [str_error]
    mov rcx, [rbp+VA_REGS+16]
    lea r8, [rbp+VA_AP]
    call vreport
    mov eax, [error_count]
    inc eax
    mov [error_count], eax
    cmp eax, 20
    jl .out
    mov rdi, [rel stderr]
    lea rsi, [str_toomany]
    xor eax, eax
    ccall fprintf
    mov edi, 1
    ccall exit
.out:
    leave
    ret

; void warn_at(Loc loc, const char *fmt, ...)       same arguments as error_at
;   Counted always, printed unless quiet_warnings is set.
warn_at:
    VA_SAVE 3
    inc dword [warning_count]
    cmp byte [quiet_warnings], 0
    jne .out
    mov rdi, [rbp+VA_REGS]
    mov esi, [rbp+VA_REGS+8]
    lea rdx, [str_warning]
    mov rcx, [rbp+VA_REGS+16]
    lea r8, [rbp+VA_AP]
    call vreport
.out:
    leave
    ret

; void note(const char *fmt, ...)                   rdi = fmt, variadic
;   "  " + message + newline on stderr.
note:
    VA_SAVE 1
    mov rdi, [rel stderr]
    lea rsi, [str_two]
    xor eax, eax
    ccall fprintf
    mov rdi, [rel stderr]
    mov rsi, [rbp+VA_REGS]
    lea rdx, [rbp+VA_AP]
    ccall vfprintf
    mov edi, 10
    mov rsi, [rel stderr]
    ccall fputc
    leave
    ret

; _Noreturn void fatal(const char *fmt, ...)        rdi = fmt, variadic
;   "csafe: " + message + newline on stderr, then exit(2).
fatal:
    VA_SAVE 1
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
    mov edi, 2
    ccall exit

section .note.GNU-stack noexec
