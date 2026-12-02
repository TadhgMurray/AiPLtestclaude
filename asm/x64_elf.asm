; x64_elf.asm: the native code generator's executable writer (replaces src/x64_elf.c;
; declarations in src/x64.h). It starts from the run-time image (a static, non-PIE
; executable built with the compiler), finds the csn_* symbols in its symbol table, and
; writes the image with three more loadable segments (the program's code, read-only data
; and data) and its program header filled in.
;
; Structure layouts of <elf.h> and the segment numbers are in x64.inc.

%include "layouts.inc"
%include "x64.inc"
%include "macros.inc"

default rel
bits 64

extern xalloc, fatal
extern segs, seg_base
extern fopen, fclose, fseek, ftell, fread, fwrite, memcpy, memcmp, strcmp, qsort, chmod

global rt_load_image, rt_sym, rt_image_end, write_executable

%define SEEK_SET    0
%define SEEK_END    2
%define PAGE        0x1000
%define MODE_EXE    0755q          ; chmod(out, 0755)

section .rodata
str_rb:         db "rb", 0
str_wb:         db "wb", 0
str_csn_prog:   db "csn_prog", 0
str_cant_read_set: db "cannot read the native run-time image `%s` (set CSAFE_NATIVE_RT to its path)", 0
str_cant_read:  db "cannot read the native run-time image `%s`", 0
str_not_static: db "`%s` is not a static x86-64 executable", 0
str_no_sym:     db "the native run-time image `%s` has no `%s`", 0
str_not_in_file: db "internal error: native code generator: address %#llx is not in the image's file", 0
str_no_room:    db "the native run-time image has no room for more program headers", 0
str_cant_write: db "cannot write `%s`", 0

; The three segments the program adds, in this order, and the flags of each program header.
;   static const int which[3] = { SEG_CODE, SEG_RO, SEG_DATA };
;   static const uint32_t flags[3] = { PF_R | PF_X, PF_R, PF_R | PF_W };
which:          dd SEG_CODE, SEG_RO, SEG_DATA
phflags:        dd PF_R | PF_X, PF_R, PF_R | PF_W

section .bss
align 8
img:            resq 1             ; uint8_t *img: the image file, read into memory
img_len:        resq 1             ; size_t img_len
eh:             resq 1             ; Elf64_Ehdr *eh = img
sh:             resq 1             ; Elf64_Shdr *sh: the section headers
ph:             resq 1             ; Elf64_Phdr *ph: the program headers
img_path:       resq 1             ; const char *img_path

section .text

; ---------------------------------------------------------------------------
; void rt_load_image(const char *path)      rdi = path
;   Reads the whole file and checks that it is a static x86-64 executable.
;   rbx = path, r12 = the FILE *, r13 = the file's size n
; ---------------------------------------------------------------------------
rt_load_image:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov [img_path], rdi
    lea rsi, [str_rb]
    ccall fopen
    mov r12, rax
    test rax, rax
    jne .opened
    lea rdi, [str_cant_read_set]
    mov rsi, rbx
    xor eax, eax
    call fatal
.opened:
    mov rdi, r12
    xor esi, esi
    mov edx, SEEK_END
    ccall fseek
    mov rdi, r12
    ccall ftell
    mov r13, rax                      ; n = ftell(f)
    mov rdi, r12
    xor esi, esi
    mov edx, SEEK_SET
    ccall fseek
    mov rdi, r13
    call xalloc                       ; img = xalloc((size_t)n)
    mov [img], rax
    test r13, r13
    jle .cannot_read
    mov rdi, rax
    mov esi, 1
    mov rdx, r13
    mov rcx, r12
    ccall fread
    cmp rax, r13
    je .read
.cannot_read:
    lea rdi, [str_cant_read]
    mov rsi, rbx
    xor eax, eax
    call fatal
.read:
    mov rdi, r12
    ccall fclose
    mov [img_len], r13
    mov rax, [img]
    mov [eh], rax
    cmp r13, Elf64_Ehdr_size          ; a header, the ELF magic, 64-bit, x86-64, ET_EXEC
    jb .not_static
    cmp dword [rax+Elf64_Ehdr.e_ident], ELFMAG_WORD
    jne .not_static
    cmp byte [rax+Elf64_Ehdr.e_ident+EI_CLASS], ELFCLASS64
    jne .not_static
    cmp word [rax+Elf64_Ehdr.e_machine], EM_X86_64
    jne .not_static
    cmp word [rax+Elf64_Ehdr.e_type], ET_EXEC
    jne .not_static
    mov rcx, [rax+Elf64_Ehdr.e_shoff]
    add rcx, rax
    mov [sh], rcx                     ; sh = img + e_shoff
    mov rcx, [rax+Elf64_Ehdr.e_phoff]
    add rcx, rax
    mov [ph], rcx                     ; ph = img + e_phoff
    pop r13
    pop r12
    pop rbx
    ret
.not_static:
    lea rdi, [str_not_static]
    mov rsi, rbx
    xor eax, eax
    call fatal

; ---------------------------------------------------------------------------
; uint64_t rt_sym(const char *name)         rdi = name
;   The address of a symbol of the image, looked up in its symbol table(s); stops the
;   compiler if there is none (a symbol with value 0 does not count).
;   rbx = name, r12d = section number, r13 = the symbols, r14 = their strings,
;   r15 = symbol number k, rbp = how many symbols; [rsp] = the symbol being looked at
; ---------------------------------------------------------------------------
rt_sym:
    push rbp
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 8
    mov rbx, rdi
    xor r12d, r12d
.section:
    mov rax, [eh]
    movzx ecx, word [rax+Elf64_Ehdr.e_shnum]
    cmp r12d, ecx
    jge .missing
    imul rdx, r12, Elf64_Shdr_size
    mov rax, [sh]
    add rax, rdx                      ; rax = &sh[i]
    cmp dword [rax+Elf64_Shdr.sh_type], SHT_SYMTAB
    jne .next_section
    mov rcx, [img]
    mov rdx, [rax+Elf64_Shdr.sh_offset]
    lea r13, [rcx+rdx]                ; syms = img + sh_offset
    mov edx, [rax+Elf64_Shdr.sh_link]
    imul rdx, rdx, Elf64_Shdr_size
    add rdx, [sh]
    mov rdx, [rdx+Elf64_Shdr.sh_offset]
    lea r14, [rcx+rdx]                ; strs = img + sh[sh_link].sh_offset
    mov rax, [rax+Elf64_Shdr.sh_size]
    xor edx, edx
    mov ecx, Elf64_Sym_size
    div rcx
    mov rbp, rax                      ; n = sh_size / sizeof(Elf64_Sym)
    xor r15d, r15d
.symbol:
    cmp r15, rbp
    jae .next_section
    imul rax, r15, Elf64_Sym_size
    add rax, r13                      ; &syms[k]
    mov edx, [rax+Elf64_Sym.st_name]
    test edx, edx
    je .next_symbol
    mov [rsp], rax
    lea rdi, [r14+rdx]
    mov rsi, rbx
    ccall strcmp
    test eax, eax
    jne .next_symbol
    mov rax, [rsp]
    mov rax, [rax+Elf64_Sym.st_value]
    test rax, rax
    jne .found
.next_symbol:
    inc r15
    jmp .symbol
.next_section:
    inc r12d
    jmp .section
.found:
    add rsp, 8
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    ret
.missing:
    lea rdi, [str_no_sym]
    mov rsi, [img_path]
    mov rdx, rbx
    xor eax, eax
    call fatal

; ---------------------------------------------------------------------------
; uint64_t rt_image_end(void)
;   The end of the highest PT_LOAD segment's memory.   rax = end, rsi = &ph[i]
; ---------------------------------------------------------------------------
rt_image_end:
    mov rcx, [eh]
    movzx edx, word [rcx+Elf64_Ehdr.e_phnum]
    mov rsi, [ph]
    xor eax, eax
    xor edi, edi
.loop:
    cmp edi, edx
    jge .done
    cmp dword [rsi+Elf64_Phdr.p_type], PT_LOAD
    jne .next
    mov r8, [rsi+Elf64_Phdr.p_vaddr]
    add r8, [rsi+Elf64_Phdr.p_memsz]
    cmp r8, rax
    jbe .next
    mov rax, r8
.next:
    add rsi, Elf64_Phdr_size
    inc edi
    jmp .loop
.done:
    ret

; ---------------------------------------------------------------------------
; static size_t file_off(uint64_t addr)     rdi = addr
;   The file offset of an address that the file holds (the 8 bytes starting there lie in
;   a PT_LOAD segment's file part); stops the compiler otherwise.
;   rsi = &ph[i], ecx = i, edx = number of program headers
; ---------------------------------------------------------------------------
file_off:
    mov rax, [eh]
    movzx edx, word [rax+Elf64_Ehdr.e_phnum]
    mov rsi, [ph]
    xor ecx, ecx
.loop:
    cmp ecx, edx
    jge .none
    cmp dword [rsi+Elf64_Phdr.p_type], PT_LOAD
    jne .next
    mov r8, [rsi+Elf64_Phdr.p_vaddr]
    cmp rdi, r8
    jb .next                          ; addr >= p_vaddr
    lea r9, [rdi+8]                   ; addr + 8 <= p_vaddr + p_filesz
    mov r10, r8
    add r10, [rsi+Elf64_Phdr.p_filesz]
    cmp r9, r10
    ja .next
    mov rax, rdi
    sub rax, r8
    add rax, [rsi+Elf64_Phdr.p_offset]
    ret
.next:
    add rsi, Elf64_Phdr_size
    inc ecx
    jmp .loop
.none:
    sub rsp, 8
    mov rsi, rdi
    lea rdi, [str_not_in_file]
    xor eax, eax
    call fatal

; ---------------------------------------------------------------------------
; static int cmp_phdr(const void *a, const void *b)      rdi = a, rsi = b
;   qsort order for program headers: loadable ones first, by address; the others keep
;   their relative order (they compare equal).   cl = a is loadable, dl = b is loadable
; ---------------------------------------------------------------------------
cmp_phdr:
    cmp dword [rdi+Elf64_Phdr.p_type], PT_LOAD
    sete cl
    cmp dword [rsi+Elf64_Phdr.p_type], PT_LOAD
    sete dl
    cmp cl, dl
    je .same
    mov eax, -1                       ; only a is loadable: a first
    test cl, cl
    jne .done
    mov eax, 1
.done:
    ret
.same:
    xor eax, eax
    test cl, cl
    je .done                          ; neither is loadable
    mov rax, [rdi+Elf64_Phdr.p_vaddr]
    cmp rax, [rsi+Elf64_Phdr.p_vaddr]
    jb .less
    seta al                           ; 1 if a's address is higher, else 0
    movzx eax, al
    ret
.less:
    mov eax, -1
    ret

; ---------------------------------------------------------------------------
; void write_executable(const char *out, uint64_t entry, uint64_t locs)
;   rdi = out, rsi = entry, rdx = locs
;   Copies the image, puts the three segments after it (each page aligned, with file offset
;   and address agreeing modulo the page size), fills in the program header the image's
;   main() reads, turns three spare program-header slots into PT_LOAD entries, sorts the
;   loadable ones by address and writes the file.
;   Frame: [rsp+0] off[3] (file offsets of the segments), [rsp+24] loop counter, [rsp+32] out
;   r12 = entry, r13 = locs, r14 = buf, r15 = total size
; ---------------------------------------------------------------------------
%define W_OFF   0
%define W_I     24
%define W_OUT   32

write_executable:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 48
    mov [rsp+W_OUT], rdi
    mov r12, rsi
    mov r13, rdx
    ; the new segments go after the image's bytes, each on its own page
    mov rax, [img_len]
    add rax, PAGE - 1
    and rax, -PAGE                    ; pos = (img_len + 0xfff) & ~0xfff
    xor ecx, ecx
.offsets:
    lea rdx, [which]
    movsxd rsi, dword [rdx+rcx*4]     ; rsi = which[i]
    lea rdx, [seg_base]
    mov rdx, [rdx+rsi*8]
    and edx, PAGE - 1                 ; want = seg_base[which[i]] & 0xfff
    and rax, -PAGE
    add rax, rdx                      ; pos = (pos & ~0xfff) + want
    cmp rax, [img_len]
    jae .placed
    add rax, PAGE
.placed:
    mov [rsp+W_OFF+rcx*8], rax        ; off[i] = pos
    imul rsi, rsi, Bytes_size
    lea rdi, [segs]
    movsxd r8, dword [rdi+rsi+Bytes.len]
    add rax, r8                       ; pos += the segment's length
    add rax, PAGE - 1
    and rax, -PAGE
    inc ecx
    cmp ecx, 3
    jb .offsets
    movsxd r15, dword [segs+SEG_DATA*Bytes_size+Bytes.len]
    add r15, [rsp+W_OFF+16]           ; total = off[2] + the data segment's length
    mov rdi, r15
    call xalloc
    mov r14, rax                      ; buf
    mov rdi, rax
    mov rsi, [img]
    mov rdx, [img_len]
    ccall memcpy
    mov dword [rsp+W_I], 0
.copy:
    mov ecx, [rsp+W_I]
    lea rdx, [which]
    movsxd rsi, dword [rdx+rcx*4]
    imul rsi, rsi, Bytes_size
    lea rdi, [segs]
    movsxd rdx, dword [rdi+rsi+Bytes.len]
    mov rsi, [rdi+rsi+Bytes.d]
    mov rdi, [rsp+W_OFF+rcx*8]
    add rdi, r14
    ccall memcpy
    inc dword [rsp+W_I]
    cmp dword [rsp+W_I], 3
    jb .copy
    ; the program header the image's main() reads
    lea rdi, [str_csn_prog]
    call rt_sym
    mov rdi, rax
    call file_off
    mov [r14+rax], r12                ; entry
    mov [r14+rax+8], r13              ; locs
    ; three more PT_LOAD entries, in the slots of headers a static program can do without
    ;   r12 = phs, r13d = e_phnum, ecx = used, edx = pass, esi = i, rdi = q
    mov rax, [r14+Elf64_Ehdr.e_phoff]
    lea r12, [r14+rax]
    movzx r13d, word [r14+Elf64_Ehdr.e_phnum]
    xor ecx, ecx
    xor edx, edx
.pass:
    cmp edx, 2
    jge .passes_done
    cmp ecx, 3
    jge .passes_done
    xor esi, esi
.header:
    cmp esi, r13d
    jge .pass_end
    cmp ecx, 3
    jge .pass_end
    imul rdi, rsi, Elf64_Phdr_size
    add rdi, r12                      ; q = &phs[i]
    mov eax, [rdi+Elf64_Phdr.p_type]
    test edx, edx
    jne .second_pass
    cmp eax, PT_NOTE                  ; first pass: a note or the GNU property
    je .spare
    cmp eax, PT_GNU_PROPERTY
    je .spare
    jmp .next_header
.second_pass:
    cmp eax, PT_GNU_EH_FRAME          ; second pass: the unwind table or an empty slot
    je .spare
    test eax, eax                     ; PT_NULL
    jne .next_header
.spare:
    xor eax, eax                      ; memset(q, 0, sizeof *q), one word at a time
    xor r8d, r8d
.clear:
    mov [rdi+r8*8], rax
    inc r8d
    cmp r8d, Elf64_Phdr_size / 8
    jb .clear
    mov dword [rdi+Elf64_Phdr.p_type], PT_LOAD
    lea r8, [phflags]
    mov eax, [r8+rcx*4]
    mov [rdi+Elf64_Phdr.p_flags], eax
    mov rax, [rsp+W_OFF+rcx*8]
    mov [rdi+Elf64_Phdr.p_offset], rax
    lea r8, [which]
    movsxd r9, dword [r8+rcx*4]
    lea r10, [seg_base]
    mov rax, [r10+r9*8]
    mov [rdi+Elf64_Phdr.p_vaddr], rax
    mov [rdi+Elf64_Phdr.p_paddr], rax
    imul r9, r9, Bytes_size
    lea r10, [segs]
    movsxd rax, dword [r10+r9+Bytes.len]
    mov [rdi+Elf64_Phdr.p_filesz], rax
    mov [rdi+Elf64_Phdr.p_memsz], rax
    mov qword [rdi+Elf64_Phdr.p_align], PAGE
    inc ecx                           ; used++
.next_header:
    inc esi
    jmp .header
.pass_end:
    inc edx
    jmp .pass
.passes_done:
    cmp ecx, 3
    jge .enough
    lea rdi, [str_no_room]
    xor eax, eax
    call fatal
.enough:
    ; loadable segments in address order
    mov rdi, r12
    mov rsi, r13
    mov edx, Elf64_Phdr_size
    lea rcx, [cmp_phdr]
    ccall qsort
    mov rdi, [rsp+W_OUT]
    lea rsi, [str_wb]
    ccall fopen
    mov rbx, rax                      ; f
    test rax, rax
    jne .opened
    lea rdi, [str_cant_write]
    mov rsi, [rsp+W_OUT]
    xor eax, eax
    call fatal
.opened:
    mov rdi, r14
    mov esi, 1
    mov rdx, r15
    mov rcx, rbx
    ccall fwrite
    cmp rax, r15
    je .written
    lea rdi, [str_cant_write]
    mov rsi, [rsp+W_OUT]
    xor eax, eax
    call fatal
.written:
    mov rdi, rbx
    ccall fclose
    mov rdi, [rsp+W_OUT]
    mov esi, MODE_EXE
    ccall chmod
    add rsp, 48
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

section .note.GNU-stack noexec
