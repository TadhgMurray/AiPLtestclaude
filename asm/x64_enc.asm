; x64_enc.asm: the native code generator's machine-code encoder (replaces src/x64_enc.c;
; declarations in src/x64.h): output segments, labels, fixups and the x86-64
; instructions the generator uses.
;
; How an instruction is made: the x_* functions build its bytes in a 64-byte buffer on
; their own stack frame (the local routine `ins` writes prefix, REX, opcode and ModRM
; /SIB/displacement; the x_* function adds an immediate if it has one) and `emit_ins`
; then appends the whole buffer to the code segment in one bytes_put, followed by the
; address fixup if the operand is a label-based absolute address (mabs).
;
; Calling convention: System V everywhere for the exported functions. A Mem is 20
; bytes, so it is class MEMORY: it is passed by copying it to the stack (it is the
; first stack argument, at [rbp+16] once a function has pushed rbp) and returned
; through a hidden pointer in rdi (the function returns that pointer in rax).
; The arguments of each x_* function are listed in its comment as they arrive; a
; `bool`/`int` argument is read as a 32-bit (or, for bool, 8-bit) register only.

%include "layouts.inc"
%include "x64.inc"
%include "macros.inc"

default rel
bits 64

extern xalloc, xgrow, fatal
extern memcpy, memset

global segs, seg_base
global bytes_put, bytes_zero, bytes_align, put8, put32, put64
global new_label, bind_label, bind_label_at, label_bound, label_addr, label_seg, label_off
global abs_label, fixup, apply_fixups
global mb, mbi, mabs
global x_mov_rr, x_mov_rr32, x_load, x_store, x_mov_ri, x_mov_mi, x_lea, x_lea_label
global x_alu_rr, x_alu_rr32, x_alu_rm, x_alu_ri, x_alu_mi, x_test_rr, x_imul_rr, x_imul_rri
global x_unary, x_cqo, x_shift_cl, x_shift_ri, x_setcc, x_movzx8, x_ext, x_inc_m, x_dec_m
global x_push, x_pop, x_ret, x_leave, x_jmp, x_jcc, x_call, x_call_r, x_jmp_r, x_ud2, x_cmov
global x_movf_rm, x_movf_mr, x_movf_rr, x_fop, x_fop_m, x_ucomi, x_cvtsi2f, x_cvttf2si
global x_cvtf2f, x_movq_xr, x_movq_rx, x_xorp, x_andp

; VEC(T) { T *data; int len; int cap; }, as the C macro in util.h lays it out.
%define Vec_data    0
%define Vec_len     8
%define Vec_cap     12

; File-local structure (private to x64_enc.c): a pending address fixup.
;   typedef struct { int kind, seg, pos, label; int64_t addend; } Fixup;
%define Fixup_kind   0
%define Fixup_seg    4
%define Fixup_pos    8
%define Fixup_label  12
%define Fixup_addend 16
%define Fixup_size   24

; Flags for `ins` (what the C function takes as `w`, `nop` and `byte_regs`).
%define F_W     1          ; REX.W: 64-bit operand size
%define F_BYTE  2          ; byte registers: a REX prefix makes sil/dil/spl/bpl reachable
%define F_0F    4          ; the opcode has a 0x0F escape byte in front

; The stack frame of an instruction builder: the byte buffer, then scratch words.
%define ENC_FRAME   64
%define ENC_SCR     32     ; [rsp+32]: scratch (an immediate, or a fake Mem)
%define ENC_SCR2    40

section .rodata
str_nolabel:    db "internal error: native code generator: label %d was never placed", 0
str_jump:       db "internal error: native code generator: jump out of range", 0
str_addr:       db "internal error: native code generator: address out of range", 0

section .bss
align 8
segs:           resb NSEG * Bytes_size      ; Bytes segs[NSEG]
seg_base:       resq NSEG                   ; uint64_t seg_base[NSEG]
lab_seg:        resq 2                      ; VEC(int): the segment of each label (-1: unplaced)
lab_off:        resq 2                      ; VEC(int64_t): its offset in that segment
fixups:         resq 2                      ; VEC(Fixup)

; Macros for the instruction builders (see the comment at the top of the file).
%macro ENC_BEGIN 0
    push rbp
    mov rbp, rsp
    sub rsp, ENC_FRAME                      ; rsp = the buffer, and 16-byte aligned
%endmacro

; ENC_CALL: run `ins` writing at the start of the buffer. esi = prefix, edx = flags,
; ecx = last opcode byte, r8d = ModRM reg field, r9d = rm register, r10 = Mem * or 0.
%macro ENC_CALL 0
    mov rdi, rsp
    call ins
%endmacro

%macro ENC_INS 3                            ; prefix, flags, opcode
    mov esi, %1
    mov edx, %2
    mov ecx, %3
    ENC_CALL
%endmacro

; ENC_END: rdi = the cursor after the last byte written, r10/r11 as `ins` left them.
%macro ENC_END 0
    mov rsi, rsp
    call emit_ins
    leave
    ret
%endmacro

section .text

; ---------------------------------------------------------------------------
; Local: void *vec_next(VEC *v, unsigned esz)   rdi = v, esi = element size
;   The vec_push of util.h: make room (capacity 8, then doubling, grown with xgrow),
;   count a new element and return its address.   rbx = v, r12 = esz, r13d = new cap
; ---------------------------------------------------------------------------
vec_next:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12d, esi
    mov eax, [rbx+Vec_len]
    cmp eax, [rbx+Vec_cap]
    jne .room
    mov r13d, [rbx+Vec_cap]
    add r13d, r13d
    jne .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx+Vec_data]
    movsxd rsi, dword [rbx+Vec_cap]
    imul rsi, r12                     ; sizeof(T) * cap
    movsxd rdx, r13d
    imul rdx, r12                     ; sizeof(T) * ncap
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

; ---------------------------------------------------------------------------
; Bytes
; ---------------------------------------------------------------------------

; void bytes_put(Bytes *b, const void *p, int n)    rdi = b, rsi = p (NULL: zeros), edx = n
;   Appends n bytes, growing the buffer (4096, then doubling until it fits).
;   rbx = b, r12 = p, r13d = n, r14d = the new capacity
bytes_put:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov eax, [rbx+Bytes.len]
    add eax, r13d
    cmp eax, [rbx+Bytes.cap]
    jle .room
    mov r14d, [rbx+Bytes.cap]         ; nc = cap ? cap * 2 : 4096
    add r14d, r14d
    jne .fit
    mov r14d, 4096
.fit:
    mov eax, [rbx+Bytes.len]
    add eax, r13d
.double:
    cmp r14d, eax                     ; while (nc < len + n) nc *= 2
    jge .grow
    add r14d, r14d
    jmp .double
.grow:
    mov rdi, [rbx+Bytes.d]
    movsxd rsi, dword [rbx+Bytes.cap]
    movsxd rdx, r14d
    call xgrow
    mov [rbx+Bytes.d], rax
    mov [rbx+Bytes.cap], r14d
.room:
    movsxd rdi, dword [rbx+Bytes.len]
    add rdi, [rbx+Bytes.d]            ; destination: b->d + b->len
    movsxd rdx, r13d
    test r12, r12
    je .zero
    mov rsi, r12
    call memcpy
    jmp .done
.zero:
    xor esi, esi
    call memset
.done:
    add [rbx+Bytes.len], r13d
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; void bytes_zero(Bytes *b, int n)      rdi = b, esi = n
bytes_zero:
    mov edx, esi
    xor esi, esi
    jmp bytes_put

; void bytes_align(Bytes *b, int a)     rdi = b, esi = a
;   Pads with zero bytes until the length is a multiple of a.   rbx = b, r12d = a
bytes_align:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
.loop:
    mov eax, [rbx+Bytes.len]
    cdq
    idiv r12d                         ; len % a
    test edx, edx
    je .done
    mov rdi, rbx
    xor esi, esi
    call put8
    jmp .loop
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; void put8(Bytes *b, uint8_t v)        rdi = b, sil = v
put8:
    sub rsp, 24
    mov [rsp], sil
    mov rsi, rsp
    mov edx, 1
    call bytes_put
    add rsp, 24
    ret

; void put32(Bytes *b, uint32_t v)      rdi = b, esi = v
put32:
    sub rsp, 24
    mov [rsp], esi
    mov rsi, rsp
    mov edx, 4
    call bytes_put
    add rsp, 24
    ret

; void put64(Bytes *b, uint64_t v)      rdi = b, rsi = v
put64:
    sub rsp, 24
    mov [rsp], rsi
    mov rsi, rsp
    mov edx, 8
    call bytes_put
    add rsp, 24
    ret

; ---------------------------------------------------------------------------
; Labels and fixups
; ---------------------------------------------------------------------------

; int new_label(void)       a new unplaced label (segment -1, offset 0); returns its number
new_label:
    push rbx
    lea rdi, [lab_seg]
    mov esi, 4
    call vec_next
    mov dword [rax], -1
    lea rdi, [lab_off]
    mov esi, 8
    call vec_next
    mov qword [rax], 0
    mov eax, [lab_seg+Vec_len]
    dec eax
    pop rbx
    ret

; void bind_label_at(int l, int seg, int64_t off)     edi = l, esi = seg, rdx = off
bind_label_at:
    movsxd rax, edi
    mov rcx, [lab_seg+Vec_data]
    mov [rcx+rax*4], esi
    mov rcx, [lab_off+Vec_data]
    mov [rcx+rax*8], rdx
    ret

; void bind_label(int l)        edi = l; places it at the current end of the code segment
bind_label:
    mov esi, SEG_CODE
    movsxd rdx, dword [segs+SEG_CODE*Bytes_size+Bytes.len]
    jmp bind_label_at

; bool label_bound(int l)       edi = l
label_bound:
    movsxd rax, edi
    mov rcx, [lab_seg+Vec_data]
    mov ecx, [rcx+rax*4]
    test ecx, ecx
    setns al
    ret

; int label_seg(int l)          edi = l
label_seg:
    movsxd rax, edi
    mov rcx, [lab_seg+Vec_data]
    mov eax, [rcx+rax*4]
    ret

; int64_t label_off(int l)      edi = l
label_off:
    movsxd rax, edi
    mov rcx, [lab_off+Vec_data]
    mov rax, [rcx+rax*8]
    ret

; uint64_t label_addr(int l)    edi = l; seg_base[seg] + off, after layout
label_addr:
    movsxd rax, edi
    mov rcx, [lab_seg+Vec_data]
    mov ecx, [rcx+rax*4]              ; ecx = the segment
    test ecx, ecx
    js .unplaced
    mov rdx, [lab_off+Vec_data]
    mov rdx, [rdx+rax*8]              ; rdx = the offset
    lea rax, [seg_base]
    movsxd rcx, ecx
    add rdx, [rax+rcx*8]
    mov rax, rdx
    ret
.unplaced:
    sub rsp, 8
    mov esi, edi
    lea rdi, [str_nolabel]
    xor eax, eax
    call fatal

; int abs_label(uint64_t addr)      rdi = addr; a label placed at an absolute address
;   rbx = addr, r12d = the label
abs_label:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    call new_label
    mov r12d, eax
    mov edi, eax
    mov esi, SEG_ABS
    mov rdx, rbx
    call bind_label_at
    mov eax, r12d
    pop r13
    pop r12
    pop rbx
    ret

; void fixup(int kind, int seg, int pos, int label, int64_t addend)
;   edi = kind, esi = seg, edx = pos, ecx = label, r8 = addend: remember a patch to apply
;   once the addresses are known.   rbx = kind, r12 = seg, r13 = pos, r14 = label, r15 = addend
fixup:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov ebx, edi
    mov r12d, esi
    mov r13d, edx
    mov r14d, ecx
    mov r15, r8
    lea rdi, [fixups]
    mov esi, Fixup_size
    call vec_next
    mov [rax+Fixup_kind], ebx
    mov [rax+Fixup_seg], r12d
    mov [rax+Fixup_pos], r13d
    mov [rax+Fixup_label], r14d
    mov [rax+Fixup_addend], r15
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; void apply_fixups(void)
;   Writes every recorded address into its segment: a 32-bit displacement relative to the
;   end of the field, a 32-bit absolute address, or a 64-bit absolute address.
;   ebx = i, r12 = the Fixup, r13 = the place to patch, r14 = the target address
apply_fixups:
    push rbx
    push r12
    push r13
    push r14
    push r15
    xor ebx, ebx
.next:
    cmp ebx, [fixups+Vec_len]
    jge .done
    movsxd rax, ebx
    imul rax, rax, Fixup_size
    mov r12, [fixups+Vec_data]
    add r12, rax                      ; r12 = &fixups.data[i]
    movsxd rax, dword [r12+Fixup_seg]
    imul rax, rax, Bytes_size
    lea rdx, [segs]
    mov r13, [rdx+rax+Bytes.d]
    movsxd rcx, dword [r12+Fixup_pos]
    add r13, rcx                      ; p = segs[seg].d + pos
    mov edi, [r12+Fixup_label]
    call label_addr
    add rax, [r12+Fixup_addend]
    mov r14, rax                      ; target = label_addr + addend
    mov eax, [r12+Fixup_kind]
    cmp eax, FX_REL32
    je .rel32
    cmp eax, FX_ABS32
    je .abs32
    mov [r13], r14                    ; FX_ABS64
    jmp .step
.rel32:
    movsxd rax, dword [r12+Fixup_seg]
    lea rdx, [seg_base]
    mov rax, [rdx+rax*8]              ; seg_base[seg]
    movsxd rcx, dword [r12+Fixup_pos]
    lea rax, [rax+rcx+4]              ; the address just after the field
    mov rdx, r14
    sub rdx, rax                      ; rel
    movsxd rax, edx
    cmp rax, rdx
    jne .far
    mov [r13], edx
    jmp .step
.abs32:
    mov rax, 0x7fffffff
    cmp r14, rax
    ja .big
    mov [r13], r14d
.step:
    inc ebx
    jmp .next
.done:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret
.far:
    lea rdi, [str_jump]
    xor eax, eax
    call fatal
.big:
    lea rdi, [str_addr]
    xor eax, eax
    call fatal

; ---------------------------------------------------------------------------
; Operands: the three Mem constructors. rdi = where to write the result (hidden
; pointer for a 20-byte structure), which is also returned in rax.
; ---------------------------------------------------------------------------

; Mem mb(int base, int32_t disp)                  esi = base, edx = disp
mb:
    mov rax, rdi
    mov [rax+Mem.base], esi
    mov dword [rax+Mem.index], -1
    mov dword [rax+Mem.scale], 1
    mov [rax+Mem.disp], edx
    mov dword [rax+Mem.label], -1
    ret

; Mem mbi(int base, int index, int scale, int32_t disp)   esi = base, edx = index, ecx = scale, r8d = disp
mbi:
    mov rax, rdi
    mov [rax+Mem.base], esi
    mov [rax+Mem.index], edx
    mov [rax+Mem.scale], ecx
    mov [rax+Mem.disp], r8d
    mov dword [rax+Mem.label], -1
    ret

; Mem mabs(int label, int32_t disp)               esi = label, edx = disp
mabs:
    mov rax, rdi
    mov dword [rax+Mem.base], -1
    mov dword [rax+Mem.index], -1
    mov dword [rax+Mem.scale], 1
    mov [rax+Mem.disp], edx
    mov [rax+Mem.label], esi
    ret

; ---------------------------------------------------------------------------
; The instruction builder
; ---------------------------------------------------------------------------

; Local: ins -- write an instruction's prefix, REX, opcode and ModRM (SIB, displacement)
;   rdi = cursor in the instruction buffer (advanced past what is written)
;   esi = legacy prefix byte, 0 for none       edx = F_W | F_BYTE | F_0F
;   ecx = last opcode byte                      r8d = the ModRM reg field (a register or an extension)
;   r9d = the rm register (unused for a memory operand)
;   r10 = pointer to the Mem operand, 0 for a register operand
;   returns r11 = address of a displacement that needs an FX_ABS32 fixup (a Mem with a label), else 0
;   clobbers rax, rcx, rdx, rsi, r8, r9 (and r10 when r11 comes back 0)
ins:
    xor r11d, r11d
    test esi, esi
    je .no_prefix
    mov [rdi], sil
    inc rdi
.no_prefix:
    ; rex bits, kept in eax: W = 8, R = 4 (reg >= 8), X = 2 (index >= 8), B = 1 (base or rm >= 8)
    xor eax, eax
    test dl, F_W
    je .no_w
    or eax, 8
.no_w:
    test r8d, 8
    je .no_r
    or eax, 4
.no_r:
    test r10, r10
    jne .rex_mem
    test r9d, 8
    je .rex_reg_done
    or eax, 1
.rex_reg_done:
    test dl, F_BYTE                   ; byte registers: spl..dil need a REX prefix, even an empty one
    je .rex_done
    lea esi, [r9-4]
    cmp esi, 4                        ; rm in 4..7
    jb .force
    jmp .rex_reg_check
.rex_mem:
    mov esi, [r10+Mem.index]
    test esi, esi
    js .no_x
    test sil, 8
    je .no_x
    or eax, 2
.no_x:
    mov esi, [r10+Mem.base]
    test esi, esi
    js .rex_mem_byte
    test sil, 8
    je .rex_mem_byte
    or eax, 1
.rex_mem_byte:
    test dl, F_BYTE
    je .rex_done
.rex_reg_check:
    lea esi, [r8-4]
    cmp esi, 4                        ; reg in 4..7
    jae .rex_done
.force:
    or eax, 0x40                      ; forced: emit the prefix even if no bit is set
.rex_done:
    test eax, eax
    je .no_rex
    or eax, 0x40
    mov [rdi], al
    inc rdi
.no_rex:
    test dl, F_0F
    je .opcode
    mov byte [rdi], 0x0F
    inc rdi
.opcode:
    mov [rdi], cl
    inc rdi
    test r10, r10
    jne .modrm_mem
    ; register operand: 0xC0 | (reg & 7) << 3 | (rm & 7)
    mov eax, r8d
    and eax, 7
    shl eax, 3
    and r9d, 7
    or eax, r9d
    or eax, 0xC0
    mov [rdi], al
    inc rdi
    ret

    ; memory operand (emit_mem in the C version)
    ;   eax = (reg & 7) << 3   ecx = index   edx = disp   r9d = scale bits << 6
.modrm_mem:
    mov eax, r8d
    and eax, 7
    shl eax, 3
    mov ecx, [r10+Mem.scale]
    xor r9d, r9d
    cmp ecx, 8
    jne .sc4
    mov r9d, 3
    jmp .sc_done
.sc4:
    cmp ecx, 4
    jne .sc2
    mov r9d, 2
    jmp .sc_done
.sc2:
    cmp ecx, 2
    jne .sc_done
    mov r9d, 1
.sc_done:
    shl r9d, 6
    mov ecx, [r10+Mem.index]
    mov edx, [r10+Mem.disp]
    mov esi, [r10+Mem.base]
    test esi, esi
    jns .based
    ; no base: an absolute address, ModRM 00 reg 100, SIB with base 101 (disp32), no index unless given
    or eax, 4
    mov [rdi], al
    inc rdi
    test ecx, ecx
    js .abs_no_index
    and ecx, 7
    shl ecx, 3
    or ecx, r9d
    or ecx, 5
    mov [rdi], cl
    inc rdi
    jmp .abs_disp
.abs_no_index:
    mov byte [rdi], 0x25
    inc rdi
.abs_disp:
    cmp dword [r10+Mem.label], 0
    jl .abs_plain
    mov r11, rdi                      ; the 32-bit field is to get the label's address
.abs_plain:
    mov [rdi], edx
    add rdi, 4
    ret
.based:
    and esi, 7
    mov r8d, esi                      ; r8d = base & 7
    ; mod: 0 if disp == 0 and base & 7 != 5, else 1 if disp fits 8 bits, else 2   (esi)
    test edx, edx
    jne .mod_nonzero
    cmp r8d, 5
    jne .mod0
.mod_nonzero:
    movsx esi, dl
    cmp esi, edx
    mov esi, 1                        ; (mov leaves the flags alone)
    je .mod_set
    mov esi, 2
    jmp .mod_set
.mod0:
    xor esi, esi
.mod_set:
    shl esi, 6
    or eax, esi
    shr esi, 6                        ; esi = mod again, eax = mod << 6 | reg << 3
    test ecx, ecx                     ; SIB when there is an index or the base is rsp/r12
    jns .sib
    cmp r8d, 4
    je .sib
    or eax, r8d                       ; no SIB: rm = base & 7
    mov [rdi], al
    inc rdi
    jmp .disp
.sib:
    or eax, 4
    mov [rdi], al
    inc rdi
    test ecx, ecx
    jns .have_index
    mov ecx, 4                        ; no index: the "none" encoding
.have_index:
    and ecx, 7
    shl ecx, 3
    or ecx, r9d
    or ecx, r8d
    mov [rdi], cl
    inc rdi
.disp:
    cmp esi, 1
    jne .disp32
    mov [rdi], dl
    inc rdi
    ret
.disp32:
    cmp esi, 2
    jne .disp_done
    mov [rdi], edx
    add rdi, 4
.disp_done:
    ret

; Local: emit_ins -- append the instruction in the buffer to the code segment
;   rsi = start of the buffer, rdi = cursor (end), r11 = address of a displacement needing
;   an FX_ABS32 fixup (0 for none), r10 = the Mem operand then (it gives label and addend)
;   rbx = position of the first byte in the code segment, r12 = start, r14 = Mem *, r15 = fixup field
emit_ins:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov r12, rsi
    mov r13, rdi
    mov r14, r10
    mov r15, r11
    movsxd rbx, dword [segs+SEG_CODE*Bytes_size+Bytes.len]
    lea rdi, [segs+SEG_CODE*Bytes_size]
    mov rsi, r12
    mov rdx, r13
    sub rdx, r12                      ; n = the instruction's length
    call bytes_put
    test r15, r15
    je .done
    sub r15, r12                      ; where the field is in the instruction
    lea edx, [rbx+r15]                ; and where in the code segment
    mov edi, FX_ABS32
    mov esi, SEG_CODE
    mov ecx, [r14+Mem.label]
    movsxd r8, dword [r14+Mem.disp]
    call fixup
.done:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; Local: rel_branch -- a jump or call with a 32-bit displacement to a label.
;   edi = first opcode byte, esi = second opcode byte or -1, edx = label
;   Emits the opcode, records an FX_REL32 fixup for the next four bytes, emits four zeros.
;   ebx = the label, r12d = second opcode byte
rel_branch:
    push rbx
    push r12
    push r13
    mov ebx, edx
    mov r12d, esi
    mov esi, edi
    lea rdi, [segs+SEG_CODE*Bytes_size]
    call put8
    cmp r12d, 0
    jl .one_byte
    lea rdi, [segs+SEG_CODE*Bytes_size]
    mov esi, r12d
    call put8
.one_byte:
    mov edi, FX_REL32
    mov esi, SEG_CODE
    mov edx, [segs+SEG_CODE*Bytes_size+Bytes.len]
    mov ecx, ebx
    xor r8d, r8d
    call fixup
    lea rdi, [segs+SEG_CODE*Bytes_size]
    xor esi, esi
    call put32
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Integer instructions
; ---------------------------------------------------------------------------

; void x_mov_rr(int d, int s)         edi = d, esi = s     mov d, s (64-bit; nothing if d == s)
x_mov_rr:
    cmp edi, esi
    je .same
    ENC_BEGIN
    mov r8d, esi
    mov r9d, edi
    xor r10d, r10d
    ENC_INS 0, F_W, 0x89
    ENC_END
.same:
    ret

; void x_mov_rr32(int d, int s)       edi = d, esi = s     mov d32, s32 (clears the high half)
x_mov_rr32:
    ENC_BEGIN
    mov r8d, esi
    mov r9d, edi
    xor r10d, r10d
    ENC_INS 0, 0, 0x89
    ENC_END

; void x_load(int d, Mem m, int size, bool sign)     edi = d, [rbp+16] = m, esi = size, dl = sign
;   Load of 1, 2, 4 or 8 bytes, extended to 64 bits (movzx / movsx / mov / movsxd).
x_load:
    ENC_BEGIN
    mov r8d, edi
    xor r9d, r9d
    lea r10, [rbp+16]
    movzx eax, dl                     ; eax = sign
    mov edx, F_0F
    cmp esi, 1
    jne .not1
    mov ecx, 0xB6                     ; movzx r32, byte
    test eax, eax
    je .go
    mov ecx, 0xBE                     ; movsx r64, byte
    or edx, F_W
    jmp .go
.not1:
    cmp esi, 2
    jne .not2
    mov ecx, 0xB7                     ; movzx r32, word
    test eax, eax
    je .go
    mov ecx, 0xBF                     ; movsx r64, word
    or edx, F_W
    jmp .go
.not2:
    cmp esi, 4
    jne .eight
    xor edx, edx
    mov ecx, 0x8B                     ; mov r32, dword
    test eax, eax
    je .go
    mov edx, F_W
    mov ecx, 0x63                     ; movsxd r64, dword
    jmp .go
.eight:
    mov edx, F_W
    mov ecx, 0x8B                     ; mov r64, qword
.go:
    xor esi, esi
    ENC_CALL
    ENC_END

; void x_store(Mem m, int s, int size)     [rbp+16] = m, edi = s, esi = size
x_store:
    ENC_BEGIN
    mov r8d, edi
    xor r9d, r9d
    lea r10, [rbp+16]
    xor edx, edx
    mov ecx, 0x89
    xor eax, eax                      ; eax = the legacy prefix
    cmp esi, 1
    jne .not1
    mov edx, F_BYTE
    mov ecx, 0x88                     ; mov byte, r8
    jmp .go
.not1:
    cmp esi, 2
    jne .not2
    mov eax, 0x66                     ; mov word, r16
    jmp .go
.not2:
    cmp esi, 4
    je .go
    mov edx, F_W                      ; mov qword, r64
.go:
    mov esi, eax
    ENC_CALL
    ENC_END

; void x_mov_ri(int d, int64_t v)     edi = d, rsi = v
;   xor r32, r32 for 0; mov r32, imm32 for 1 .. 0xffffffff; mov r/m64, imm32 (sign-extended)
;   when v fits in an int32; else movabs r64, imm64.   [rsp+32] = v
x_mov_ri:
    ENC_BEGIN
    mov [rsp+ENC_SCR], rsi
    mov r8d, edi
    mov r9d, edi
    xor r10d, r10d
    test rsi, rsi
    jne .nonzero
    ENC_INS 0, 0, 0x31
    jmp .end
.nonzero:
    mov rdi, rsp
    mov rax, 0xffffffff
    cmp rsi, rax
    ja .not_u32
    test r8d, 8
    je .u32_rex_done
    mov byte [rdi], 0x41              ; REX.B
    inc rdi
.u32_rex_done:
    mov eax, r8d
    and eax, 7
    add eax, 0xB8
    mov [rdi], al
    inc rdi
    mov [rdi], esi
    add rdi, 4
    jmp .end
.not_u32:
    movsxd rax, esi
    cmp rax, rsi
    jne .imm64
    xor r8d, r8d                      ; mov r/m64, imm32: reg field = /0, rm = d
    ENC_INS 0, F_W, 0xC7
    mov eax, [rsp+ENC_SCR]
    mov [rdi], eax
    add rdi, 4
    jmp .end
.imm64:
    mov eax, 0x48
    test r8d, 8
    je .rex64
    or eax, 1
.rex64:
    mov [rdi], al
    inc rdi
    mov eax, r8d
    and eax, 7
    add eax, 0xB8
    mov [rdi], al
    inc rdi
    mov rax, [rsp+ENC_SCR]
    mov [rdi], rax
    add rdi, 8
.end:
    xor r11d, r11d
    ENC_END

; void x_mov_mi(Mem m, int32_t v, int size)    [rbp+16] = m, edi = v, esi = size
;   mov byte/word/dword/qword [m], imm.   [rsp+32] = v, [rsp+40] = size
x_mov_mi:
    ENC_BEGIN
    mov [rsp+ENC_SCR], edi
    mov [rsp+ENC_SCR2], esi
    xor r8d, r8d
    xor r9d, r9d
    lea r10, [rbp+16]
    xor edx, edx
    mov ecx, 0xC7
    xor eax, eax                      ; eax = the legacy prefix
    cmp esi, 1
    jne .not1
    mov ecx, 0xC6
    jmp .go
.not1:
    cmp esi, 2
    jne .not2
    mov eax, 0x66
    jmp .go
.not2:
    cmp esi, 4
    je .go
    mov edx, F_W
.go:
    mov esi, eax
    ENC_CALL
    mov eax, [rsp+ENC_SCR]
    mov ecx, [rsp+ENC_SCR2]
    cmp ecx, 1
    jne .not_byte
    mov [rdi], al
    inc rdi
    jmp .end
.not_byte:
    cmp ecx, 2
    jne .dword
    mov [rdi], ax                     ; low byte, then the next: little-endian
    add rdi, 2
    jmp .end
.dword:
    mov [rdi], eax
    add rdi, 4
.end:
    ENC_END

; void x_lea(int d, Mem m)            edi = d, [rbp+16] = m
x_lea:
    ENC_BEGIN
    mov r8d, edi
    xor r9d, r9d
    lea r10, [rbp+16]
    ENC_INS 0, F_W, 0x8D
    ENC_END

; void x_lea_label(int d, int label)       edi = d, esi = label
;   mov r32, imm32 with the label's address (FX_ABS32 fixup on the immediate).
;   [rsp+32 ..] = a Mem holding just the label, for emit_ins
x_lea_label:
    ENC_BEGIN
    mov [rsp+ENC_SCR+Mem.label], esi
    mov dword [rsp+ENC_SCR+Mem.disp], 0
    lea r10, [rsp+ENC_SCR]
    mov rax, rsp                      ; cursor
    test edi, 8
    je .no_rex
    mov byte [rax], 0x41
    inc rax
.no_rex:
    and edi, 7
    add edi, 0xB8
    mov [rax], dil
    inc rax
    mov r11, rax                      ; the immediate gets the fixup
    mov dword [rax], 0
    add rax, 4
    mov rdi, rax
    ENC_END

; void x_alu_rr(int op, int d, int s)      edi = op, esi = d, edx = s     op d, s (64-bit)
x_alu_rr:
    ENC_BEGIN
    mov r8d, edx
    mov r9d, esi
    lea eax, [rdi*8+1]                ; opcode: op * 8 + 1
    xor r10d, r10d
    ENC_INS 0, F_W, eax
    ENC_END

; void x_alu_rr32(int op, int d, int s)    edi = op, esi = d, edx = s     op d32, s32
x_alu_rr32:
    ENC_BEGIN
    mov r8d, edx
    mov r9d, esi
    lea eax, [rdi*8+1]
    xor r10d, r10d
    ENC_INS 0, 0, eax
    ENC_END

; void x_alu_rm(int op, int d, Mem m)      edi = op, esi = d, [rbp+16] = m     op d, [m]
x_alu_rm:
    ENC_BEGIN
    mov r8d, esi
    xor r9d, r9d
    lea eax, [rdi*8+3]                ; opcode: op * 8 + 3
    lea r10, [rbp+16]
    ENC_INS 0, F_W, eax
    ENC_END

; void x_alu_ri(int op, int d, int64_t v)  edi = op, esi = d, rdx = v (fits in 32 bits)
;   op d, imm8 (0x83) when v is in -128..127, else imm32 (0x81).   [rsp+32] = v
x_alu_ri:
    ENC_BEGIN
    mov [rsp+ENC_SCR], rdx
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    movsx rax, dl
    cmp rax, rdx
    jne .imm32
    ENC_INS 0, F_W, 0x83
    mov al, [rsp+ENC_SCR]
    mov [rdi], al
    inc rdi
    jmp .end
.imm32:
    ENC_INS 0, F_W, 0x81
    mov eax, [rsp+ENC_SCR]
    mov [rdi], eax
    add rdi, 4
.end:
    ENC_END

; void x_alu_mi(int op, Mem m, int32_t v)  edi = op, [rbp+16] = m, esi = v     op qword [m], imm
x_alu_mi:
    ENC_BEGIN
    mov [rsp+ENC_SCR], esi
    mov r8d, edi
    xor r9d, r9d
    lea r10, [rbp+16]
    movsx eax, sil
    cmp eax, esi
    jne .imm32
    ENC_INS 0, F_W, 0x83
    mov al, [rsp+ENC_SCR]
    mov [rdi], al
    inc rdi
    jmp .end
.imm32:
    ENC_INS 0, F_W, 0x81
    mov eax, [rsp+ENC_SCR]
    mov [rdi], eax
    add rdi, 4
.end:
    ENC_END

; void x_test_rr(int a, int b)        edi = a, esi = b     test a, b
x_test_rr:
    ENC_BEGIN
    mov r8d, esi
    mov r9d, edi
    xor r10d, r10d
    ENC_INS 0, F_W, 0x85
    ENC_END

; void x_imul_rr(int d, int s)        edi = d, esi = s     imul d, s
x_imul_rr:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0, F_W|F_0F, 0xAF
    ENC_END

; void x_imul_rri(int d, int s, int32_t v)   edi = d, esi = s, edx = v     imul d, s, imm
x_imul_rri:
    ENC_BEGIN
    mov [rsp+ENC_SCR], edx
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    movsx eax, dl
    cmp eax, edx
    jne .imm32
    ENC_INS 0, F_W, 0x6B
    mov al, [rsp+ENC_SCR]
    mov [rdi], al
    inc rdi
    jmp .end
.imm32:
    ENC_INS 0, F_W, 0x69
    mov eax, [rsp+ENC_SCR]
    mov [rdi], eax
    add rdi, 4
.end:
    ENC_END

; void x_unary(int ext, int r)        edi = ext, esi = r     F7 /ext: not, neg, mul, imul, div, idiv
x_unary:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0, F_W, 0xF7
    ENC_END

; void x_cqo(void)
x_cqo:
    ENC_BEGIN
    mov word [rsp], 0x9948            ; 48 99
    lea rdi, [rsp+2]
    xor r11d, r11d
    ENC_END

; void x_shift_cl(int ext, int r)     edi = ext, esi = r     D3 /ext: shl, shr, sar by cl
x_shift_cl:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0, F_W, 0xD3
    ENC_END

; void x_shift_ri(int ext, int r, int n)   edi = ext, esi = r, edx = n     C1 /ext ib
x_shift_ri:
    ENC_BEGIN
    mov [rsp+ENC_SCR], edx
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0, F_W, 0xC1
    mov al, [rsp+ENC_SCR]
    mov [rdi], al
    inc rdi
    ENC_END

; void x_setcc(int cc, int r)         edi = cc, esi = r     setcc r8, then movzx r, r8
x_setcc:
    ENC_BEGIN
    mov [rsp+ENC_SCR], esi
    xor r8d, r8d
    mov r9d, esi
    xor r10d, r10d
    lea ecx, [rdi+0x90]
    mov esi, 0
    mov edx, F_0F|F_BYTE
    ENC_CALL
    mov rsi, rsp
    call emit_ins
    mov edi, [rsp+ENC_SCR]
    mov esi, edi
    leave
    jmp x_movzx8

; void x_movzx8(int d, int s)         edi = d, esi = s     movzx d32, s8
x_movzx8:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0, F_0F|F_BYTE, 0xB6
    ENC_END

; void x_ext(int r, int size, bool sign)   edi = r, esi = size, dl = sign
;   Sign- or zero-extend the low `size` bytes of r to the whole register.
x_ext:
    cmp esi, 4
    jne .narrow
    test dl, dl
    jne .movsxd
    mov esi, edi                      ; unsigned 32 bits: mov r32, r32
    jmp x_mov_rr32
.movsxd:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, edi
    xor r10d, r10d
    ENC_INS 0, F_W, 0x63
    ENC_END
.narrow:
    cmp esi, 1
    je .size_ok
    cmp esi, 2
    jne .nothing                      ; 8 (or anything else): nothing to do
.size_ok:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, edi
    xor r10d, r10d
    movzx eax, dl
    mov edx, F_0F
    cmp esi, 1
    jne .word
    or edx, F_BYTE
    mov ecx, 0xB6                     ; movzx r32, r8
    test eax, eax
    je .go
    mov ecx, 0xBE                     ; movsx r64, r8
    or edx, F_W
    jmp .go
.word:
    mov ecx, 0xB7                     ; movzx r32, r16
    test eax, eax
    je .go
    mov ecx, 0xBF                     ; movsx r64, r16
    or edx, F_W
.go:
    xor esi, esi
    ENC_CALL
    ENC_END
.nothing:
    ret

; void x_inc_m(Mem m)                 [rbp+16] = m     inc qword [m]
x_inc_m:
    ENC_BEGIN
    xor r8d, r8d
    xor r9d, r9d
    lea r10, [rbp+16]
    ENC_INS 0, F_W, 0xFF
    ENC_END

; void x_dec_m(Mem m)                 [rbp+16] = m     dec qword [m]
x_dec_m:
    ENC_BEGIN
    mov r8d, 1
    xor r9d, r9d
    lea r10, [rbp+16]
    ENC_INS 0, F_W, 0xFF
    ENC_END

; void x_push(int r)                  edi = r
x_push:
    mov esi, 0x50
    jmp push_pop

; void x_pop(int r)                   edi = r
x_pop:
    mov esi, 0x58
    ; falls into push_pop

; Local: push_pop -- [REX.B] (base + (r & 7)).   edi = r, esi = base opcode
push_pop:
    ENC_BEGIN
    mov rax, rsp
    test edi, 8
    je .no_rex
    mov byte [rax], 0x41
    inc rax
.no_rex:
    and edi, 7
    add edi, esi
    mov [rax], dil
    inc rax
    mov rdi, rax
    xor r11d, r11d
    ENC_END

; void x_ret(void)
x_ret:
    mov esi, 0xC3
    jmp one_byte

; void x_leave(void)
x_leave:
    mov esi, 0xC9
    ; falls into one_byte

; Local: one_byte -- put8(CODE, esi)
one_byte:
    lea rdi, [segs+SEG_CODE*Bytes_size]
    jmp put8

; void x_jmp(int label)               edi = label      jmp rel32
x_jmp:
    mov edx, edi
    mov edi, 0xE9
    mov esi, -1
    jmp rel_branch

; void x_jcc(int cc, int label)       edi = cc, esi = label     jcc rel32 (0F 80+cc)
x_jcc:
    mov edx, esi
    lea esi, [rdi+0x80]
    mov edi, 0x0F
    jmp rel_branch

; void x_call(int label)              edi = label      call rel32
x_call:
    mov edx, edi
    mov edi, 0xE8
    mov esi, -1
    jmp rel_branch

; void x_call_r(int r)                edi = r          call r
x_call_r:
    mov r8d, 2
    jmp ff_form

; void x_jmp_r(int r)                 edi = r          jmp r
x_jmp_r:
    mov r8d, 4
    ; falls into ff_form

; Local: ff_form -- FF /ext on a register (no REX.W).   edi = r, r8d = ext
ff_form:
    ENC_BEGIN
    mov r9d, edi
    xor r10d, r10d
    ENC_INS 0, 0, 0xFF
    ENC_END

; void x_ud2(void)
x_ud2:
    ENC_BEGIN
    mov word [rsp], 0x0B0F            ; 0F 0B
    lea rdi, [rsp+2]
    xor r11d, r11d
    ENC_END

; void x_cmov(int cc, int d, int s)   edi = cc, esi = d, edx = s     cmovcc d, s
x_cmov:
    ENC_BEGIN
    mov r8d, esi
    mov r9d, edx
    lea eax, [rdi+0x40]
    xor r10d, r10d
    ENC_INS 0, F_W|F_0F, eax
    ENC_END

; ---------------------------------------------------------------------------
; SSE. The prefix picks the scalar type: F2 = double, F3 = float (f32 != 0).
; ---------------------------------------------------------------------------

; Local: sse_prefix -- esi = the scalar-prefix for the f32 flag in eax (0 = double)
;   returns esi = 0xF2 (eax == 0) or 0xF3
sse_prefix:
    mov esi, 0xF2
    test eax, eax
    je .done
    mov esi, 0xF3
.done:
    ret

; void x_movf_rm(int x, Mem m, int f32)     edi = x, [rbp+16] = m, esi = f32     movsd/movss x, [m]
x_movf_rm:
    mov eax, 0x10
    jmp movf_mem

; void x_movf_mr(Mem m, int x, int f32)     [rbp+16] = m, edi = x, esi = f32     movsd/movss [m], x
x_movf_mr:
    mov eax, 0x11
    ; falls into movf_mem

; Local: movf_mem -- F2/F3 0F eax with a memory operand.   edi = the xmm register, esi = f32, eax = opcode
movf_mem:
    ENC_BEGIN
    mov r8d, edi
    xor r9d, r9d
    lea r10, [rbp+16]
    mov ecx, eax
    xor eax, eax
    test esi, esi
    setne al
    call sse_prefix
    mov edx, F_0F
    ENC_CALL
    ENC_END

; void x_movf_rr(int d, int s)        edi = d, esi = s     movaps d, s (66 0F 28; nothing if d == s)
x_movf_rr:
    cmp edi, esi
    je .same
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0x66, F_0F, 0x28
    ENC_END
.same:
    ret

; void x_fop(int op, int d, int s, int f32)   edi = op, esi = d, edx = s, ecx = f32
;   op d, s with op = 0x58 add, 0x59 mul, 0x5C sub, 0x5E div, 0x51 sqrt
x_fop:
    ENC_BEGIN
    mov r8d, esi
    mov r9d, edx
    mov eax, ecx
    mov ecx, edi
    xor r10d, r10d
    jmp sse_op

; void x_fop_m(int op, int d, Mem m, int f32)   edi = op, esi = d, [rbp+16] = m, edx = f32
x_fop_m:
    ENC_BEGIN
    mov r8d, esi
    xor r9d, r9d
    mov eax, edx
    mov ecx, edi
    lea r10, [rbp+16]
    ; falls into sse_op (it is inside the frame the caller above has already built)

; Local: sse_op -- the shared tail of x_fop and x_fop_m, inside the builder frame.
;   ecx = opcode, eax = f32, r8d/r9d/r10 set for `ins`
sse_op:
    test eax, eax
    setne al
    movzx eax, al
    call sse_prefix
    mov edx, F_0F
    ENC_CALL
    ENC_END

; void x_ucomi(int a, int b, int f32)     edi = a, esi = b, edx = f32     ucomisd (66) / ucomiss
x_ucomi:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    mov esi, 0x66
    test edx, edx
    je .go
    xor esi, esi
.go:
    mov edx, F_0F
    mov ecx, 0x2E
    ENC_CALL
    ENC_END

; void x_cvtsi2f(int x, int r, int f32)   edi = x, esi = r, edx = f32     cvtsi2sd/ss x, r64
x_cvtsi2f:
    mov ecx, 0x2A
    jmp cvt_w

; void x_cvttf2si(int r, int x, int f32)  edi = r, esi = x, edx = f32     cvttsd2si/cvttss2si r64, x
x_cvttf2si:
    mov ecx, 0x2C
    ; falls into cvt_w

; Local: cvt_w -- F2/F3 REX.W 0F ecx, ModRM reg = edi, rm = esi.   edx = f32
cvt_w:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    mov eax, edx
    test eax, eax
    setne al
    movzx eax, al
    call sse_prefix
    mov edx, F_W|F_0F
    ENC_CALL
    ENC_END

; void x_cvtf2f(int d, int s, int to_f32)   edi = d, esi = s, edx = to_f32     cvtsd2ss / cvtss2sd
x_cvtf2f:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    mov esi, 0xF3                     ; to double: cvtss2sd (F3 0F 5A)
    test edx, edx
    je .go
    mov esi, 0xF2                     ; to float: cvtsd2ss (F2 0F 5A)
.go:
    mov edx, F_0F
    mov ecx, 0x5A
    ENC_CALL
    ENC_END

; void x_movq_xr(int x, int r)        edi = x, esi = r     movq xmm, r64 (66 REX.W 0F 6E)
x_movq_xr:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0x66, F_W|F_0F, 0x6E
    ENC_END

; void x_movq_rx(int r, int x)        edi = r, esi = x     movq r64, xmm (66 REX.W 0F 7E)
x_movq_rx:
    ENC_BEGIN
    mov r8d, esi                      ; the xmm register is in the reg field
    mov r9d, edi
    xor r10d, r10d
    ENC_INS 0x66, F_W|F_0F, 0x7E
    ENC_END

; void x_xorp(int d, int s)           edi = d, esi = s     xorpd d, s
x_xorp:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0x66, F_0F, 0x57
    ENC_END

; void x_andp(int d, int s)           edi = d, esi = s     andpd d, s
x_andp:
    ENC_BEGIN
    mov r8d, edi
    mov r9d, esi
    xor r10d, r10d
    ENC_INS 0x66, F_0F, 0x54
    ENC_END

section .note.GNU-stack noexec
