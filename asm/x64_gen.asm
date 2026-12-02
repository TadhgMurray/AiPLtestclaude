; The native code generator proper, written by hand in x86-64 assembly (NASM). It
; replaces src/x64_gen.c as a whole: it turns the checked program (core.h) into
; x86-64 machine code through the encoder of x64.h, following the same rules as
; emit_c.c: evaluating an expression gives an owned value; a callee owns its
; parameters and releases them; run-time functions only borrow. Its global entry
; points are those of x64_gen.h and x64.h:
;     void x64_build(const char *out);
;     int func_label(Func *f);
;     int box_thunk(Func *impl);
;
; Shape of the generated code: every variable and temporary lives in a slot of the
; stack frame (rbp-relative), or in a register for the hottest whole-number and
; float variables; scalar results travel in rax / xmm0; values bigger than a word
; (tuples, structs, ranges, interface values, optionals held by value) live in memory
; and are passed by pointer.
;
; Conventions of this file
; - System V AMD64 calling convention throughout. Between the functions of this
;   file, the structures that the C passes by value are passed by pointer instead:
;     VL  (a location of a value, 32 bytes): `VL *`; a function that gives back a
;         VL takes the address to write it to as its first argument (rdi), which
;         is also what the C calling convention does for a returned VL;
;     Mem (a memory operand of the encoder, 20 bytes): built in place by mb / mbi /
;         mabs (which return it through a hidden pointer), and handed to the encoder
;         on the stack, as the System V rules want for a 20-byte structure: the
;         helpers callmb / callm (macros X*_B / X*_P) do that.
; - Booleans are returned as 0 / 1 in all of eax.
; - GENTER / GLEAVE (x64_gen_macros.inc) save rbp, rbx, r12-r15; [rsp .. rsp+31]
;   is the outgoing Mem area, a function's locals start at [rsp+LOC]. Each function
;   names its locals with %define just before its code.
; - The registers of the generated code are G_RAX .. G_R15 (x64_gen_defs.inc).

%include "layouts.inc"
%include "x64_gen_defs.inc"
%include "x64_gen_macros.inc"

default rel
bits 64

; the encoder, labels and segments (x64_enc.c)
extern segs, seg_base
extern bytes_put, bytes_zero, bytes_align, put8, put32, put64
extern new_label, bind_label, bind_label_at, label_addr, abs_label
extern apply_fixups, mb, mbi, mabs
extern x_mov_rr, x_mov_rr32, x_load, x_store, x_mov_ri, x_mov_mi, x_lea, x_lea_label
extern x_alu_rr, x_alu_rm, x_alu_ri, x_alu_mi, x_test_rr, x_imul_rr, x_imul_rri
extern x_unary, x_cqo, x_shift_cl, x_shift_ri, x_setcc, x_movzx8, x_ext, x_inc_m
extern x_push, x_pop, x_ret, x_leave, x_jmp, x_jcc, x_call, x_call_r, x_ud2, x_cmov
extern x_movf_rm, x_movf_mr, x_movf_rr, x_fop, x_fop_m, x_ucomi, x_cvtsi2f, x_cvttf2si
extern x_cvtf2f, x_xorp, x_andp
; the run-time image and the executable (x64_elf.c)
extern rt_image_end, write_executable
; types, layouts and tables (x64_types.c)
extern pmap_get, pmap_put, tl, managed, td_label, cls_label, strlit_label, cstr_label
extern const_label, put_addr, record_td, rec_drop_thunk_at, enum_const_label, rt
extern emit_type_tables
; emit_c.c
extern find_unique_locals, uq_is_fresh
; the rest of the compiler
extern xalloc, xgrow, xfmt, fatal, error_at, src_path, error_count
extern type_info, type_is_boxed_enum, type_opt_is_pointer, type_is_float, type_is_int
extern type_is_signed, type_is_number, type_str
extern t_void, t_bool, t_int, t_float, t_string, t_byte, t_f32, t_i32
extern opt_checked, init_func, main_func, all_funcs, modules
; the C library
extern memcpy, memset, strcmp, strlen, qsort, getenv, fopen, fprintf, fclose, exit

global x64_build, func_label, box_thunk

; FATAL "text": fatal("text") from anywhere (it does not return)
%macro FATAL 1
    and rsp, -16
    STR rdi, %1
    xor eax, eax
    call fatal
%endmacro

; ======================================================================== state

section .bss
alignb 8
fn:             resq 1          ; Func *: the function being generated (NULL in thunks)
fdepth:         resd 1          ; bytes of the frame in use below rbp
fmax:           resd 1          ; the most fdepth has been in this function
out_max:        resd 1          ; bytes of outgoing stack arguments needed
ret_label:      resd 1
top_label:      resd 1          ; the start of the body (self tail calls jump here)
sret_slot:      resd 1          ; frame slot of the hidden result pointer
self_slot:      resd 1          ; frame slot of a lambda's closure
frame_patch:    resd 1          ; code offset of the frame size in `sub rsp, imm32`
alignb 8
var_locs:       resb PMap_size  ; CVar -> VL *
locs:           resb Vec_size   ; VEC(LocKey): the source locations stops refer to
stubs:          resb Vec_size   ; VEC(Stub): cold code at the end of the function
reg_of:         resb PMap_size  ; CVar -> int *: the register of a variable (xmm n is 100 + n)
n_saved:        resd 1          ; how many of var_gprs this function uses
n_fregs:        resd 1          ; float registers in use: xmm8 ..
gpr_slot:       resd 5
freg_home:      resd 8
scope:          resq 1          ; Sc *: the innermost scope
func_labels:    resb PMap_size  ; Func -> int *
int_depth:      resd 1          ; scratch registers in use by two_operands (int_scratch)
flt_depth:      resd 1          ; ... (xmm2 ..)
no_stripe_once: resb 1          ; a write: the stripe was tested before the bounds
alignb 8
pending:        resb Vec_size   ; VEC(Pending): code made between functions
clo_infos:      resb PMap_size  ; Func -> CloInfo *
lambdas_seen:   resb Vec_size   ; VEC(Func *)
funcref_clos:   resb PMap_size  ; Func -> int *
gen_nyields:    resd 1
alignb 8
yields:         resb Vec_size   ; VEC(YieldPt)
gen_slot:       resb VL_size    ; a generator's state block, and where its value goes
out_slot:       resb VL_size
cands:          resb Vec_size   ; VEC(Cand)
cand_of:        resb PMap_size  ; CVar -> index + 1 in cands
code_map:       resb Vec_size   ; VEC(MapEnt)
box_thunks:     resb PMap_size  ; Func -> int *

section .rodata
align 4
var_gprs:       dd G_RBX, G_R12, G_R13, G_R14, G_R15
gpr_args:       dd G_RDI, G_RSI, G_RDX, G_RCX, G_R8, G_R9
int_scratch:    dd G_RSI, G_RDI, G_R8, G_R9

section .text

; ======================================================================== small helpers

; callmb: call the encoder function rax with a Mem argument mb(r10d, r11d) and the
; integer arguments rdi, rsi, rdx, rcx. The Mem is built at [rsp] where the callee
; expects a structure passed in memory.
;   rbx = the function, r12-r15 = its register arguments while mb runs
callmb:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 32
    mov rbx, rax
    mov r12, rdi
    mov r13, rsi
    mov r14, rdx
    mov r15, rcx
    mov rdi, rsp
    mov esi, r10d
    mov edx, r11d
    call mb
    mov rdi, r12
    mov rsi, r13
    mov rdx, r14
    mov rcx, r15
    call rbx
    add rsp, 32
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; callm: call the encoder function rax with the Mem at r11 (copied to [rsp]) and the
; integer arguments rdi, rsi, rdx, rcx.
callm:
    sub rsp, 24
    mov r10d, [r11 + Mem.base]
    mov [rsp + Mem.base], r10d
    mov r10d, [r11 + Mem.index]
    mov [rsp + Mem.index], r10d
    mov r10d, [r11 + Mem.scale]
    mov [rsp + Mem.scale], r10d
    mov r10d, [r11 + Mem.disp]
    mov [rsp + Mem.disp], r10d
    mov r10d, [r11 + Mem.label]
    mov [rsp + Mem.label], r10d
    call rax
    add rsp, 24
    ret

; void *vslot(void *vec, int esize)
;   Room for one more element at the end of a VEC(T) with sizeof(T) = esize: grows
;   it as vec_push does (to 8, then doubling) and returns the new element's address;
;   len is incremented. rbx = vec, r12 = esize, r13d = the new capacity
vslot:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    movsxd r12, esi
    mov eax, [rbx + Vec.len]
    cmp eax, [rbx + Vec.cap]
    jne .room
    mov r13d, [rbx + Vec.cap]
    add r13d, r13d
    jnz .grow
    mov r13d, 8
.grow:
    mov rdi, [rbx + Vec.data]
    movsxd rsi, dword [rbx + Vec.cap]
    imul rsi, r12
    movsxd rdx, r13d
    imul rdx, r12
    call xgrow
    mov [rbx + Vec.data], rax
    mov [rbx + Vec.cap], r13d
.room:
    movsxd rax, dword [rbx + Vec.len]
    imul rax, r12
    add rax, [rbx + Vec.data]
    inc dword [rbx + Vec.len]
    pop r13
    pop r12
    pop rbx
    ret

; static bool chk(CExpr *e): a run-time test is needed (not proved, or --checked)
;   rdi = e
chk:
    xor eax, eax
    cmp byte [rdi + CExpr.checked], 0
    je .done
    inc eax
    cmp byte [rdi + CExpr.proved], 0
    je .done
    movzx eax, byte [rel opt_checked]
.done:
    ret

; static bool par_chk(CExpr *e): in a parallel task, the index must stay in the
; pass's own stripe, unless that was proved.   rdi = e
par_chk:
    xor eax, eax
    cmp byte [rdi + CExpr.par_check], 0
    je .done
    inc eax
    cmp byte [rdi + CExpr.par_proved], 0
    je .done
    movzx eax, byte [rel opt_checked]
.done:
    ret

; static int al(int n, int a): n rounded up to a multiple of a   (edi = n, esi = a)
align_up:
    lea eax, [rdi + rsi - 1]
    cdq
    idiv esi
    imul eax, esi
    ret

; int vc_of(Type *t) = tl(t)->vc  (the C's vc(t))
vc_of:
    sub rsp, 8
    call tl
    mov eax, [rax + TL.vc]
    add rsp, 8
    ret

; int size_of(Type *t) = tl(t)->size
size_of:
    sub rsp, 8
    call tl
    mov eax, [rax + TL.size]
    add rsp, 8
    ret

; bool is_mem(VL *l): L_FRAME, L_IND, L_ABS or L_RMEM
is_mem:
    mov ecx, [rdi + VL.k]
    xor eax, eax
    cmp ecx, L_FRAME
    je .yes
    cmp ecx, L_IND
    je .yes
    cmp ecx, L_ABS
    je .yes
    cmp ecx, L_RMEM
    jne .no
.yes:
    inc eax
.no:
    ret

; ======================================================================== locations of values

; static VL lplus(VL l, int d): the location d bytes further on
;   rdi = out, rsi = l (may be the same), edx = d
lplus:
    VLCOPY rdi, rsi
    mov eax, [rdi + VL.k]
    cmp eax, L_FRAME
    je .off
    cmp eax, L_IND
    je .disp
    cmp eax, L_ABS
    je .disp
    cmp eax, L_RMEM
    je .disp
    FATAL "internal error: native code generator: offset into a value that is not in memory"
.off:
    add [rdi + VL.off], edx
    mov rax, rdi
    ret
.disp:
    add [rdi + VL.disp], edx
    mov rax, rdi
    ret

; static Mem lmem(VL l, int scratch): the memory operand of a location in memory; an
; L_IND loads its pointer into `scratch` first.
;   rdi = out (Mem *), rsi = l, edx = scratch.   rbx = out, r12 = l, r13d = scratch
lmem:
    GENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov eax, [r12 + VL.k]
    cmp eax, L_FRAME
    je .frame
    cmp eax, L_IND
    je .ind
    cmp eax, L_ABS
    je .abs
    cmp eax, L_RMEM
    je .rmem
    FATAL "internal error: native code generator: not a memory location"
.frame:
    mov rdi, rbx
    mov esi, G_RBP
    mov edx, [r12 + VL.off]
    call mb
    jmp .done
.ind:
    XLOAD_B r13d, G_RBP, [r12 + VL.off], 8, 0
    mov rdi, rbx
    mov esi, r13d
    mov edx, [r12 + VL.disp]
    call mb
    jmp .done
.abs:
    mov rdi, rbx
    mov esi, [r12 + VL.label]
    mov edx, [r12 + VL.disp]
    call mabs
    jmp .done
.rmem:
    mov rdi, rbx
    mov esi, [r12 + VL.reg]
    mov edx, [r12 + VL.disp]
    call mb
.done:
    mov rax, rbx
    GLEAVE

; static void lea_loc(int r, VL l): r = the address of the location
;   edi = r, rsi = l.   ebx = r, r12 = l
%define m_ rsp+LOC
lea_loc:
    GENTER 32
    mov ebx, edi
    mov r12, rsi
    mov eax, [r12 + VL.k]
    cmp eax, L_FRAME
    je .frame
    cmp eax, L_IND
    je .ind
    cmp eax, L_ABS
    je .abs
    cmp eax, L_ADDR
    je .abs
    cmp eax, L_RMEM
    je .rmem
    FATAL "internal error: native code generator: address of a value that is not in memory"
.frame:
    XLEA_B ebx, G_RBP, [r12 + VL.off]
    jmp .done
.ind:
    XLOAD_B ebx, G_RBP, [r12 + VL.off], 8, 0
    cmp dword [r12 + VL.disp], 0
    je .done
    XLEA_B ebx, ebx, [r12 + VL.disp]
    jmp .done
.abs:
    lea rdi, [m_]
    mov esi, [r12 + VL.label]
    mov edx, [r12 + VL.disp]
    call mabs
    XLEA_P ebx, m_
    jmp .done
.rmem:
    XLEA_B ebx, [r12 + VL.reg], [r12 + VL.disp]
.done:
    GLEAVE

; ======================================================================== the current function

; static int tmp(int size, int align): a fresh frame slot; returns its rbp offset
;   edi = size, esi = align
tmp:
    mov eax, 1
    cmp edi, 1
    cmovl edi, eax
    cmp esi, 1
    cmovl esi, eax
    mov eax, [rel fdepth]
    add eax, edi
    add eax, esi
    dec eax
    cdq
    idiv esi
    imul eax, esi                     ; al(fdepth + size, align)
    mov [rel fdepth], eax
    cmp eax, [rel fmax]
    jle .kept
    mov [rel fmax], eax
.kept:
    neg eax
    ret

; static VL tmp_for(Type *t): a slot for a value of type t (at least a word)
;   rdi = out, rsi = t.   rbx = out
tmp_for:
    push rbx
    mov rbx, rdi
    mov rdi, rsi
    call tl
    mov edi, [rax + TL.size]
    mov eax, 8
    cmp edi, eax
    cmovl edi, eax
    mov esi, 8
    call tmp
    LFRAME rbx, eax
    mov rax, rbx
    pop rbx
    ret

; static VL tmp8(void): a word-sized slot.   rdi = out
tmp8:
    push rbx
    mov rbx, rdi
    mov edi, 8
    mov esi, 8
    call tmp
    LFRAME rbx, eax
    mov rax, rbx
    pop rbx
    ret

; static void set_var(CVar *v, VL l): v lives at l from now on (var_locs)
;   rdi = v, rsi = l.   rbx = v, r12 = l
set_var:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov edi, VL_size
    call xalloc
    VLCOPY rax, r12
    lea rdi, [rel var_locs]
    mov rsi, rbx
    mov rdx, rax
    call pmap_put
    add rsp, 8
    pop r12
    pop rbx
    ret

; static VL var_loc(CVar *v): where a variable lives. A global gets its storage in
; the data segment the first time it is asked for (zero until its initializer runs).
;   rdi = out, rsi = v.   rbx = out, r12 = v, r13 = the data segment, r14 = tl(type),
;   r15d = the new label
var_loc:
    GENTER VL_size
    mov rbx, rdi
    mov r12, rsi
    lea rdi, [rel var_locs]
    call pmap_get
    test rax, rax
    je .none
    VLCOPY rbx, rax
    jmp .done
.none:
    cmp byte [r12 + CVar.is_global], 0
    je .missing
    lea r13, [rel segs + SEG_DATA * Bytes_size]
    mov rdi, [r12 + CVar.type]
    call tl
    mov r14, rax
    mov esi, [r14 + TL.align]
    mov eax, 8
    cmp esi, eax
    cmovl esi, eax
    mov rdi, r13
    call bytes_align
    NEWLABEL
    mov r15d, eax
    mov edi, r15d
    mov esi, SEG_DATA
    movsxd rdx, dword [r13 + Bytes.len]
    call bind_label_at
    mov esi, [r14 + TL.size]
    mov eax, 8
    cmp esi, eax
    cmovl esi, eax
    mov rdi, r13
    call bytes_zero
    LABS rbx, r15d, 0
    mov rdi, r12
    mov rsi, rbx
    call set_var
    jmp .done
.missing:
    STR rdi, "internal error: native code generator: variable `%s` has no storage"
    mov rsi, [r12 + CVar.name]
    xor eax, eax
    call fatal
.done:
    mov rax, rbx
    GLEAVE

; ======================================================================== source locations for stops

; static int locid(Loc l): the index of l in the location table (one of the last 64
; entries when it is already there)
;   rdi = file | line << 32, esi = col.   r8d = file, r9d = line, r10d = col
locid:
    mov r8d, edi
    mov r9, rdi
    shr r9, 32
    mov r10d, esi
    mov ecx, [rel locs + Vec.len]
    lea edx, [rcx - 64]               ; lowest index looked at: len - 64
    mov eax, ecx
    mov r11, [rel locs + Vec.data]
.look:
    dec eax
    js .add
    cmp eax, edx
    jl .add
    imul rsi, rax, LocKey_size
    cmp [r11 + rsi + LocKey.file], r8d
    jne .look
    cmp [r11 + rsi + LocKey.line], r9d
    jne .look
    cmp [r11 + rsi + LocKey.col], r10d
    jne .look
    ret
.add:
    push r8
    push r9
    push r10
    lea rdi, [rel locs]
    mov esi, LocKey_size
    call vslot
    pop r10
    pop r9
    pop r8
    mov [rax + LocKey.file], r8d
    mov [rax + LocKey.line], r9d
    mov [rax + LocKey.col], r10d
    mov eax, [rel locs + Vec.len]
    dec eax
    ret

; LOCID p: eax = locid(*p) for a Loc in memory at p
%macro LOCID 1
    mov rdi, [%1]
    mov esi, [%1 + 8]
    call locid
%endmacro

; ======================================================================== stops: cold code at the end of each function

; static int stub(int kind, int loc, int a, int64_t b): the label of a stop's cold
; code; overflow and division stops at the same place share one.
;   edi = kind, esi = loc, edx = a, rcx = b.   r12d..r15 = the arguments, ebx = label
stub:
    GENTER 0
    mov r12d, edi
    mov r13d, esi
    mov r14d, edx
    mov r15, rcx
    cmp r12d, ST_OVERFLOW
    je .share
    cmp r12d, ST_DIV
    jne .new
.share:
    mov rax, [rel stubs + Vec.data]
    mov ecx, [rel stubs + Vec.len]
.look:
    test ecx, ecx
    je .new
    cmp [rax + Stub.kind], r12d
    jne .next
    cmp [rax + Stub.loc], r13d
    jne .next
    mov eax, [rax + Stub.label]
    jmp .done
.next:
    add rax, Stub_size
    dec ecx
    jmp .look
.new:
    NEWLABEL
    mov ebx, eax
    lea rdi, [rel stubs]
    mov esi, Stub_size
    call vslot
    mov [rax + Stub.label], ebx
    mov [rax + Stub.kind], r12d
    mov [rax + Stub.loc], r13d
    mov [rax + Stub.a], r14d
    mov [rax + Stub.b], r15
    mov eax, ebx
.done:
    GLEAVE

; static void emit_stubs(void): the cold code of every stop of the function
;   ebx = index, r12 = the stub
emit_stubs:
    GENTER 0
    xor ebx, ebx
.loop:
    cmp ebx, [rel stubs + Vec.len]
    jge .end
    imul r12, rbx, Stub_size
    add r12, [rel stubs + Vec.data]
    BIND [r12 + Stub.label]
    mov eax, [r12 + Stub.kind]
    cmp eax, ST_OVERFLOW
    je .overflow
    cmp eax, ST_DIV
    je .div
    cmp eax, ST_SHIFT
    je .shift
    cmp eax, ST_INDEX
    je .index
    cmp eax, ST_INDEX_END
    je .index_end
    cmp eax, ST_FIT
    je .fit
    jmp .ud2
.overflow:
    movsxd rsi, dword [r12 + Stub.loc]
    MOVRI G_RDI, rsi
    X_CALL_RT "csn_stop_overflow"
    jmp .ud2
.div:
    movsxd rsi, dword [r12 + Stub.loc]
    MOVRI G_RDI, rsi
    X_CALL_RT "csn_stop_div"
    jmp .ud2
.shift:
    E x_mov_rr, G_RDI, G_RCX
    movsxd rsi, dword [r12 + Stub.loc]
    MOVRI G_RSI, rsi
    X_CALL_RT "csn_stop_shift"
    jmp .ud2
.index:                               ; index in rcx, the list or string in rax
    E x_mov_rr, G_RDI, G_RCX
    XLOAD_B G_RSI, G_RAX, 8, 8, 0
    movsxd rsi, dword [r12 + Stub.loc]
    MOVRI G_RDX, rsi
    movsxd rsi, dword [r12 + Stub.a]
    MOVRI G_RCX, rsi
    X_CALL_RT "csn_stop_index"
    jmp .ud2
.index_end:
    E x_mov_rr, G_RDI, G_RCX
    XLOAD_B G_RSI, G_RAX, 8, 8, 0
    movsxd rsi, dword [r12 + Stub.loc]
    MOVRI G_RDX, rsi
    X_CALL_RT "csn_stop_index_end"
    jmp .ud2
.fit:                                 ; the value in rax; a = unsigned source, b = type name label
    E x_mov_rr, G_RDI, G_RAX
    movsxd rsi, dword [r12 + Stub.a]
    MOVRI G_RSI, rsi
    E x_lea_label, G_RDX, [r12 + Stub.b]
    movsxd rsi, dword [r12 + Stub.loc]
    MOVRI G_RCX, rsi
    X_CALL_RT "csn_stop_fit"
.ud2:
    call x_ud2
    inc ebx
    jmp .loop
.end:
    mov dword [rel stubs + Vec.len], 0
    GLEAVE

; ======================================================================== calls that keep float variables

; static void xcall(int label): call label; the float variables (xmm8 ..), which
; every call clobbers, are saved to their home slots around it.
;   r12d = label, ebx = index
xcall:
    GENTER 0
    mov r12d, edi
    xor ebx, ebx
.save:
    cmp ebx, [rel n_fregs]
    jge .call
    lea rax, [rel freg_home]
    lea ecx, [rbx + 8]
    XMOVFMR_B G_RBP, [rax + rbx*4], ecx, 0
    inc ebx
    jmp .save
.call:
    E x_call, r12d
    xor ebx, ebx
.load:
    cmp ebx, [rel n_fregs]
    jge .done
    lea rax, [rel freg_home]
    lea ecx, [rbx + 8]
    XMOVFRM_B ecx, G_RBP, [rax + rbx*4], 0
    inc ebx
    jmp .load
.done:
    GLEAVE

; static void xcall_r(int r): the same for a call through register r
xcall_r:
    GENTER 0
    mov r12d, edi
    xor ebx, ebx
.save:
    cmp ebx, [rel n_fregs]
    jge .call
    lea rax, [rel freg_home]
    lea ecx, [rbx + 8]
    XMOVFMR_B G_RBP, [rax + rbx*4], ecx, 0
    inc ebx
    jmp .save
.call:
    E x_call_r, r12d
    xor ebx, ebx
.load:
    cmp ebx, [rel n_fregs]
    jge .done
    lea rax, [rel freg_home]
    lea ecx, [rbx + 8]
    XMOVFRM_B ecx, G_RBP, [rax + rbx*4], 0
    inc ebx
    jmp .load
.done:
    GLEAVE

; ======================================================================== loading and storing values

; static void load_int(int r, VL l, Type *t): a whole number (or pointer) into r
;   edi = r, rsi = l, rdx = t.   ebx = r, r12 = l, r13 = tl(t)
%define m_ rsp+LOC
load_int:
    GENTER 32
    mov ebx, edi
    mov r12, rsi
    mov rdi, rdx
    call tl
    mov r13, rax
    mov eax, [r12 + VL.k]
    cmp eax, L_IMM
    je .imm
    cmp eax, L_ADDR
    je .addr
    cmp eax, L_REG
    je .reg
    lea rdi, [m_]
    mov rsi, r12
    mov edx, G_R11
    call lmem
    movzx eax, byte [r13 + TL.sign]
    XLOAD_P ebx, m_, [r13 + TL.size], eax
    jmp .done
.imm:
    MOVRI ebx, [r12 + VL.imm]
    jmp .done
.addr:
    lea rdi, [m_]
    mov esi, [r12 + VL.label]
    mov edx, [r12 + VL.disp]
    call mabs
    XLEA_P ebx, m_
    jmp .done
.reg:
    E x_mov_rr, ebx, [r12 + VL.reg]
.done:
    GLEAVE

; static void load_flt(int x, VL l, Type *t): a float into xmm x
;   edi = x, rsi = l, rdx = t.   ebx = x, r12 = l, r13 = t
load_flt:
    GENTER 32
    mov ebx, edi
    mov r12, rsi
    mov r13, rdx
    cmp dword [r12 + VL.k], L_XREG
    jne .mem
    E x_movf_rr, ebx, [r12 + VL.reg]
    jmp .done
.mem:
    lea rdi, [m_]
    mov rsi, r12
    mov edx, G_R11
    call lmem
    mov rdi, r13
    call vc_of
    xor ecx, ecx
    cmp eax, VC_F32
    sete cl
    XMOVFRM_P ebx, m_, ecx
.done:
    GLEAVE

; static void store_int(VL l, Type *t, int r): r into the location
;   rdi = l, rsi = t, edx = r.   r12 = l, r13 = t, ebx = r
store_int:
    GENTER 32
    mov r12, rdi
    mov r13, rsi
    mov ebx, edx
    cmp dword [r12 + VL.k], L_REG
    jne .mem
    E x_mov_rr, [r12 + VL.reg], ebx
    jmp .done
.mem:
    lea rdi, [m_]
    mov rsi, r12
    mov edx, G_R10
    call lmem
    mov rdi, r13
    call size_of
    XSTORE_P m_, ebx, eax
.done:
    GLEAVE

; static void store_flt(VL l, Type *t, int x): xmm x into the location
;   rdi = l, rsi = t, edx = x.   r12 = l, r13 = t, ebx = x
store_flt:
    GENTER 32
    mov r12, rdi
    mov r13, rsi
    mov ebx, edx
    cmp dword [r12 + VL.k], L_XREG
    jne .mem
    E x_movf_rr, [r12 + VL.reg], ebx
    jmp .done
.mem:
    lea rdi, [m_]
    mov rsi, r12
    mov edx, G_R10
    call lmem
    mov rdi, r13
    call vc_of
    xor ecx, ecx
    cmp eax, VC_F32
    sete cl
    XMOVFMR_P m_, ebx, ecx
.done:
    GLEAVE

; static void copy_bytes(VL dst, VL src, int size): through rax, 8, then 4, then 1
; byte at a time
;   rdi = dst, rsi = src, edx = size.   r12d = size, ebx = i
%define s_ rsp+LOC              ; Mem of src
%define d_ rsp+LOC+24           ; Mem of dst
%define a_ rsp+LOC+48           ; s + i
%define b_ rsp+LOC+72           ; d + i
copy_bytes:
    GENTER 96
    mov r13, rdi
    mov r14, rsi
    mov r12d, edx
    lea rdi, [s_]
    mov rsi, r14
    mov edx, G_R11
    call lmem
    lea rdi, [d_]
    mov rsi, r13
    mov edx, G_R10
    call lmem
    xor ebx, ebx
    mov r15d, 8                       ; the piece size: 8, 4, then 1
.piece:
    lea eax, [rbx + r15]
    cmp eax, r12d
    jg .smaller
    lea rdi, [a_]
    lea rsi, [s_]
    lea rdx, [b_]
    lea rcx, [d_]
    mov r8d, ebx
    call two_mems_plus
    XLOAD_P G_RAX, a_, r15d, 0
    XSTORE_P b_, G_RAX, r15d
    add ebx, r15d
    jmp .piece
.smaller:
    cmp r15d, 1
    je .done
    shr r15d, 1                       ; 8 -> 4 -> 2: two is not a piece size
    cmp r15d, 2
    jne .piece
    mov r15d, 1
    jmp .piece
.done:
    GLEAVE

; two_mems_plus: *rdi = *rsi and *rdx = *rcx, each with disp += r8d (a leaf)
two_mems_plus:
    mov eax, [rsi + Mem.base]
    mov [rdi + Mem.base], eax
    mov eax, [rsi + Mem.index]
    mov [rdi + Mem.index], eax
    mov eax, [rsi + Mem.scale]
    mov [rdi + Mem.scale], eax
    mov eax, [rsi + Mem.disp]
    add eax, r8d
    mov [rdi + Mem.disp], eax
    mov eax, [rsi + Mem.label]
    mov [rdi + Mem.label], eax
    mov eax, [rcx + Mem.base]
    mov [rdx + Mem.base], eax
    mov eax, [rcx + Mem.index]
    mov [rdx + Mem.index], eax
    mov eax, [rcx + Mem.scale]
    mov [rdx + Mem.scale], eax
    mov eax, [rcx + Mem.disp]
    add eax, r8d
    mov [rdx + Mem.disp], eax
    mov eax, [rcx + Mem.label]
    mov [rdx + Mem.label], eax
    ret

; static void zero_bytes(VL dst, int size): rax = 0, then 8 bytes and 1 byte at a time
;   rdi = dst, esi = size.   r12d = size, ebx = i
%define d_ rsp+LOC
%define b_ rsp+LOC+24
zero_bytes:
    GENTER 48
    mov r12d, esi
    mov rsi, rdi
    lea rdi, [d_]
    mov edx, G_R10
    call lmem
    MOVRI G_RAX, 0
    xor ebx, ebx
    mov r15d, 8
.piece:
    lea eax, [rbx + r15]
    cmp eax, r12d
    jg .smaller
    lea rdi, [b_]
    lea rsi, [d_]
    mov rdx, rdi                      ; (the second copy is not needed: same target)
    mov rcx, rsi
    mov r8d, ebx
    call two_mems_plus
    XSTORE_P b_, G_RAX, r15d
    add ebx, r15d
    jmp .piece
.smaller:
    cmp r15d, 1
    je .done
    mov r15d, 1
    jmp .piece
.done:
    GLEAVE

; static void load_v(VL l, Type *t): the value at l into rax / xmm0
;   rdi = l, rsi = t.   rbx = l, r12 = t
load_v:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rsi
    call vc_of
    cmp eax, VC_INT
    je .int
    cmp eax, VC_F64
    je .flt
    cmp eax, VC_F32
    jne .done
.flt:
    xor edi, edi
    mov rsi, rbx
    mov rdx, r12
    call load_flt
    jmp .done
.int:
    mov edi, G_RAX
    mov rsi, rbx
    mov rdx, r12
    call load_int
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void store_v(VL l, Type *t): rax / xmm0 to l
;   rdi = l, rsi = t.   rbx = l, r12 = t
store_v:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rsi
    call vc_of
    cmp eax, VC_INT
    je .int
    cmp eax, VC_F64
    je .flt
    cmp eax, VC_F32
    jne .done
.flt:
    mov rdi, rbx
    mov rsi, r12
    xor edx, edx
    call store_flt
    jmp .done
.int:
    mov rdi, rbx
    mov rsi, r12
    mov edx, G_RAX
    call store_int
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void copy_loc(VL dst, VL src, Type *t): copy a value (no change to reference
; counts); clobbers rax, xmm0.   rdi = dst, rsi = src, rdx = t.   rbx, r12, r13 = them
copy_loc:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rdi, rdx
    call tl
    mov ecx, [rax + TL.vc]
    cmp ecx, VC_AGG
    je .agg
    cmp ecx, VC_VOID
    je .done
    mov rdi, r12
    mov rsi, r13
    call load_v
    mov rdi, rbx
    mov rsi, r13
    call store_v
    jmp .done
.agg:
    mov rdi, rbx
    mov rsi, r12
    mov edx, [rax + TL.size]
    call copy_bytes
.done:
    pop r13
    pop r12
    pop rbx
    ret

; static void norm(int r, Type *t): a whole number in r back to the width of its type
;   edi = r, rsi = t.   ebx = r
norm:
    push rbx
    mov ebx, edi
    mov rdi, rsi
    call tl
    mov esi, [rax + TL.size]
    cmp esi, 8
    jge .done
    cmp dword [rax + TL.vc], VC_INT
    jne .done
    movzx edx, byte [rax + TL.sign]
    mov edi, ebx
    call x_ext
.done:
    pop rbx
    ret

; ======================================================================== retain and release

; static void retain_rax(void): a counted block whose pointer is in rax is counted
; once more (rax is kept); null and static (negative count) blocks are skipped
;   ebx = the skip label
retain_rax:
    GENTER 0
    NEWLABEL
    mov ebx, eax
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_E, ebx
    XALUMI_B ALU_CMP, G_RAX, 0, 0
    E x_jcc, CC_L, ebx
    XINC_B G_RAX, 0
    BIND ebx
    GLEAVE

; static void release_rax(Type *t): release the value of pointer-like type t held in
; rax (clobbers everything)
;   rbx = t, r12d = the done label
release_rax:
    GENTER 0
    mov rbx, rdi
    cmp dword [rbx + Type.kind], TY_OPT
    jne .kind
    mov rbx, [rbx + Type.elem]
.kind:
    cmp dword [rbx + Type.kind], TY_ENUM
    jne .counted
    ; a boxed enum: the run time knows the cases
    E x_mov_rr, G_RSI, G_RAX
    mov rdi, rbx
    call td_label
    E x_lea_label, G_RDI, eax
    XCALL_RT "csn_benum_release"
    jmp .out
.counted:
    NEWLABEL
    mov r12d, eax
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_E, r12d
    XLOAD_B G_RCX, G_RAX, 0, 8, 0
    E x_test_rr, G_RCX, G_RCX
    E x_jcc, CC_LE, r12d
    ALURI ALU_SUB, G_RCX, 1
    XSTORE_B G_RAX, 0, G_RCX, 8
    E x_jcc, CC_NE, r12d
    E x_mov_rr, G_RDI, G_RAX
    mov eax, [rbx + Type.kind]
    cmp eax, TY_STRING
    je .str
    cmp eax, TY_LIST
    je .list
    cmp eax, TY_MAP
    je .map
    cmp eax, TY_SET
    je .set
    cmp eax, TY_FUNC
    je .func
    cmp eax, TY_STREAM
    je .stream
    cmp eax, TY_MUTEX
    je .mutex
    cmp eax, TY_ATOMIC
    je .atomic
    cmp eax, TY_WEAK
    je .weak
    XCALL_RT "csn_obj_free"           ; classes, interface objects
    jmp .done
.str:
    XCALL_RT "csn_str_free"
    jmp .done
.list:
    mov rdi, [rbx + Type.elem]
    call td_label
    E x_lea_label, G_RSI, eax
    XCALL_RT "csn_list_free"
    jmp .done
.map:
    mov rdi, [rbx + Type.elem]
    call td_label
    E x_lea_label, G_RSI, eax
    mov rdi, [rbx + Type.val]
    call td_label
    E x_lea_label, G_RDX, eax
    XCALL_RT "csn_map_free"
    jmp .done
.set:
    mov rdi, [rbx + Type.elem]
    call td_label
    E x_lea_label, G_RSI, eax
    MOVRI G_RDX, 0
    XCALL_RT "csn_map_free"
    jmp .done
.func:
    XCALL_RT "csn_clo_free"
    jmp .done
.stream:
    XCALL_RT "csn_gen_free"
    jmp .done
.mutex:
    XCALL_RT "csn_mutex_free"
    jmp .done
.atomic:
    XCALL_RT "csn_atomic_free"
    jmp .done
.weak:
    XCALL_RT "csn_weak_free"
.done:
    BIND r12d
.out:
    GLEAVE

; Type *field_type(Type *t, int i): the type of field i of a tuple or struct
;   (t->args[i], or type_info(t)->fields[i].type)
field_type:
    cmp dword [rdi + Type.kind], TY_TUPLE
    jne .struct
    mov rax, [rdi + Type.args]
    movsxd rsi, esi
    mov rax, [rax + rsi*8]
    ret
.struct:
    push rbx
    movsxd rbx, esi
    call type_info
    imul rbx, rbx, Field_size
    add rbx, [rax + TypeInfo.fields]
    mov rax, [rbx + Field.type]
    pop rbx
    ret

; static void retain_at(VL l, Type *t): count the value at l once more
; static void release_at(VL l, Type *t): release the value at l
;   Both: rdi = l, rsi = t.   rbx = l, r12 = t, r13 = tl(t), r14d = i, r15 = a field type,
;   [p_] = a part of l
%define p_ rsp+LOC
%define nm_ rsp+LOC+32
retain_at:
    GENTER 48
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rsi
    call managed
    test al, al
    je .done
    mov eax, [r12 + Type.kind]
    cmp eax, TY_INTERFACE
    je .iface
    cmp eax, TY_TUPLE
    je .fields
    cmp eax, TY_STRUCT
    je .fields
    cmp eax, TY_OPT
    jne .plain
    mov rdi, r12
    call type_opt_is_pointer
    test al, al
    jne .plain
    ; an optional held by value: only when it is there
    NEWLABEL
    mov r14d, eax
    lea rdi, [p_]
    mov rsi, rbx
    mov edx, G_R11
    call lmem
    XLOAD_P G_RAX, p_, 1, 0
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_E, r14d
    mov rdi, r12
    call tl
    lea rdi, [p_]
    mov rsi, rbx
    mov edx, [rax + TL.voff]
    call lplus
    lea rdi, [p_]
    mov rsi, [r12 + Type.elem]
    call retain_at
    BIND r14d
    jmp .done
.iface:
    mov edi, G_RAX
    mov rsi, rbx
    mov rdx, [rel t_int]
    call load_int
    call retain_rax
    jmp .done
.fields:
    mov rdi, r12
    call tl
    mov r13, rax
    xor r14d, r14d
.field:
    cmp r14d, [r13 + TL.nf]
    jge .done
    mov rdi, r12
    mov esi, r14d
    call field_type
    mov r15, rax
    mov rdi, rax
    call managed
    test al, al
    je .next
    mov rax, [r13 + TL.foff]
    lea rdi, [p_]
    mov rsi, rbx
    mov edx, [rax + r14*4]
    call lplus
    lea rdi, [p_]
    mov rsi, r15
    call retain_at
.next:
    inc r14d
    jmp .field
.plain:
    mov edi, G_RAX
    mov rsi, rbx
    mov rdx, r12
    call load_int
    call retain_rax
.done:
    GLEAVE

release_at:
    GENTER 48
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rsi
    call managed
    test al, al
    je .done
    mov eax, [r12 + Type.kind]
    cmp eax, TY_INTERFACE
    je .iface
    cmp eax, TY_TUPLE
    je .fields
    cmp eax, TY_STRUCT
    je .fields
    cmp eax, TY_OPT
    jne .plain
    mov rdi, r12
    call type_opt_is_pointer
    test al, al
    jne .plain
    NEWLABEL
    mov r14d, eax
    lea rdi, [p_]
    mov rsi, rbx
    mov edx, G_R11
    call lmem
    XLOAD_P G_RAX, p_, 1, 0
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_E, r14d
    mov rdi, r12
    call tl
    lea rdi, [p_]
    mov rsi, rbx
    mov edx, [rax + TL.voff]
    call lplus
    lea rdi, [p_]
    mov rsi, [r12 + Type.elem]
    call release_at
    BIND r14d
    jmp .done
.iface:
    mov edi, G_RAX
    mov rsi, rbx
    mov rdx, [rel t_int]
    call load_int
    mov rdi, r12
    call release_rax
    jmp .done
.fields:
    mov rdi, r12
    call tl
    mov r13, rax
    ; more than three counted fields: one call to the run time
    mov dword [nm_], 0
    xor r14d, r14d
.count:
    cmp r14d, [r13 + TL.nf]
    jge .counted
    mov rdi, r12
    mov esi, r14d
    call field_type
    mov rdi, rax
    call managed
    movzx eax, al
    add [nm_], eax
    inc r14d
    jmp .count
.counted:
    cmp dword [nm_], 3
    jle .each
    mov edi, G_RSI
    mov rsi, rbx
    call lea_loc
    mov rdi, r12
    call td_label
    E x_lea_label, G_RDI, eax
    XCALL_RT "csn_g_release"
    jmp .done
.each:
    xor r14d, r14d
.field:
    cmp r14d, [r13 + TL.nf]
    jge .done
    mov rdi, r12
    mov esi, r14d
    call field_type
    mov r15, rax
    mov rdi, rax
    call managed
    test al, al
    je .next
    mov rax, [r13 + TL.foff]
    lea rdi, [p_]
    mov rsi, rbx
    mov edx, [rax + r14*4]
    call lplus
    lea rdi, [p_]
    mov rsi, r15
    call release_at
.next:
    inc r14d
    jmp .field
.plain:
    mov edi, G_RAX
    mov rsi, rbx
    mov rdx, r12
    call load_int
    mov rdi, r12
    call release_rax
.done:
    GLEAVE

; ======================================================================== scopes: what to release, and when

; static void push_sc(int kind): a new innermost scope (0 block, 1 loop body, 2 function)
;   ebx = kind
push_sc:
    push rbx
    mov ebx, edi
    mov edi, Sc_size
    call xalloc
    mov rcx, [rel scope]
    mov [rax + Sc.parent], rcx
    mov [rax + Sc.kind], ebx
    mov [rel scope], rax
    pop rbx
    ret

; void rv_push(Vec *v, VL *l, Type *t): append { *l, t } to a VEC(RV)
;   rbx = l, r12 = t
rv_push:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rsi
    mov r12, rdx
    mov esi, RV_size
    call vslot
    VLCOPY rax + RV.loc, rbx
    mov [rax + RV.t], r12
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void sc_add(VL l, Type *t): the scope releases l when it ends (counted types only)
;   rdi = l, rsi = t
sc_add:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rsi
    call managed
    test al, al
    je .done
    mov rdi, [rel scope]
    add rdi, Sc.vars
    mov rsi, rbx
    mov rdx, r12
    call rv_push
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void release_sc(Sc *s): release a scope's values, the last first
;   rbx = s, r12d = i
release_sc:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12d, [rbx + Sc.vars + Vec.len]
.loop:
    dec r12d
    js .done
    imul rdi, r12, RV_size
    add rdi, [rbx + Sc.vars + Vec.data]
    mov rsi, [rdi + RV.t]
    call release_at
    jmp .loop
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void pop_sc(bool emit): leave the innermost scope, releasing its values if emit
pop_sc:
    sub rsp, 8
    test dil, dil
    je .pop
    mov rdi, [rel scope]
    call release_sc
.pop:
    mov rax, [rel scope]
    mov rax, [rax + Sc.parent]
    mov [rel scope], rax
    add rsp, 8
    ret

; static void release_to_function(void): release every scope up to the function's
;   rbx = s
release_to_function:
    push rbx
    mov rbx, [rel scope]
.loop:
    test rbx, rbx
    je .done
    mov rdi, rbx
    call release_sc
    cmp dword [rbx + Sc.kind], 2
    je .done
    mov rbx, [rbx + Sc.parent]
    jmp .loop
.done:
    pop rbx
    ret

; static bool releases_to_function(void): would release_to_function emit anything?
releases_to_function:
    mov rax, [rel scope]
.loop:
    test rax, rax
    je .no
    cmp dword [rax + Sc.vars + Vec.len], 0
    jne .yes
    cmp dword [rax + Sc.kind], 2
    je .no
    mov rax, [rax + Sc.parent]
    jmp .loop
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static void release_locals_only(void): the scopes inside the function's own
release_locals_only:
    push rbx
    mov rbx, [rel scope]
.loop:
    test rbx, rbx
    je .done
    cmp dword [rbx + Sc.kind], 2
    je .done
    mov rdi, rbx
    call release_sc
    mov rbx, [rbx + Sc.parent]
    jmp .loop
.done:
    pop rbx
    ret

; static Sc *release_to_loop(void): release up to the innermost loop body; returns it
release_to_loop:
    push rbx
    mov rbx, [rel scope]
.loop:
    test rbx, rbx
    je .none
    mov rdi, rbx
    call release_sc
    cmp dword [rbx + Sc.kind], 1
    je .found
    cmp dword [rbx + Sc.kind], 2
    je .none
    mov rbx, [rbx + Sc.parent]
    jmp .loop
.found:
    mov rax, rbx
    pop rbx
    ret
.none:
    xor eax, eax
    pop rbx
    ret

; ---- releases to run after a value has been used (Post = VEC(RV))

; static void post_add(Post *p, VL l, Type *t)   rdi = p, rsi = l, rdx = t
post_add:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rdi, rdx
    call managed
    test al, al
    je .done
    mov rdi, rbx
    mov rsi, r12
    mov rdx, r13
    call rv_push
.done:
    pop r13
    pop r12
    pop rbx
    ret

; static void run_post(Post *p, Type *rt_): run the releases; a scalar result in
; rax / xmm0 (of type rt_, NULL for none) is kept across them
;   rbx = p, r12d = vc(rt_), r13d = i, [save_] = the slot the result waits in
%define save_ rsp+LOC
run_post:
    GENTER VL_size
    mov rbx, rdi
    cmp dword [rbx + Vec.len], 0
    je .done
    mov r12d, VC_VOID
    test rsi, rsi
    je .classed
    mov rdi, rsi
    call vc_of
    mov r12d, eax
.classed:
    cmp r12d, VC_INT
    je .save
    cmp r12d, VC_F64
    je .save
    cmp r12d, VC_F32
    jne .releases
.save:
    lea rdi, [save_]
    call tmp8
    cmp r12d, VC_INT
    jne .save_flt
    XSTORE_B G_RBP, [save_ + VL.off], G_RAX, 8
    jmp .releases
.save_flt:
    XMOVFMR_B G_RBP, [save_ + VL.off], 0, 0
.releases:
    xor r13d, r13d
.loop:
    cmp r13d, [rbx + Vec.len]
    jge .restore
    imul rdi, r13, RV_size
    add rdi, [rbx + Vec.data]
    mov rsi, [rdi + RV.t]
    call release_at
    inc r13d
    jmp .loop
.restore:
    cmp r12d, VC_INT
    je .load_int
    cmp r12d, VC_F64
    je .load_flt
    cmp r12d, VC_F32
    jne .done
.load_flt:
    XMOVFRM_B 0, G_RBP, [save_ + VL.off], 0
    jmp .done
.load_int:
    XLOAD_B G_RAX, G_RBP, [save_ + VL.off], 8, 0
.done:
    GLEAVE

; static void sc_add_post(Post *q, int from): the owned values of q from `from` on
; are released if what follows leaves early (`try`)
;   rbx = q, r12d = i
sc_add_post:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
.loop:
    cmp r12d, [rbx + Vec.len]
    jge .done
    imul rdi, r12, RV_size
    add rdi, [rbx + Vec.data]
    mov rsi, [rdi + RV.t]
    call sc_add
    inc r12d
    jmp .loop
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; ======================================================================== analysis of expressions (as in emit_c.c)

; static bool is_lit(CExpr *e): an int, float, bool, none or string literal
is_lit:
    mov ecx, [rdi + CExpr.kind]
    xor eax, eax
    cmp ecx, CE_INT
    je .yes
    cmp ecx, CE_FLOAT
    je .yes
    cmp ecx, CE_BOOL
    je .yes
    cmp ecx, CE_NONE
    je .yes
    cmp ecx, CE_STR
    jne .no
.yes:
    inc eax
.no:
    ret

; static bool is_path(CExpr *e): literals, variables, and parts of paths
;   rbx = e
is_path:
    push rbx
.again:
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_VAR
    jbe .yes                          ; CE_INT .. CE_VAR
    cmp eax, CE_FIELD
    je .sub
    cmp eax, CE_TUPLE_GET
    je .sub
    cmp eax, CE_OPT_GET
    je .sub
    cmp eax, CE_ENUM_GET
    je .sub
    cmp eax, CE_UPCAST
    je .sub
    cmp eax, CE_DOWNCAST
    je .sub
    cmp eax, CE_INDEX
    jne .no
    mov rdi, [rbx + CExpr.a]
    call is_path
    test eax, eax
    je .no
    mov rdi, [rbx + CExpr.b]
    jmp .again
.sub:
    mov rdi, [rbx + CExpr.a]
    jmp .again
.yes:
    mov eax, 1
    pop rbx
    ret
.no:
    xor eax, eax
    pop rbx
    ret

; static bool has_effects(CExpr *e): could working out e do anything (calls, blocks,
; intrinsics that are not pure)?   rbx = e, r12d = i
has_effects:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    test rbx, rbx
    je .no
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_CALL
    je .yes
    cmp eax, CE_CALL_VIRT
    je .yes
    cmp eax, CE_CALL_IFACE
    je .yes
    cmp eax, CE_CALL_CLOSURE
    je .yes
    cmp eax, CE_BLOCK
    je .yes
    cmp eax, CE_INTR
    jne .kids
    mov eax, [rbx + CExpr.op]
    lea rcx, [rel pure_intrs]
.pure:
    mov edx, [rcx]
    cmp edx, -1
    je .yes                           ; not in the list: it does something
    cmp edx, eax
    je .kids
    add rcx, 4
    jmp .pure
.kids:
    mov rdi, [rbx + CExpr.a]
    call has_effects
    test eax, eax
    jne .yes
    mov rdi, [rbx + CExpr.b]
    call has_effects
    test eax, eax
    jne .yes
    mov rdi, [rbx + CExpr.c]
    call has_effects
    test eax, eax
    jne .yes
    xor r12d, r12d
.arg:
    cmp r12d, [rbx + CExpr.nargs]
    jge .no
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call has_effects
    test eax, eax
    jne .yes
    inc r12d
    jmp .arg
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

section .rodata
align 4
; the intrinsics that only compute (has_effects), ended by -1
pure_intrs:
    dd I_LEN, I_LIST_CONCAT, I_LIST_REPEAT, I_LIST_CONTAINS, I_STR_CONCAT, I_STR_CONTAINS
    dd I_STR_DECODE, I_STR_CHARLEN, I_STR_FROM_BYTES, I_STR_BYTES, I_STR_FROM_CHAR
    dd I_MAP_HAS, I_MAP_GETOPT, I_MAP_CAP, I_MAP_LIVE, I_MAP_KEY_AT, I_MAP_VAL_AT
    dd I_RANGE_HAS, I_PARSE_INT, I_PARSE_FLOAT, I_ABS, I_CMATH, -1
section .text

; static bool has_block(CExpr *e): can working out e leave early (it holds a block:
; `try`)?   rbx = e, r12d = i
has_block:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    test rbx, rbx
    je .no
    cmp dword [rbx + CExpr.kind], CE_BLOCK
    je .yes
    mov rdi, [rbx + CExpr.a]
    call has_block
    test eax, eax
    jne .yes
    mov rdi, [rbx + CExpr.b]
    call has_block
    test eax, eax
    jne .yes
    mov rdi, [rbx + CExpr.c]
    call has_block
    test eax, eax
    jne .yes
    xor r12d, r12d
.arg:
    cmp r12d, [rbx + CExpr.nargs]
    jge .no
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call has_block
    test eax, eax
    jne .yes
    inc r12d
    jmp .arg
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

; static bool is_quiet_path(CExpr *e): a path whose reading cannot stop the program
;   rbx = e
is_quiet_path:
    push rbx
.again:
    mov rbx, rdi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_VAR
    je .yes
    cmp eax, CE_FIELD
    je .sub
    cmp eax, CE_TUPLE_GET
    je .sub
    cmp eax, CE_OPT_GET
    je .sub
    cmp eax, CE_ENUM_GET
    je .sub
    cmp eax, CE_UPCAST
    je .sub
    cmp eax, CE_DOWNCAST
    je .sub
    cmp eax, CE_INDEX
    jne .no
    mov rdi, rbx
    call chk
    test eax, eax
    jne .no
    mov rdi, rbx
    call par_chk
    test eax, eax
    jne .no
    mov rdi, [rbx + CExpr.a]
    call is_quiet_path
    test eax, eax
    je .no
    mov rdi, [rbx + CExpr.b]
    call is_lit
    test eax, eax
    jne .yes
    mov rdi, [rbx + CExpr.b]
    jmp .again
.sub:
    mov rdi, [rbx + CExpr.a]
    jmp .again
.yes:
    mov eax, 1
    pop rbx
    ret
.no:
    xor eax, eax
    pop rbx
    ret

; static bool through_object(CExpr *p): is the place reached through an object (or
; is it a global)?
through_object:
.again:
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .sub
    cmp eax, CE_MAP_GET
    je .sub
    cmp eax, CE_TUPLE_GET
    je .sub
    cmp eax, CE_OPT_GET
    je .sub
    mov eax, 1
    ret
.var:
    mov rax, [rdi + CExpr.var]
    movzx eax, byte [rax + CVar.is_global]
    ret
.field:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    je .yes
.sub:
    mov rdi, [rdi + CExpr.a]
    jmp .again
.yes:
    mov eax, 1
    ret

; static bool is_place(CExpr *p): can p be written to?
is_place:
.again:
    mov eax, [rdi + CExpr.kind]
    cmp eax, CE_VAR
    je .yes
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_INDEX
    je .index
    cmp eax, CE_MAP_GET
    je .sub
    cmp eax, CE_TUPLE_GET
    je .sub
    cmp eax, CE_OPT_GET
    je .sub
    xor eax, eax
    ret
.field:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    je .yes
    jmp .sub
.index:
    mov rax, [rdi + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .no
.sub:
    mov rdi, [rdi + CExpr.a]
    jmp .again
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; static bool sig_compatible(Func *a, Func *b): the same parameters and result
sig_compatible:
    xor eax, eax
    mov ecx, [rdi + Func.nparams]
    cmp ecx, [rsi + Func.nparams]
    jne .out
    mov rdx, [rdi + Func.ret]
    cmp rdx, [rsi + Func.ret]
    jne .out
    mov dl, [rdi + Func.is_method]
    cmp dl, [rsi + Func.is_method]
    jne .out
    mov dl, [rdi + Func.is_lambda]
    cmp dl, [rsi + Func.is_lambda]
    jne .out
    mov r8, [rdi + Func.params]
    mov r9, [rsi + Func.params]
    xor edx, edx
.param:
    cmp edx, ecx
    jge .yes
    mov r10, [r8 + rdx*8]
    mov r11, [r9 + rdx*8]
    mov rax, [r10 + CVar.type]
    cmp rax, [r11 + CVar.type]
    jne .no
    mov al, [r10 + CVar.is_ref]
    cmp al, [r11 + CVar.is_ref]
    jne .no
    inc edx
    jmp .param
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
.out:
    ret

; ======================================================================== calls

; The arguments of a call: VEC(Arg), each with its class (which register file),
; where its value is, and whether the address of that place is passed instead.

; Arg *arg_new(Args *a): a new zeroed argument at the end of a.   rbx = the new Arg
arg_new:
    push rbx
    mov esi, Arg_size
    call vslot
    mov rbx, rax
    mov rdi, rax
    xor esi, esi
    mov edx, Arg_size
    call memset
    mov rax, rbx
    pop rbx
    ret

; static void arg_val(Args *a, Type *t, VL src): a value of type t (by address when
; it is kept in memory, in an xmm register when it is a float)
;   rdi = a, rsi = t, rdx = src.   rbx = t, r12 = src, r13 = the Arg
arg_val:
    push rbx
    push r12
    push r13
    mov rbx, rsi
    mov r12, rdx
    call arg_new
    mov r13, rax
    mov dword [r13 + Arg.cls], VC_INT
    VLCOPY r13 + Arg.src, r12
    mov [r13 + Arg.t], rbx
    mov rdi, rbx
    call vc_of
    cmp eax, VC_AGG
    je .addr
    cmp eax, VC_F64
    je .flt
    cmp eax, VC_F32
    jne .done
.flt:
    mov [r13 + Arg.cls], eax
    jmp .done
.addr:
    mov byte [r13 + Arg.addr], 1
.done:
    pop r13
    pop r12
    pop rbx
    ret

; static void arg_ptr(Args *a, VL src): the address of src
arg_ptr:
    push rbx
    mov rbx, rsi
    call arg_new
    mov dword [rax + Arg.cls], VC_INT
    VLCOPY rax + Arg.src, rbx
    mov byte [rax + Arg.addr], 1
    pop rbx
    ret

; static void arg_word(Args *a, VL src): the word at src
arg_word:
    push rbx
    mov rbx, rsi
    call arg_new
    mov dword [rax + Arg.cls], VC_INT
    VLCOPY rax + Arg.src, rbx
    pop rbx
    ret

; static void arg_imm(Args *a, int64_t v)
arg_imm:
    push rbx
    mov rbx, rsi
    call arg_new
    mov dword [rax + Arg.cls], VC_INT
    LIMM rax + Arg.src, rbx
    pop rbx
    ret

; static void arg_lab(Args *a, int label): the address of a label
arg_lab:
    push rbx
    mov ebx, esi
    call arg_new
    mov dword [rax + Arg.cls], VC_INT
    LADDR rax + Arg.src, ebx
    pop rbx
    ret

; static void arg_f64(Args *a, VL src): a double
arg_f64:
    push rbx
    mov rbx, rsi
    call arg_new
    mov dword [rax + Arg.cls], VC_F64
    VLCOPY rax + Arg.src, rbx
    mov rcx, [rel t_float]
    mov [rax + Arg.t], rcx
    pop rbx
    ret

; static void put_arg(Arg *a, int reg, bool is_x): one argument into its register
;   rdi = a, esi = reg, edx = is_x.   rbx = a, r12d = reg
put_arg:
    GENTER 32
    mov rbx, rdi
    mov r12d, esi
    lea r13, [rbx + Arg.src]
    test dl, dl
    je .int
    cmp dword [r13 + VL.k], L_XREG
    jne .xmem
    E x_movf_rr, r12d, [r13 + VL.reg]
    jmp .done
.xmem:
    lea rdi, [m_]
    mov rsi, r13
    mov edx, G_R11
    call lmem
    xor ecx, ecx
    cmp dword [rbx + Arg.cls], VC_F32
    sete cl
    XMOVFRM_P r12d, m_, ecx
    jmp .done
.int:
    cmp byte [rbx + Arg.addr], 0
    je .value
    mov edi, r12d
    mov rsi, r13
    call lea_loc
    jmp .done
.value:
    mov eax, [r13 + VL.k]
    cmp eax, L_REG
    je .reg
    cmp eax, L_IMM
    je .imm
    cmp eax, L_ADDR
    je .addr
    mov rdi, [rbx + Arg.t]
    test rdi, rdi
    je .word
    call vc_of
    cmp eax, VC_INT
    jne .word
    mov edi, r12d
    mov rsi, r13
    mov rdx, [rbx + Arg.t]
    call load_int
    jmp .done
.word:
    lea rdi, [m_]
    mov rsi, r13
    mov edx, G_R11
    call lmem
    XLOAD_P r12d, m_, 8, 0
    jmp .done
.reg:
    E x_mov_rr, r12d, [r13 + VL.reg]
    jmp .done
.imm:
    MOVRI r12d, [r13 + VL.imm]
    jmp .done
.addr:
    lea rdi, [m_]
    mov esi, [r13 + VL.label]
    mov edx, [r13 + VL.disp]
    call mabs
    XLEA_P r12d, m_
.done:
    GLEAVE

; static void do_call(Args *a, int label, VL ind): load the arguments into registers
; and the outgoing stack area, then call `label`, or the address in the frame slot
; `ind` when label < 0
;   rdi = a, esi = label, rdx = ind.   rbx = a, r12d = label, r13 = ind,
;   r14 = where[] (register number, or -1 - stack slot), r15d = i
%define ng_ rsp+LOC
%define nx_ rsp+LOC+4
%define ns_ rsp+LOC+8
%define pass_ rsp+LOC+12
%define m_ rsp+LOC+16
do_call:
    GENTER 48
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    movsxd rdi, dword [rbx + Vec.len]
    lea rdi, [rdi*4 + 4]
    call xalloc
    mov r14, rax
    mov dword [ng_], 0
    mov dword [nx_], 0
    mov dword [ns_], 0
    xor r15d, r15d
.classify:
    cmp r15d, [rbx + Vec.len]
    jge .classified
    imul rax, r15, Arg_size
    add rax, [rbx + Vec.data]
    cmp dword [rax + Arg.cls], VC_INT
    jne .x
    mov eax, [ng_]
    cmp eax, 6
    jge .stack
    inc dword [ng_]
    jmp .where
.x:
    mov eax, [nx_]
    cmp eax, 8
    jge .stack
    inc dword [nx_]
    jmp .where
.stack:
    mov eax, [ns_]
    inc dword [ns_]
    not eax                           ; -1 - ns
.where:
    mov [r14 + r15*4], eax
    inc r15d
    jmp .classify
.classified:
    mov eax, [ns_]
    shl eax, 3
    cmp eax, [rel out_max]
    jle .stack_args
    mov [rel out_max], eax
.stack_args:
    xor r15d, r15d
.stack_arg:
    cmp r15d, [rbx + Vec.len]
    jge .regs
    mov eax, [r14 + r15*4]
    test eax, eax
    jns .stack_next
    not eax
    shl eax, 3
    lea rdi, [m_]
    mov esi, G_RSP
    mov edx, eax
    call mb
    imul rdi, r15, Arg_size
    add rdi, [rbx + Vec.data]
    cmp dword [rdi + Arg.cls], VC_INT
    je .stack_int
    push rdi
    sub rsp, 8
    xor esi, esi
    mov edx, 1
    call put_arg
    add rsp, 8
    pop rdi
    xor ecx, ecx
    cmp dword [rdi + Arg.cls], VC_F32
    sete cl
    XMOVFMR_P m_, 0, ecx
    jmp .stack_next
.stack_int:
    mov esi, G_RAX
    xor edx, edx
    call put_arg
    XSTORE_P m_, G_RAX, 8
.stack_next:
    inc r15d
    jmp .stack_arg
.regs:
    ; two passes: first the argument that is in rax / xmm0, then the others
    mov dword [pass_], 0
.pass:
    xor r15d, r15d
.reg_arg:
    cmp r15d, [rbx + Vec.len]
    jge .pass_done
    mov eax, [r14 + r15*4]
    test eax, eax
    js .reg_next
    imul rdi, r15, Arg_size
    add rdi, [rbx + Vec.data]
    xor ecx, ecx                      ; first = the value is in rax / xmm0
    mov eax, [rdi + Arg.src + VL.k]
    cmp eax, L_REG
    je .is_reg
    cmp eax, L_XREG
    jne .first_known
.is_reg:
    cmp dword [rdi + Arg.src + VL.reg], 0
    sete cl
.first_known:
    xor edx, edx
    cmp dword [pass_], 0
    sete dl
    cmp ecx, edx
    jne .reg_next
    mov eax, [r14 + r15*4]
    cmp dword [rdi + Arg.cls], VC_INT
    je .gpr
    mov esi, eax
    mov edx, 1
    call put_arg
    jmp .reg_next
.gpr:
    lea rcx, [rel gpr_args]
    mov esi, [rcx + rax*4]
    xor edx, edx
    call put_arg
.reg_next:
    inc r15d
    jmp .reg_arg
.pass_done:
    inc dword [pass_]
    cmp dword [pass_], 2
    jl .pass
    test r12d, r12d
    js .indirect
    mov edi, r12d
    call xcall
    jmp .done
.indirect:
    lea rdi, [m_]
    mov rsi, r13
    mov edx, G_R11
    call lmem
    XLOAD_P G_R11, m_, 8, 0
    mov edi, G_R11
    call xcall_r
.done:
    GLEAVE

; static void call_rt(const char *name, Args *a, Type *ret): call a run-time
; function; the result (if any) is normalized to type `ret`
;   rbx = ret, r12 = tl(ret)
call_rt:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdx
    push rsi
    sub rsp, 8
    call rt
    add rsp, 8
    pop rdi
    mov esi, eax
    xor edx, edx
    call do_call
    test rbx, rbx
    je .done
    cmp rbx, [rel t_bool]
    jne .sized
    E x_movzx8, G_RAX, G_RAX
    jmp .done
.sized:
    mov rdi, rbx
    call tl
    mov r12, rax
    cmp dword [r12 + TL.vc], VC_INT
    jne .done
    mov esi, [r12 + TL.size]
    cmp esi, 4
    jg .done
    movzx edx, byte [r12 + TL.sign]
    mov edi, G_RAX
    call x_ext
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; CALL_RT "name", args, ret: call_rt("name", args, ret) with args an address
; expression and ret a 64-bit register, memory operand or 0
%macro CALL_RT 3
    lea rsi, [%2]
    mov rdx, %3
    STR rdi, %1
    call call_rt
%endmacro

; ======================================================================== expressions: helpers

; static void ev(CExpr *e) { gen(e, NULL); }   (the value in rax / xmm0)
ev:
    xor esi, esi
    jmp gen

; static void ev_to(CExpr *e, VL dst): the value of e written to dst
;   rdi = e, rsi = dst.   rbx = e, r12 = dst
ev_to:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov rdi, [rbx + CExpr.type]
    call vc_of
    cmp eax, VC_AGG
    jne .scalar
    mov rdi, rbx
    mov rsi, r12
    call gen
    jmp .done
.scalar:
    mov rdi, rbx
    xor esi, esi
    call gen
    mov rdi, r12
    mov rsi, [rbx + CExpr.type]
    call store_v
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static VL ev_tmp(CExpr *e): the value of e in a fresh temporary
;   rdi = out, rsi = e.   rbx = out, r12 = e
ev_tmp:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov rsi, [r12 + CExpr.type]
    call tmp_for
    mov rdi, r12
    mov rsi, rbx
    call ev_to
    mov rax, rbx
    add rsp, 8
    pop r12
    pop rbx
    ret

; static VL save_v(Type *t): a value in rax / xmm0 into a fresh temporary
;   rdi = out, rsi = t.   rbx = out, r12 = t
save_v:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    call tmp_for
    mov rdi, rbx
    mov rsi, r12
    call store_v
    mov rax, rbx
    add rsp, 8
    pop r12
    pop rbx
    ret

; int func_label(Func *f): the label of a function's code (made the first time)
;   rbx = f, r12 = the int holding the label
func_label:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    lea rdi, [rel func_labels]
    mov rsi, rbx
    call pmap_get
    test rax, rax
    jne .have
    mov edi, 4
    call xalloc
    mov r12, rax
    NEWLABEL
    mov [r12], eax
    lea rdi, [rel func_labels]
    mov rsi, rbx
    mov rdx, r12
    call pmap_put
    mov rax, r12
.have:
    mov eax, [rax]
    add rsp, 8
    pop r12
    pop rbx
    ret

; static VL deref(VL p, int disp): a location that holds a pointer, turned into the
; memory it points at (+disp)
;   rdi = out, rsi = p, edx = disp.   rbx = out, r12d = disp, [t_] = the pointer's slot
%define t_ rsp+LOC
deref:
    GENTER VL_size
    mov rbx, rdi
    mov r12d, edx
    mov eax, [rsi + VL.k]
    cmp eax, L_FRAME
    je .frame
    cmp eax, L_ADDR
    je .addr
    mov r13, rsi
    lea rdi, [t_]
    call tmp8
    mov edi, G_RAX
    mov rsi, r13
    mov rdx, [rel t_int]
    call load_int
    XSTORE_B G_RBP, [t_ + VL.off], G_RAX, 8
    mov eax, [t_ + VL.off]
    LIND rbx, eax, r12d
    jmp .done
.frame:
    mov eax, [rsi + VL.off]
    LIND rbx, eax, r12d
    jmp .done
.addr:
    mov eax, [rsi + VL.label]
    mov ecx, [rsi + VL.disp]
    add ecx, r12d
    LABS rbx, eax, ecx
.done:
    mov rax, rbx
    GLEAVE

; static VL lit_loc(CExpr *e): where a literal's value is (an immediate, a constant,
; a string, or a zeroed temporary for a `none` held by value)
;   rdi = out, rsi = e.   rbx = out, r12 = e, r13 = e->type
lit_loc:
    GENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, [r12 + CExpr.type]
    mov eax, [r12 + CExpr.kind]
    cmp eax, CE_INT
    je .int
    cmp eax, CE_BOOL
    je .bool
    cmp eax, CE_FLOAT
    je .float
    cmp eax, CE_STR
    je .str
    cmp eax, CE_NONE
    je .none
    LIMM rbx, 0
    jmp .done
.int:                                 ; the value cut to the width of its type
    mov rdi, r13
    call tl
    mov rcx, [r12 + CExpr.ival]
    mov edx, [rax + TL.size]
    cmp byte [rax + TL.sign], 0
    je .unsigned
    cmp edx, 1
    jne .s2
    movsx rcx, cl
    jmp .imm
.s2:
    cmp edx, 2
    jne .s4
    movsx rcx, cx
    jmp .imm
.s4:
    cmp edx, 4
    jne .imm
    movsxd rcx, ecx
    jmp .imm
.unsigned:
    cmp edx, 1
    jne .u2
    movzx ecx, cl
    jmp .imm
.u2:
    cmp edx, 2
    jne .u4
    movzx ecx, cx
    jmp .imm
.u4:
    cmp edx, 4
    jne .imm
    mov ecx, ecx
.imm:
    LIMM rbx, rcx
    jmp .done
.bool:
    xor ecx, ecx
    cmp qword [r12 + CExpr.ival], 0
    setne cl
    LIMM rbx, rcx
    jmp .done
.float:                               ; the bits of the value, as f32 or f64
    movsd xmm0, [r12 + CExpr.fval]
    cmp r13, [rel t_f32]
    jne .f64
    cvtsd2ss xmm0, xmm0
    movd edi, xmm0                    ; (zero-extended to 64 bits)
    jmp .const
.f64:
    movq rdi, xmm0
.const:
    mov esi, 8
    call const_label
    LABS rbx, eax, 0
    jmp .done
.str:
    cmp dword [r12 + CExpr.slen], 0
    jne .text
    lea rdi, [rel empty_text]
    xor esi, esi
    call strlit_label
    LADDR rbx, eax
    jmp .done
.text:
    mov rdi, [r12 + CExpr.sval]
    mov esi, [r12 + CExpr.slen]
    call strlit_label
    LADDR rbx, eax
    jmp .done
.none:
    mov rdi, r13
    call type_opt_is_pointer
    test al, al
    jne .null
    mov rdi, r13
    call vc_of
    cmp eax, VC_AGG
    jne .null
    mov rdi, rbx
    mov rsi, r13
    call tmp_for
    mov rdi, r13
    call size_of
    mov rdi, rbx
    mov esi, eax
    call zero_bytes
    jmp .done
.null:
    LIMM rbx, 0
.done:
    mov rax, rbx
    GLEAVE

section .rodata
empty_text: db 0
section .text

; static bool has_par_chk(CExpr *e): does e hold an index with a stripe test?
;   rbx = e, r12d = i
has_par_chk:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    test rbx, rbx
    je .no
    cmp dword [rbx + CExpr.kind], CE_INDEX
    jne .kids
    call par_chk
    test eax, eax
    jne .yes
.kids:
    mov rdi, [rbx + CExpr.a]
    call has_par_chk
    test eax, eax
    jne .yes
    mov rdi, [rbx + CExpr.b]
    call has_par_chk
    test eax, eax
    jne .yes
    mov rdi, [rbx + CExpr.c]
    call has_par_chk
    test eax, eax
    jne .yes
    xor r12d, r12d
.arg:
    cmp r12d, [rbx + CExpr.nargs]
    jge .no
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call has_par_chk
    test eax, eax
    jne .yes
    inc r12d
    jmp .arg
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

; static void stripe_test(CExpr *e, VL idx): cs_stripe(index at idx, the pass's
; variable, the width) for e
;   rdi = e, rsi = idx.   rbx = e, r12 = idx, [w_] = the width's slot, [a_] = Args
%define w_ rsp+LOC
%define a_ rsp+LOC+32
%define v_ rsp+LOC+48
stripe_test:
    GENTER 80
    mov rbx, rdi
    mov r12, rsi
    lea rdi, [w_]
    call tmp8
    mov rdi, [rbx + CExpr.c]
    call ev
    XSTORE_B G_RBP, [w_ + VL.off], G_RAX, 8
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [a_]
    mov rsi, r12
    call arg_word
    lea rdi, [v_]
    mov rsi, [rbx + CExpr.var]
    call var_loc
    lea rdi, [a_]
    mov rsi, [rel t_int]
    lea rdx, [v_]
    call arg_val
    lea rdi, [a_]
    lea rsi, [w_]
    call arg_word
    LOCID rbx + CExpr.loc
    lea rdi, [a_]
    movsxd rsi, eax
    call arg_imm
    CALL_RT "csn_stripe", a_, 0
    GLEAVE

; static Mem index_mem(CExpr *e, Type *elem, bool is_str): the memory operand of
; element rcx of the list (or byte of the string) whose pointer is in rax, after the
; bounds test (rax may be changed to the element array)
;   rdi = out, rsi = e, rdx = elem, ecx = is_str.
;   rbx = out, r12 = e, r13 = elem, r14d = is_str, r15d = loc
%define sa_ rsp+LOC
%define sc_ rsp+LOC+32
index_mem:
    GENTER 64
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    movzx r14d, cl
    LOCID r12 + CExpr.loc
    mov r15d, eax
    cmp dword [r12 + CExpr.index2], 0
    je .plain
    ; counted from the end: index = len - rcx
    mov rdi, r12
    call chk
    test eax, eax
    je .from_end
    XALURM_B ALU_CMP, G_RCX, G_RAX, 8
    mov edi, ST_INDEX_END
    mov esi, r15d
    xor edx, edx
    xor ecx, ecx
    call stub
    E x_jcc, CC_G, eax
.from_end:
    XLOAD_B G_RDX, G_RAX, 8, 8, 0
    E x_alu_rr, ALU_SUB, G_RDX, G_RCX
    E x_mov_rr, G_RCX, G_RDX
    jmp .stripe
.plain:
    mov rdi, r12
    call chk
    test eax, eax
    je .stripe
    XALURM_B ALU_CMP, G_RCX, G_RAX, 8
    mov edi, ST_INDEX
    mov esi, r15d
    mov edx, r14d
    xor ecx, ecx
    call stub
    E x_jcc, CC_AE, eax
.stripe:
    mov rdi, r12
    call par_chk
    test eax, eax
    je .stripe_done
    cmp byte [rel no_stripe_once], 0
    jne .stripe_done
    lea rdi, [sa_]
    call tmp8
    lea rdi, [sc_]
    call tmp8
    XSTORE_B G_RBP, [sa_ + VL.off], G_RAX, 8
    XSTORE_B G_RBP, [sc_ + VL.off], G_RCX, 8
    mov rdi, r12
    lea rsi, [sc_]
    call stripe_test
    XLOAD_B G_RAX, G_RBP, [sa_ + VL.off], 8, 0
    XLOAD_B G_RCX, G_RBP, [sc_ + VL.off], 8, 0
.stripe_done:
    mov byte [rel no_stripe_once], 0
    test r14d, r14d
    je .list
    mov rdi, rbx
    mov esi, G_RAX
    mov edx, G_RCX
    mov ecx, 1
    mov r8d, 24
    call mbi
    jmp .done
.list:
    mov rdi, r13
    call size_of
    mov r14d, eax                     ; sz
    XLOAD_B G_RAX, G_RAX, 24, 8, 0
    cmp r14d, 1
    je .scaled
    cmp r14d, 2
    je .scaled
    cmp r14d, 4
    je .scaled
    cmp r14d, 8
    je .scaled
    E x_imul_rri, G_RCX, G_RCX, r14d
    E x_alu_rr, ALU_ADD, G_RAX, G_RCX
    mov rdi, rbx
    mov esi, G_RAX
    xor edx, edx
    call mb
    jmp .done
.scaled:
    mov rdi, rbx
    mov esi, G_RAX
    mov edx, G_RCX
    mov ecx, r14d
    xor r8d, r8d
    call mbi
.done:
    mov rax, rbx
    GLEAVE

; static void index_addr(CExpr *e, Type *elem, bool is_str): the element's address in rax
;   rdi = e, rsi = elem, edx = is_str
%define m_ rsp+LOC
index_addr:
    GENTER 32
    mov rcx, rdx
    mov rdx, rsi
    mov rsi, rdi
    lea rdi, [m_]
    call index_mem
    cmp dword [m_ + Mem.index], 0
    jge .lea
    cmp dword [m_ + Mem.disp], 0
    je .done
.lea:
    XLEA_P G_RAX, m_
.done:
    GLEAVE

; static bool path_mem(CExpr *e, Mem *m): an element of a list or string, or a field
; of a struct element, as a memory operand (in rax / rcx). False for other paths;
; then nothing was emitted.
;   rdi = e, rsi = m.   rbx = e, r12 = m, r13 = e->a
%define l_ rsp+LOC
%define i_ rsp+LOC+32
path_mem:
    GENTER 64
    mov rbx, rdi
    mov r12, rsi
    mov r13, [rbx + CExpr.a]
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INDEX
    jne .field
    mov rdi, rbx
    call is_path
    test eax, eax
    je .no
    mov rax, [r13 + CExpr.type]
    cmp dword [rax + Type.kind], TY_LIST
    je .element
    cmp rax, [rel t_string]
    jne .no
.element:
    lea rdi, [l_]
    mov rsi, r13
    call peek
    lea rdi, [i_]
    mov rsi, [rbx + CExpr.b]
    call peek
    mov rax, [rbx + CExpr.b]
    mov edi, G_RCX
    lea rsi, [i_]
    mov rdx, [rax + CExpr.type]
    call load_int
    mov edi, G_RAX
    lea rsi, [l_]
    mov rdx, [r13 + CExpr.type]
    call load_int
    mov rax, [r13 + CExpr.type]
    xor ecx, ecx
    cmp rax, [rel t_string]
    sete cl
    mov rdi, r12
    mov rsi, rbx
    mov rdx, [rbx + CExpr.type]
    call index_mem
    jmp .yes
.field:
    cmp eax, CE_FIELD
    je .field_kind
    cmp eax, CE_TUPLE_GET
    jne .no
.field_kind:
    mov rax, [r13 + CExpr.type]
    mov eax, [rax + Type.kind]
    cmp eax, TY_STRUCT
    je .of_struct
    cmp eax, TY_TUPLE
    jne .no
.of_struct:
    cmp dword [r13 + CExpr.kind], CE_INDEX
    jne .no
    mov rdi, rbx
    call is_path
    test eax, eax
    je .no
    mov rdi, r13
    mov rsi, r12
    call path_mem
    test eax, eax
    je .no
    mov rdi, [r13 + CExpr.type]
    call tl
    mov rax, [rax + TL.foff]
    movsxd rcx, dword [rbx + CExpr.index]
    mov eax, [rax + rcx*4]
    add [r12 + Mem.disp], eax
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    GLEAVE

; static VL peek(CExpr *e): a borrowed look at a path: no reference is taken. May emit
; code (bounds tests, loading the object a field belongs to); the location stays
; valid while nothing changes.
;   rdi = out, rsi = e.   rbx = out, r12 = e, r13 = e->a, [l_], [i_] = parts
peek:
    GENTER 64
    mov rbx, rdi
    mov r12, rsi
    mov r13, [r12 + CExpr.a]
    mov eax, [r12 + CExpr.kind]
    cmp eax, CE_STR
    jbe .lit                          ; CE_INT, CE_FLOAT, CE_BOOL, CE_STR
    cmp eax, CE_NONE
    je .lit
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_TUPLE_GET
    je .tuple_get
    cmp eax, CE_OPT_GET
    je .opt_get
    cmp eax, CE_ENUM_GET
    je .enum_get
    cmp eax, CE_UPCAST
    je .cast
    cmp eax, CE_DOWNCAST
    je .cast
    cmp eax, CE_INDEX
    je .index
    FATAL "internal error: native code generator: peek at a non-path"
.lit:
    mov rdi, rbx
    mov rsi, r12
    call lit_loc
    jmp .done
.var:
    mov rdi, rbx
    mov rsi, [r12 + CExpr.var]
    call var_loc
    jmp .done
.field:
    lea rdi, [l_]
    mov rsi, r13
    call peek
    mov rdi, [r13 + CExpr.type]
    call tl
    mov rax, [rax + TL.foff]
    movsxd rcx, dword [r12 + CExpr.index]
    mov edx, [rax + rcx*4]
    mov rax, [r13 + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    jne .plus
    mov rdi, rbx
    lea rsi, [l_]
    call deref
    jmp .done
.plus:
    mov rdi, rbx
    lea rsi, [l_]
    call lplus
    jmp .done
.tuple_get:
    lea rdi, [l_]
    mov rsi, r13
    call peek
    mov rax, [r13 + CExpr.type]
    cmp dword [rax + Type.kind], TY_RANGE
    jne .tuple_field
    mov edx, [r12 + CExpr.index]
    shl edx, 3
    jmp .plus
.tuple_field:
    mov rdi, rax
    call tl
    mov rax, [rax + TL.foff]
    movsxd rcx, dword [r12 + CExpr.index]
    mov edx, [rax + rcx*4]
    jmp .plus
.opt_get:
    mov rdi, [r13 + CExpr.type]
    call type_opt_is_pointer
    test al, al
    jne .cast
    lea rdi, [l_]
    mov rsi, r13
    call peek
    mov rdi, [r13 + CExpr.type]
    call tl
    mov edx, [rax + TL.voff]
    jmp .plus
.enum_get:
    lea rdi, [l_]
    mov rsi, r13
    call peek
    mov rdi, [r13 + CExpr.type]
    call tl
    mov rax, [rax + TL.coff]
    movsxd rcx, dword [r12 + CExpr.index]
    mov rax, [rax + rcx*8]
    movsxd rcx, dword [r12 + CExpr.index2]
    mov edx, [rax + rcx*4]
    mov rdi, rbx
    lea rsi, [l_]
    call deref
    jmp .done
.cast:
    mov rdi, rbx
    mov rsi, r13
    call peek
    jmp .done
.index:
    lea rdi, [l_]
    mov rsi, r13
    call peek
    lea rdi, [i_]
    mov rsi, [r12 + CExpr.b]
    call peek
    mov rax, [r12 + CExpr.b]
    mov edi, G_RCX
    lea rsi, [i_]
    mov rdx, [rax + CExpr.type]
    call load_int
    mov edi, G_RAX
    lea rsi, [l_]
    mov rdx, [r13 + CExpr.type]
    call load_int
    mov rax, [r13 + CExpr.type]
    xor edx, edx
    cmp rax, [rel t_string]
    sete dl
    mov rdi, r12
    mov rsi, [r12 + CExpr.type]
    call index_addr
    mov rdi, rbx
    call tmp8
    mov eax, [rbx + VL.off]
    XSTORE_B G_RBP, eax, G_RAX, 8
    mov eax, [rbx + VL.off]
    LIND rbx, eax, 0
.done:
    mov rax, rbx
    GLEAVE

; static void borrow_all(CExpr **es, int n, VL *out, Post *q): work out operands left
; to right for a use that only looks at them. Literals are used where they are; the
; operands after the last one that is not a path, and quiet paths after the last one
; with effects, are looked at in place afterwards; the others go to temporaries
; (released by q).
;   rdi = es, esi = n, rdx = out, rcx = q.
;   rbx = es, r12d = n, r13 = out, r14 = q, r15d = i, [defer_] = bool[n+1]
%define last_ rsp+LOC
%define last_eff_ rsp+LOC+4
%define defer_ rsp+LOC+8
%define t_ rsp+LOC+16
borrow_all:
    GENTER 48
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    mov r14, rcx
    mov dword [last_], -1
    mov dword [last_eff_], -1
    xor r15d, r15d
.scan:
    cmp r15d, r12d
    jge .scanned
    mov rdi, [rbx + r15*8]
    call is_path
    test eax, eax
    jne .effects
    mov [last_], r15d
.effects:
    mov rdi, [rbx + r15*8]
    call has_effects
    test eax, eax
    je .scan_next
    mov [last_eff_], r15d
.scan_next:
    inc r15d
    jmp .scan
.scanned:
    movsxd rdi, r12d
    inc rdi
    call xalloc
    mov [defer_], rax
    xor edi, edi
    call push_sc
    xor r15d, r15d
.each:
    cmp r15d, r12d
    jge .each_done
    mov rdi, [rbx + r15*8]
    call is_lit
    test eax, eax
    je .not_lit
    imul rdi, r15, VL_size
    add rdi, r13
    mov rsi, [rbx + r15*8]
    call lit_loc
    jmp .next
.not_lit:
    cmp r15d, [last_]
    jg .defer
    cmp r15d, [last_eff_]
    jle .evaluate
    mov rax, [rbx + r15*8]
    mov rdi, [rax + CExpr.type]
    call managed
    test al, al
    je .evaluate
    mov rdi, [rbx + r15*8]
    call is_quiet_path
    test eax, eax
    jne .defer
.evaluate:
    lea rdi, [t_]
    mov rsi, [rbx + r15*8]
    call ev_tmp
    mov rax, [rbx + r15*8]
    mov rdi, r14
    lea rsi, [t_]
    mov rdx, [rax + CExpr.type]
    call post_add
    mov rax, [rbx + r15*8]
    lea rdi, [t_]
    mov rsi, [rax + CExpr.type]
    call sc_add
    imul rdi, r15, VL_size
    add rdi, r13
    VLCOPY rdi, rsp + LOC + 16
    jmp .next
.defer:
    mov rax, [defer_]
    mov byte [rax + r15], 1
.next:
    inc r15d
    jmp .each
.each_done:
    xor edi, edi
    call pop_sc
    xor r15d, r15d
.peeks:
    cmp r15d, r12d
    jge .done
    mov rax, [defer_]
    cmp byte [rax + r15], 0
    je .peek_next
    imul rdi, r15, VL_size
    add rdi, r13
    mov rsi, [rbx + r15*8]
    call peek
.peek_next:
    inc r15d
    jmp .peeks
.done:
    GLEAVE

; static VL borrow1(CExpr *e, Post *q): borrow_all for one operand
;   rdi = out, rsi = e, rdx = q
borrow1:
    push rbx
    push rsi                          ; es = { e } on the stack
    sub rsp, 8
    mov rbx, rdi
    mov rcx, rdx
    mov rdx, rdi
    mov esi, 1
    lea rdi, [rsp + 8]
    call borrow_all
    mov rax, rbx
    add rsp, 16
    pop rbx
    ret

; static VL in_mem(VL l, Type *t): a memory location holding the value at l (for
; run-time functions that take pointers)
;   rdi = out, rsi = l, rdx = t.   rbx = out, r12 = t, [l_] = a copy of l
%define l_ rsp+LOC
in_mem:
    GENTER 32
    mov rbx, rdi
    mov r12, rdx
    VLCOPY rsp + LOC, rsi
    lea rdi, [l_]
    call is_mem
    test eax, eax
    je .copy
    VLCOPY rbx, rsp + LOC
    jmp .done
.copy:
    mov rdi, rbx
    mov rsi, r12
    call tmp_for
    cmp dword [l_ + VL.k], L_XREG
    jne .int
    XMOVFMR_B G_RBP, [rbx + VL.off], [l_ + VL.reg], 0
    jmp .done
.int:
    mov edi, G_RAX
    lea rsi, [l_]
    mov rdx, r12
    call load_int
    mov rdi, rbx
    mov rsi, r12
    mov edx, G_RAX
    call store_int
.done:
    mov rax, rbx
    GLEAVE

; static VL addr_of(CExpr *e, Post *q): an addressable copy of a borrowed operand
; (emit_c's addr_of)
;   rdi = out, rsi = e, rdx = q.   rbx = out, r12 = e, r13 = q, [p_] = a peek
%define p_ rsp+LOC
addr_of:
    GENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov rsi, [r12 + CExpr.type]
    call tmp_for
    mov rdi, r12
    call is_path
    test eax, eax
    je .value
    lea rdi, [p_]
    mov rsi, r12
    call peek
    mov rdi, rbx
    lea rsi, [p_]
    mov rdx, [r12 + CExpr.type]
    call copy_loc
    jmp .done
.value:
    mov rdi, r12
    mov rsi, rbx
    call ev_to
    mov rdi, r13
    mov rsi, rbx
    mov rdx, [r12 + CExpr.type]
    call post_add
.done:
    mov rax, rbx
    GLEAVE

; static void list_unique(VL l, Type *lt): make the list at l private (copy on write)
;   rdi = l, rsi = lt.   [a_] = Args
%define a_ rsp+LOC
list_unique:
    GENTER 16
    mov rbx, rsi
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    mov rsi, rdi
    lea rdi, [a_]
    call arg_ptr
    mov rdi, [rbx + Type.elem]
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
    CALL_RT "csn_list_unique", a_, 0
    GLEAVE

; static void map_tds(Args *a, Type *mt): the key and value descriptions of a map (0
; for a set's value)
;   rbx = a, r12 = mt
map_tds:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    mov r12, rsi
    mov rdi, [r12 + Type.elem]
    call td_label
    mov rdi, rbx
    mov esi, eax
    call arg_lab
    cmp dword [r12 + Type.kind], TY_SET
    jne .val
    mov rdi, rbx
    xor esi, esi
    call arg_imm
    jmp .done
.val:
    mov rdi, [r12 + Type.val]
    call td_label
    mov rdi, rbx
    mov esi, eax
    call arg_lab
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static VL lv(CExpr *p, Post *q): the place for a target that is about to be changed;
; storage shared with other values is made private first
;   rdi = out, rsi = p, rdx = q.   rbx = out, r12 = p, r13 = q, r14 = p->a,
;   r15d = uniq / scratch
%define l_ rsp+LOC
%define i_ rsp+LOC+32
%define t_ rsp+LOC+64
%define a_ rsp+LOC+96
%define pc_ rsp+LOC+112
%define qm_ rsp+LOC+116         ; q->len before the container's place
lv:
    GENTER 128
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, [r12 + CExpr.a]
    mov eax, [r12 + CExpr.kind]
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_TUPLE_GET
    je .tuple_get
    cmp eax, CE_OPT_GET
    je .opt_get
    cmp eax, CE_INDEX
    je .index
    cmp eax, CE_MAP_GET
    je .map_get
    FATAL "internal error: native code generator: not a place"
.var:
    mov rdi, rbx
    mov rsi, [r12 + CExpr.var]
    call var_loc
    jmp .done
.field:
    mov rax, [r14 + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    jne .field_in
    lea rdi, [l_]
    mov rsi, r14
    mov rdx, r13
    call borrow1
    call .foff
    mov rdi, rbx
    lea rsi, [l_]
    call deref
    jmp .done
.field_in:
    lea rdi, [l_]
    mov rsi, r14
    mov rdx, r13
    call lv
    call .foff
.plus:
    mov rdi, rbx
    lea rsi, [l_]
    call lplus
    jmp .done
.tuple_get:
    lea rdi, [l_]
    mov rsi, r14
    mov rdx, r13
    call lv
    mov rax, [r14 + CExpr.type]
    cmp dword [rax + Type.kind], TY_RANGE
    jne .tuple_field
    mov edx, [r12 + CExpr.index]
    shl edx, 3
    jmp .plus
.tuple_field:
    call .foff
    jmp .plus
.opt_get:
    mov rdi, [r14 + CExpr.type]
    call type_opt_is_pointer
    test al, al
    je .opt_value
    mov rdi, rbx
    mov rsi, r14
    mov rdx, r13
    call lv
    jmp .done
.opt_value:
    lea rdi, [l_]
    mov rsi, r14
    mov rdx, r13
    call lv
    mov rdi, [r14 + CExpr.type]
    call tl
    mov edx, [rax + TL.voff]
    jmp .plus
.index:
    mov eax, [r13 + Vec.len]
    mov [qm_], eax
    lea rdi, [l_]
    mov rsi, r14
    mov rdx, r13
    call lv
    ; uniq: the list is known to be private
    xor r15d, r15d
    cmp dword [r14 + CExpr.kind], CE_VAR
    jne .uniq_flag
    mov rax, [r14 + CExpr.var]
    movzx r15d, byte [rax + CVar.unique]
.uniq_flag:
    movzx eax, byte [r12 + CExpr.no_cow]
    or r15d, eax
    mov rdi, r12
    call par_chk
    mov [pc_], eax
    mov rdi, [r12 + CExpr.b]
    lea rsi, [i_]
    call simple_loc
    test eax, eax
    je .index_value
    cmp dword [pc_], 0
    je .index_ready
.index_value:
    ; what the place holds is released if the index leaves early
    xor edi, edi
    call push_sc
    mov rdi, r13
    mov esi, [qm_]
    call sc_add_post
    mov rdi, [r12 + CExpr.b]
    call ev
    xor edi, edi
    call pop_sc
    test r15d, r15d
    je .index_slot
    cmp dword [pc_], 0
    jne .index_slot
    E x_mov_rr, G_RCX, G_RAX
    LREG rsp + LOC + 32, G_RCX
    jmp .index_ready
.index_slot:
    lea rdi, [i_]
    call tmp8
    XSTORE_B G_RBP, [i_ + VL.off], G_RAX, 8
.index_ready:
    test r15d, r15d
    jne .unique_done
    lea rdi, [l_]
    mov rsi, [r14 + CExpr.type]
    call list_unique
.unique_done:
    cmp dword [pc_], 0
    je .stripe_done
    mov rdi, r12
    lea rsi, [i_]
    call stripe_test
    mov byte [rel no_stripe_once], 1
.stripe_done:
    cmp dword [i_ + VL.k], L_REG
    jne .load_index
    cmp dword [i_ + VL.reg], G_RCX
    je .index_loaded
.load_index:
    mov edi, G_RCX
    lea rsi, [i_]
    mov rdx, [rel t_int]
    call load_int
.index_loaded:
    mov edi, G_RAX
    lea rsi, [l_]
    mov rdx, [r14 + CExpr.type]
    call load_int
    mov rdi, r12
    mov rsi, [r12 + CExpr.type]
    xor edx, edx
    call index_addr
.in_slot:                             ; the address in rax into a slot: *out = lind(slot, 0)
    lea rdi, [t_]
    call tmp8
    XSTORE_B G_RBP, [t_ + VL.off], G_RAX, 8
    mov eax, [t_ + VL.off]
    LIND rbx, eax, 0
    jmp .done
.map_get:
    mov eax, [r13 + Vec.len]
    mov [qm_], eax
    lea rdi, [l_]
    mov rsi, r14
    mov rdx, r13
    call lv
    xor edi, edi
    call push_sc
    mov rdi, r13
    mov esi, [qm_]
    call sc_add_post
    lea rdi, [i_]                     ; the key
    mov rsi, [r12 + CExpr.b]
    call ev_tmp
    xor edi, edi
    call pop_sc
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [a_]
    lea rsi, [l_]
    call arg_ptr
    lea rdi, [a_]
    mov rsi, [r14 + CExpr.type]
    call map_tds
    CALL_RT "csn_map_unique", a_, 0
    mov dword [a_ + Vec.len], 0
    lea rdi, [a_]
    lea rsi, [l_]
    call arg_word
    lea rdi, [a_]
    lea rsi, [i_]
    call arg_ptr
    lea rdi, [a_]
    mov rsi, [r14 + CExpr.type]
    call map_tds
    LOCID r12 + CExpr.loc
    lea rdi, [a_]
    movsxd rsi, eax
    call arg_imm
    CALL_RT "csn_map_get", a_, 0
    lea rdi, [t_]
    call tmp8
    XSTORE_B G_RBP, [t_ + VL.off], G_RAX, 8
    mov rax, [r14 + CExpr.type]
    lea rdi, [i_]
    mov rsi, [rax + Type.elem]
    call release_at
    mov eax, [t_ + VL.off]
    LIND rbx, eax, 0
.done:
    mov rax, rbx
    GLEAVE
; .foff: edx = tl(p->a->type)->foff[p->index] (an inner helper of lv; r12 = p, r14 = p->a)
.foff:
    sub rsp, 8
    mov rdi, [r14 + CExpr.type]
    call tl
    mov rax, [rax + TL.foff]
    movsxd rcx, dword [r12 + CExpr.index]
    mov edx, [rax + rcx*4]
    add rsp, 8
    ret

; ======================================================================== calls to CSafe functions

; static bool ret_in_mem(Func *f): the result is written through a hidden pointer
ret_in_mem:
    xor eax, eax
    cmp byte [rdi + Func.is_ctor], 0
    jne .done
    sub rsp, 8
    mov rdi, [rdi + Func.ret]
    call vc_of
    add rsp, 8
    cmp eax, VC_AGG
    sete al
    movzx eax, al
.done:
    ret

; static void run_after(Afters *af): what happens after a call: write back a copied
; argument, release, or make private
;   rbx = af, r12d = i, r13 = the After, r14d = the frame depth to go back to,
;   [wq_] = Post, [l_] = the place
%define wq_ rsp+LOC
%define l_ rsp+LOC+16
run_after:
    GENTER 48
    mov rbx, rdi
    xor r12d, r12d
.loop:
    cmp r12d, [rbx + Vec.len]
    jge .done
    imul r13, r12, After_size
    add r13, [rbx + Vec.data]
    mov eax, [r13 + After.kind]
    cmp eax, AF_WRITEBACK
    je .writeback
    cmp eax, AF_RELEASE
    je .release
    cmp eax, AF_UNIQUE
    jne .next
    lea rdi, [r13 + After.t]
    mov rsi, [r13 + After.type]
    call list_unique
    jmp .next
.release:
    lea rdi, [r13 + After.t]
    mov rsi, [r13 + After.type]
    call release_at
    jmp .next
.writeback:
    mov r14d, [rel fdepth]
    mov qword [wq_], 0
    mov qword [wq_ + 8], 0
    lea rdi, [l_]
    mov rsi, [r13 + After.arg]
    lea rdx, [wq_]
    call lv
    lea rdi, [l_]
    mov rsi, [r13 + After.type]
    call release_at
    lea rdi, [l_]
    lea rsi, [r13 + After.t]
    mov rdx, [r13 + After.type]
    call copy_loc
    lea rdi, [wq_]
    xor esi, esi
    call run_post
    mov [rel fdepth], r14d
.next:
    inc r12d
    jmp .loop
.done:
    GLEAVE

; static bool later_effects(CExpr *e, int i): does any argument after i do anything
; (so that reading argument i later would differ)?
;   rbx = e, r12d = k
later_effects:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    lea r12d, [rsi + 1]
.loop:
    cmp r12d, [rbx + CExpr.nargs]
    jge .no
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    call has_effects
    test eax, eax
    jne .yes
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    je .next
    cmp byte [rax + r12], 0
    jne .yes
.next:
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

; static bool inline_wrapper(CExpr *e): a call of a function whose whole body is
; `return <math function>(its float parameters)` becomes that intrinsic in place
;   rbx = e, r12 = f, r13 = the intrinsic, r14d = i, [c_] = a copy of it
%define c_ rsp+LOC
inline_wrapper:
    GENTER CExpr_size
    mov rbx, rdi
    mov r12, [rbx + CExpr.fn]
    cmp byte [r12 + Func.is_method], 0
    jne .no
    cmp byte [r12 + Func.is_lambda], 0
    jne .no
    cmp dword [r12 + Func.nbody], 1
    jne .no
    mov rax, [r12 + Func.body]
    mov rax, [rax]
    cmp dword [rax + CStmt.kind], CS_RETURN
    jne .no
    mov r13, [rax + CStmt.e]
    test r13, r13
    je .no
    cmp dword [r13 + CExpr.kind], CE_INTR
    jne .no
    cmp dword [r13 + CExpr.op], I_CMATH
    jne .no
    mov eax, [r13 + CExpr.nargs]
    cmp eax, [rbx + CExpr.nargs]
    jne .no
    cmp eax, [r12 + Func.nparams]
    jne .no
    xor r14d, r14d
.arg:
    cmp r14d, [r13 + CExpr.nargs]
    jge .yes
    mov rax, [r13 + CExpr.args]
    mov rax, [rax + r14*8]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .no
    mov rcx, [r12 + Func.params]
    mov rcx, [rcx + r14*8]
    cmp [rax + CExpr.var], rcx
    jne .no
    cmp byte [rcx + CVar.is_ref], 0
    jne .no
    mov rax, [rcx + CVar.type]
    cmp rax, [rel t_float]
    jne .no
    inc r14d
    jmp .arg
.yes:
    lea rdi, [c_]
    mov rsi, r13
    mov edx, CExpr_size
    call memcpy
    mov rax, [rbx + CExpr.args]
    mov [c_ + CExpr.args], rax
    mov rax, [rbx + CExpr.loc]
    mov [c_ + CExpr.loc], rax
    mov eax, [rbx + CExpr.loc + 8]
    mov [c_ + CExpr.loc + 8], eax
    lea rdi, [c_]
    xor esi, esi
    call intr_x
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    GLEAVE

; static void call_x(CExpr *e, VL *dst): a call of a CSafe function (or method, or
; constructor); a result kept in memory goes to *dst
;   rbx = e, r12 = f, r13d = n, r14 = a[] (VL), r15 = aval[] (bool), and in the frame:
%define is_new_ rsp+LOC            ; int
%define has_recv_ rsp+LOC+4        ; int
%define direct_ rsp+LOC+8          ; int
%define i_ rsp+LOC+12              ; int
%define q_ rsp+LOC+16              ; Post
%define after_ rsp+LOC+32          ; Afters
%define ob_ rsp+LOC+48             ; VL: the new object's slot
%define args_ rsp+LOC+80           ; Args
%define res_ rsp+LOC+96            ; VL
%define sl_ rsp+LOC+128            ; VL
%define t_ rsp+LOC+160             ; VL
%define dst_ rsp+LOC+192           ; VL *
%define mem_ret_ rsp+LOC+200       ; int
%define nx_ rsp+LOC+204            ; int
%define k_ rsp+LOC+208             ; int
%define arg_ rsp+LOC+216           ; CExpr *
%define rt_ rsp+LOC+224            ; Type *
%define qm_ rsp+LOC+232            ; int: q.len before a place
call_x:
    GENTER 240
    mov rbx, rdi
    mov [dst_], rsi
    mov r12, [rbx + CExpr.fn]
    cmp dword [rbx + CExpr.kind], CE_CALL
    jne .no_wrapper
    mov rdi, rbx
    call inline_wrapper
    test eax, eax
    jne .out
.no_wrapper:
    mov r13d, [rbx + CExpr.nargs]
    xor eax, eax
    cmp byte [r12 + Func.is_ctor], 0
    je .is_new
    cmp r13d, [r12 + Func.nparams]
    sete al
.is_new:
    mov [is_new_], eax
    xor ecx, ecx
    cmp byte [r12 + Func.is_method], 0
    je .has_recv
    test eax, eax
    sete cl
.has_recv:
    mov [has_recv_], ecx
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    mov qword [after_], 0
    mov qword [after_ + 8], 0
    ; the last argument may stay in rax / xmm0 when every argument after it is a
    ; plain value read in place
    mov dword [direct_], -1
    cmp dword [is_new_], 0
    jne .direct_done
    cmp dword [rbx + CExpr.kind], CE_CALL_VIRT
    jne .direct_ok
    cmp byte [r12 + Func.has_overrides], 0
    jne .direct_done
.direct_ok:
    cmp r13d, 5
    jg .direct_done
    mov dword [nx_], 0
    xor r14d, r14d
.count_x:
    cmp r14d, r13d
    jge .counted_x
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r14*8]
    mov rdi, [rax + CExpr.type]
    call type_is_float
    movzx eax, al
    add [nx_], eax
    inc r14d
    jmp .count_x
.counted_x:
    lea r14d, [r13 - 1]
.scan:
    test r14d, r14d
    js .direct_done
    cmp dword [nx_], 8
    jg .direct_done
    mov rax, [rbx + CExpr.args]
    mov r15, [rax + r14*8]            ; arg
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    je .scan_recv
    cmp byte [rax + r14], 0
    jne .direct_done
.scan_recv:
    test r14d, r14d
    jne .scan_plain
    cmp dword [has_recv_], 0
    jne .direct_done
.scan_plain:
    mov rdi, [r15 + CExpr.type]
    call managed
    test al, al
    jne .scan_take
    mov rdi, [r15 + CExpr.type]
    call vc_of
    cmp eax, VC_AGG
    je .scan_take
    mov rdi, r15
    lea rsi, [sl_]
    call simple_loc
    test eax, eax
    je .scan_take
    dec r14d
    jmp .scan
.scan_take:
    mov rdi, [r15 + CExpr.type]
    call vc_of
    cmp eax, VC_AGG
    je .direct_done
    mov [direct_], r14d
.direct_done:
    lea edi, [r13 + 2]
    shl edi, 5                        ; sizeof(VL) * (n + 2)
    call xalloc
    mov r14, rax
    lea edi, [r13 + 2]
    call xalloc
    mov r15, rax
    VLZERO rsp + LOC + 48
    cmp dword [is_new_], 0
    je .args
    ; a constructor call with `new`: the object first
    mov qword [args_], 0
    mov qword [args_ + 8], 0
    mov rdi, [r12 + Func.owner]
    call tl
    movsxd rsi, dword [rax + TL.objsize]
    lea rdi, [args_]
    call arg_imm
    CALL_RT "csn_alloc0", args_, 0
    XMOVMI_B G_RAX, 0, 1, 8
    mov rdi, [r12 + Func.owner]
    call cls_label
    E x_lea_label, G_RCX, eax
    XSTORE_B G_RAX, 8, G_RCX, 8
    lea rdi, [ob_]
    call tmp8
    XSTORE_B G_RBP, [ob_ + VL.off], G_RAX, 8
.args:
    xor edi, edi
    call push_sc
    cmp dword [is_new_], 0
    je .args_scoped
    lea rdi, [ob_]                    ; released if an argument leaves early
    mov rsi, [r12 + Func.owner]
    call sc_add
.args_scoped:
    mov dword [i_], 0
.arg:
    mov eax, [i_]
    cmp eax, r13d
    jge .args_done
    mov rcx, [rbx + CExpr.args]
    mov rcx, [rcx + rax*8]
    mov [arg_], rcx
    mov byte [r15 + rax], 1
    test eax, eax
    jne .not_recv
    cmp dword [has_recv_], 0
    je .not_recv
    ; the receiver
    cmp byte [r12 + Func.is_ctor], 0
    je .recv_struct
    lea rdi, [sl_]                    ; super(...): the object under construction
    mov rsi, [arg_]
    call peek
    mov rax, [arg_]
    mov rdi, r14
    lea rsi, [sl_]
    mov rdx, [rax + CExpr.type]
    call in_mem
    jmp .arg_next
.recv_struct:
    mov rax, [r12 + Func.owner]
    cmp dword [rax + Type.kind], TY_STRUCT
    jne .not_recv
    mov byte [r15], 0
    mov rdi, [arg_]
    call is_place
    test eax, eax
    je .recv_copy
    mov rdi, [arg_]
    call through_object
    test eax, eax
    jne .recv_copy
    mov eax, [q_ + Vec.len]
    mov [qm_], eax
    mov rdi, r14
    mov rsi, [arg_]
    lea rdx, [q_]
    call lv
    lea rdi, [q_]
    mov esi, [qm_]
    call sc_add_post
    jmp .arg_next
.recv_copy:
    mov rdi, r14
    mov rsi, [arg_]
    call ev_tmp
    mov rax, [arg_]                   ; released if a later argument leaves early
    mov rdi, r14
    mov rsi, [rax + CExpr.type]
    call sc_add
    mov r8d, AF_RELEASE
    cmp byte [rbx + CExpr.by_copy], 0
    je .recv_after
    mov rdi, [arg_]
    call is_place
    mov r8d, AF_RELEASE
    test eax, eax
    je .recv_after
    mov r8d, AF_WRITEBACK
.recv_after:
    mov edi, r8d
    mov rsi, r14
    call .push_after
    jmp .arg_next
.not_recv:
    mov eax, [i_]
    mov rcx, [rbx + CExpr.refs]
    test rcx, rcx
    je .by_value
    cmp byte [rcx + rax], 0
    je .by_value
    ; a `ref` argument: the place itself, or a copy written back afterwards
    mov byte [r15 + rax], 0
    mov rdi, [arg_]
    call through_object
    test eax, eax
    jne .ref_copy
    mov eax, [q_ + Vec.len]
    mov [qm_], eax
    call .cur_a
    mov rsi, [arg_]
    lea rdx, [q_]
    call lv
    lea rdi, [q_]
    mov esi, [qm_]
    call sc_add_post
    mov rax, [arg_]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .arg_next
    mov rcx, [rax + CExpr.var]
    cmp byte [rcx + CVar.unique], 0
    je .arg_next
    mov rcx, [rax + CExpr.type]
    cmp dword [rcx + Type.kind], TY_LIST
    jne .arg_next
    call .cur_a
    mov rsi, rdi
    mov edi, AF_UNIQUE
    call .push_after
    jmp .arg_next
.ref_copy:
    call .cur_a
    mov rsi, [arg_]
    call ev_tmp
    call .cur_a                       ; released if a later argument leaves early
    mov rax, [arg_]
    mov rsi, [rax + CExpr.type]
    call sc_add
    call .cur_a
    mov rsi, rdi
    mov edi, AF_WRITEBACK
    call .push_after
    jmp .arg_next
.by_value:
    mov rax, [arg_]
    mov rdi, [rax + CExpr.type]
    call managed
    test al, al
    jne .not_simple
    mov rax, [arg_]
    mov rdi, [rax + CExpr.type]
    call vc_of
    cmp eax, VC_AGG
    je .not_simple
    mov rdi, [arg_]
    lea rsi, [sl_]
    call simple_loc
    test eax, eax
    je .not_simple
    mov rdi, rbx
    mov esi, [i_]
    call later_effects
    test eax, eax
    jne .not_simple
    call .cur_a
    VLCOPY rdi, rsp + LOC + 128
    jmp .arg_next
.not_simple:
    mov eax, [i_]
    cmp eax, [direct_]
    jne .to_tmp
    mov rax, [arg_]
    mov rdi, [rax + CExpr.type]
    call vc_of
    cmp eax, VC_INT
    je .direct_int
    cmp eax, VC_F64
    je .direct_flt
    cmp eax, VC_F32
    jne .to_tmp
.direct_flt:
    mov rdi, [arg_]
    call ev
    call .cur_a
    LXREG rdi, 0
    jmp .arg_next
.direct_int:
    mov rdi, [arg_]
    call ev
    call .cur_a
    LREG rdi, G_RAX
    jmp .arg_next
.to_tmp:
    call .cur_a
    mov rsi, [arg_]
    call ev_tmp
    call .cur_a
    mov rax, [arg_]
    mov rsi, [rax + CExpr.type]
    call sc_add
.arg_next:
    inc dword [i_]
    jmp .arg
.args_done:
    xor edi, edi
    call pop_sc
    ; the hidden result pointer, then the receiver and arguments
    mov qword [args_], 0
    mov qword [args_ + 8], 0
    VLZERO rsp + LOC + 96
    mov rdi, r12
    call ret_in_mem
    mov [mem_ret_], eax
    test eax, eax
    je .no_res
    mov rsi, [dst_]
    test rsi, rsi
    je .res_tmp
    VLCOPY rsp + LOC + 96, rsi
    jmp .res_arg
.res_tmp:
    lea rdi, [res_]
    mov rsi, [r12 + Func.ret]
    call tmp_for
.res_arg:
    lea rdi, [args_]
    lea rsi, [res_]
    call arg_ptr
.no_res:
    cmp dword [is_new_], 0
    je .pass_args
    lea rdi, [args_]
    lea rsi, [ob_]
    call arg_word
.pass_args:
    mov dword [i_], 0
.pass_arg:
    mov eax, [i_]
    cmp eax, r13d
    jge .passed
    call .cur_a
    mov rsi, rdi
    mov eax, [i_]
    cmp byte [r15 + rax], 0
    jne .pass_val
    lea rdi, [args_]
    call arg_ptr
    jmp .pass_next
.pass_val:
    mov rdx, rsi
    mov rcx, [rbx + CExpr.args]
    mov rcx, [rcx + rax*8]
    mov rsi, [rcx + CExpr.type]
    lea rdi, [args_]
    call arg_val
.pass_next:
    inc dword [i_]
    jmp .pass_arg
.passed:
    cmp dword [rbx + CExpr.kind], CE_CALL_VIRT
    jne .direct_call
    cmp byte [r12 + Func.has_overrides], 0
    je .direct_call
    ; find the method in the receiver's class
    lea rdi, [t_]
    call tmp8
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    mov edi, G_RAX
    mov rsi, r14
    mov rdx, [rax + CExpr.type]
    call load_int
    XLOAD_B G_RAX, G_RAX, 8, 8, 0
    XLOAD_B G_RAX, G_RAX, 32, 8, 0
    mov eax, [r12 + Func.slot]
    shl eax, 3
    XLOAD_B G_RAX, G_RAX, eax, 8, 0
    XSTORE_B G_RBP, [t_ + VL.off], G_RAX, 8
    lea rdi, [args_]
    mov esi, -1
    lea rdx, [t_]
    call do_call
    jmp .called
.direct_call:
    mov rdi, r12
    call func_label
    lea rdi, [args_]
    mov esi, eax
    xor edx, edx
    call do_call
.called:
    cmp dword [is_new_], 0
    je .after
    mov edi, G_RAX
    lea rsi, [ob_]
    mov rdx, [rel t_int]
    call load_int
    jmp .out
.after:
    cmp dword [q_ + Vec.len], 0
    jne .post
    cmp dword [after_ + Vec.len], 0
    je .check_dst
.post:
    mov rax, [r12 + Func.ret]
    cmp byte [r12 + Func.is_ctor], 0
    je .rt_known
    mov rax, [rel t_void]
.rt_known:
    mov [rt_], rax
    mov rdi, rax
    call vc_of
    mov [k_], eax
    VLZERO rsp + LOC + 160
    call .k_scalar
    jne .no_save
    lea rdi, [t_]
    mov rsi, [rt_]
    call save_v
.no_save:
    lea rdi, [q_]
    xor esi, esi
    call run_post
    lea rdi, [after_]
    call run_after
    call .k_scalar
    jne .check_dst
    lea rdi, [t_]
    mov rsi, [rt_]
    call load_v
.check_dst:
    cmp dword [mem_ret_], 0
    je .out
    cmp qword [dst_], 0
    jne .out
    FATAL "internal error: native code generator: a call's result has nowhere to go"
.out:
    GLEAVE
; inner helpers of call_x (they see its frame 8 bytes further up)
; .cur_a: rdi = &a[i]
.cur_a:
    mov edi, [rsp + 8 + LOC + 12]
    shl edi, 5
    add rdi, r14
    ret
; .k_scalar: ZF set when [k_] is VC_INT, VC_F64 or VC_F32
.k_scalar:
    mov eax, [rsp + 8 + LOC + 208]
    cmp eax, VC_INT
    je .ks
    cmp eax, VC_F64
    je .ks
    cmp eax, VC_F32
.ks:
    ret
; .push_after: after += { edi = kind, arg, *rsi = the VL, arg->type }
.push_after:
    push rdi
    push rsi
    sub rsp, 8
    lea rdi, [rsp + 32 + LOC + 32]
    mov esi, After_size
    call vslot
    add rsp, 8
    pop rsi
    pop rdi
    mov [rax + After.kind], edi
    mov rcx, [rsp + 8 + LOC + 216]
    mov [rax + After.arg], rcx
    VLCOPY rax + After.t, rsi
    mov rcx, [rcx + CExpr.type]
    mov [rax + After.type], rcx
    ret

; ======================================================================== intrinsics

; The intrinsics that are a plain call: every argument is borrowed and passed by
; value (by pointer when it is bigger than a word), then come the extra arguments
; the flags ask for; the result is owned. (op, flags, run-time function)
section .rodata
align 8
simple_intrs:
%macro SIMPLE 3
    dd %1, %2
    dq %%name
    [section .rodata.names progbits alloc noexec nowrite align=1]
    %%name: db %3, 0
    __SECT__
%endmacro
    SIMPLE I_STR_CONCAT, 0, "csn_str_concat"
    SIMPLE I_STR_CONTAINS, 0, "csn_str_contains"
    SIMPLE I_STR_DECODE, 0, "csn_str_decode"
    SIMPLE I_STR_CHARLEN, 0, "csn_str_charlen"
    SIMPLE I_STR_FROM_BYTES, 0, "csn_str_from_list"
    SIMPLE I_STR_BYTES, XF_TD_BYTE, "csn_str_bytes"
    SIMPLE I_STR_FROM_CHAR, 0, "csn_str_from_char"
    SIMPLE I_LIST_CONCAT, XF_TD_RET_ELEM, "csn_list_concat"
    SIMPLE I_LIST_REPEAT, XF_TD_RET_ELEM | XF_LOC, "csn_list_repeat"
    SIMPLE I_PRINT, XF_ONE, "csn_print"
    SIMPLE I_WRITE, XF_ZERO, "csn_print"
    SIMPLE I_READ_LINE, 0, "csn_read_line"
    SIMPLE I_EXIT, 0, "csn_exit"
    SIMPLE I_ARGS, XF_TD_STRING, "csn_args"
    SIMPLE I_CLOCK, 0, "csn_clock"
    SIMPLE I_RANDOM, 0, "csn_random"
    SIMPLE I_ENV, 0, "csn_env"
    SIMPLE I_READ_FILE, 0, "csn_read_file"
    SIMPLE I_WRITE_FILE, 0, "csn_write_file"
    SIMPLE I_MAP_LIVE, XF_MAP0, "csn_map_live"
    SIMPLE I_PAR_FOR, 0, "csn_parallel_for"
    SIMPLE I_PAR_RUN, 0, "csn_parallel_run"
    SIMPLE I_PAR_CHUNKS, 0, "csn_par_chunks"
    SIMPLE I_ATOMIC_NEW, 0, "csn_atomic_new"
    SIMPLE I_ATOMIC_ADD, 0, "csn_atomic_add"
    SIMPLE I_ATOMIC_GET, 0, "csn_atomic_get"
    SIMPLE I_ATOMIC_SET, 0, "csn_atomic_set"
    SIMPLE I_SLEEP, 0, "csn_sleep"
    SIMPLE I_NOW, 0, "csn_now"
    SIMPLE I_SEED, 0, "csn_seed"
    SIMPLE I_LIST_DIR, XF_TD_STRING, "csn_list_dir"
    SIMPLE I_APPEND_FILE, 0, "csn_append_file"
    SIMPLE I_FILE_EXISTS, 0, "csn_file_exists"
    SIMPLE I_REMOVE_FILE, 0, "csn_remove_file"
    SIMPLE I_WEAK_NEW, 0, "csn_weak_of"
    SIMPLE I_WEAK_GET, 0, "csn_weak_get"
simple_intrs_end:
section .text

; arg_flt(Args *a, int cls, VL *src, Type *t): an Arg { cls, *src, false, t }
;   rbx = cls, r12 = src, r13 = t
arg_flt:
    push rbx
    push r12
    push r13
    mov ebx, esi
    mov r12, rdx
    mov r13, rcx
    call arg_new
    mov [rax + Arg.cls], ebx
    VLCOPY rax + Arg.src, r12
    mov [rax + Arg.t], r13
    pop r13
    pop r12
    pop rbx
    ret

; static void simple_intr(CExpr *e, const char *name, int flags, VL *dst)
;   rbx = e, r12 = name, r13d = flags, r14 = c[] (the borrowed arguments), r15d = i
%define q_ rsp+LOC
%define a_ rsp+LOC+16
%define t_ rsp+LOC+32
simple_intr:
    GENTER 64
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    mov edi, [rbx + CExpr.nargs]
    inc edi
    shl edi, 5
    call xalloc
    mov r14, rax
    mov rdi, [rbx + CExpr.args]
    mov esi, [rbx + CExpr.nargs]
    mov rdx, r14
    lea rcx, [q_]
    call borrow_all
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    xor r15d, r15d
.arg:
    cmp r15d, [rbx + CExpr.nargs]
    jge .extras
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r15*8]
    mov rdi, [rax + CExpr.type]
    mov [t_], rdi
    call vc_of
    mov rsi, r15
    shl rsi, 5
    add rsi, r14                      ; &c[i]
    cmp eax, VC_AGG
    je .ptr
    cmp eax, VC_F64
    je .flt
    cmp eax, VC_F32
    je .flt
    lea rdi, [a_]
    mov rdx, rsi
    mov rsi, [t_]
    call arg_val
    jmp .next
.ptr:
    lea rdi, [a_]
    call arg_ptr
    jmp .next
.flt:
    mov [t_ + 8], eax                 ; the class
    cmp dword [rsi + VL.k], L_IMM
    jne .flt_arg
    mov rdi, rsi                      ; c[i] = in_mem(c[i], t): a constant needs memory
    mov rdx, [t_]
    call in_mem
    mov rsi, rax
.flt_arg:
    lea rdi, [a_]
    mov rdx, rsi
    mov esi, [t_ + 8]
    mov rcx, [t_]
    call arg_flt
.next:
    inc r15d
    jmp .arg
.extras:
    test r13d, XF_TD_ELEM0
    je .map0
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    mov rax, [rax + CExpr.type]
    mov rdi, [rax + Type.elem]
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
.map0:
    test r13d, XF_MAP0
    je .ret_elem
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    lea rdi, [a_]
    mov rsi, [rax + CExpr.type]
    call map_tds
.ret_elem:
    test r13d, XF_TD_RET_ELEM
    je .byte
    mov rax, [rbx + CExpr.type]
    mov rdi, [rax + Type.elem]
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
.byte:
    test r13d, XF_TD_BYTE
    je .string
    mov rdi, [rel t_byte]
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
.string:
    test r13d, XF_TD_STRING
    je .loc
    mov rdi, [rel t_string]
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
.loc:
    test r13d, XF_LOC
    je .one
    LOCID rbx + CExpr.loc
    lea rdi, [a_]
    movsxd rsi, eax
    call arg_imm
.one:
    test r13d, XF_ONE
    je .zero
    lea rdi, [a_]
    mov esi, 1
    call arg_imm
.zero:
    test r13d, XF_ZERO
    je .call
    lea rdi, [a_]
    xor esi, esi
    call arg_imm
.call:
    mov rdi, [rbx + CExpr.type]
    call vc_of
    cmp eax, VC_AGG
    jne .scalar
    FATAL "internal error: native code generator: intrinsic result in memory"
.scalar:
    mov rdx, [rbx + CExpr.type]
    cmp rdx, [rel t_void]
    jne .ret
    xor edx, edx
.ret:
    mov rdi, r12
    lea rsi, [a_]
    call call_rt
    lea rdi, [q_]
    mov rsi, [rbx + CExpr.type]
    call run_post
    GLEAVE

; map_put_slot(VL *m, Type *mt, VL *k, VL *val): the end of every map insertion
; (csn_map_put; if the key was there, the new key and the old value are released; the
; owned value at val, if any, goes into the slot)
;   rbx = m, r12 = mt, r13 = k, r14 = val, r15d = skip label, [ex_], [slot_], [a_]
%define ex_ rsp+LOC
%define slot_ rsp+LOC+32
%define a_ rsp+LOC+64
%define s_ rsp+LOC+80
map_put_slot:
    GENTER 112
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    lea rdi, [ex_]
    call tmp8
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [a_]
    mov rsi, rbx
    call arg_ptr
    lea rdi, [a_]
    mov rsi, r13
    call arg_ptr
    lea rdi, [a_]
    mov rsi, r12
    call map_tds
    lea rdi, [a_]
    lea rsi, [ex_]
    call arg_ptr
    CALL_RT "csn_map_put", a_, 0
    lea rdi, [slot_]
    call tmp8
    XSTORE_B G_RBP, [slot_ + VL.off], G_RAX, 8
    NEWLABEL
    mov r15d, eax
    XLOAD_B G_RAX, G_RBP, [ex_ + VL.off], 1, 0
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_E, r15d
    mov rdi, r13
    mov rsi, [r12 + Type.elem]
    call release_at
    mov eax, [slot_ + VL.off]
    LIND rsp + LOC + 80, eax, 0
    test r14, r14
    je .skip
    lea rdi, [s_]
    mov rsi, [r12 + Type.val]
    call release_at
.skip:
    BIND r15d
    test r14, r14
    je .done
    lea rdi, [s_]
    mov rsi, r14
    mov rdx, [r12 + Type.val]
    call copy_loc
.done:
    GLEAVE

; static void map_put_x(VL m, Type *mt, CExpr *key, VL *val): m is the place of the
; map; val where the owned value is (NULL for a set)
;   rbx = m, r12 = mt, r13 = key, r14 = val, [k_] = the key
%define k_ rsp+LOC
map_put_x:
    GENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    lea rdi, [k_]
    mov rsi, r13
    call ev_tmp
    mov rdi, rbx
    mov rsi, r12
    lea rdx, [k_]
    mov rcx, r14
    call map_put_slot
    GLEAVE

; static void intr_x(CExpr *e, VL *dst): an intrinsic
;   rbx = e, r12 = dst, r13 = e->args, r14d = loc, r15 = a type at hand; the frame:
%define q_ rsp+LOC              ; Post
%define A_ rsp+LOC+16           ; Args
%define c_ rsp+LOC+32           ; VL c[4]
%define l_ rsp+LOC+160          ; VL
%define v_ rsp+LOC+192          ; VL
%define r_ rsp+LOC+224          ; VL
%define i_ rsp+LOC+256          ; VL
%define s_ rsp+LOC+288          ; VL
%define n1_ rsp+LOC+320         ; int: a label
%define n2_ rsp+LOC+324         ; int: a label
%define et_ rsp+LOC+328         ; Type *
intr_x:
    GENTER 336
    mov rbx, rdi
    mov r12, rsi
    mov r13, [rbx + CExpr.args]
    ; a plain call?
    lea rax, [rel simple_intrs]
    mov ecx, [rbx + CExpr.op]
.find:
    lea rdx, [rel simple_intrs_end]
    cmp rax, rdx
    jae .not_simple
    cmp [rax], ecx
    je .simple
    add rax, 16
    jmp .find
.simple:
    mov rdi, rbx
    mov rsi, [rax + 8]
    mov edx, [rax + 4]
    mov rcx, r12
    call simple_intr
    jmp .out
.not_simple:
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    mov qword [A_], 0
    mov qword [A_ + 8], 0
    LOCID rbx + CExpr.loc
    mov r14d, eax
    xor r15d, r15d                    ; the first argument's type (most cases want it)
    cmp dword [rbx + CExpr.nargs], 0
    je .op
    mov rax, [r13]
    mov r15, [rax + CExpr.type]
.op:
    mov eax, [rbx + CExpr.op]
    cmp eax, I_LEN
    je .len
    cmp eax, I_LIST_PUSH
    je .list_push
    cmp eax, I_LIST_POP
    je .list_pop
    cmp eax, I_LIST_INSERT
    je .list_insert
    cmp eax, I_LIST_REMOVE_AT
    je .list_remove_at
    cmp eax, I_LIST_UNIQUE
    je .list_unique
    cmp eax, I_LIST_EXTEND
    je .list_extend
    cmp eax, I_MUTEX_NEW
    je .mutex_new
    cmp eax, I_LIST_CLEAR
    je .list_clear
    cmp eax, I_LIST_CONTAINS
    je .list_contains
    cmp eax, I_MAP_HAS
    je .map_has
    cmp eax, I_MAP_GETOPT
    je .map_getopt
    cmp eax, I_MAP_SET
    je .map_set
    cmp eax, I_MAP_REMOVE
    je .map_remove
    cmp eax, I_MAP_CLEAR
    je .map_clear
    cmp eax, I_MAP_CAP
    je .map_cap
    cmp eax, I_MAP_KEY_AT
    je .map_at
    cmp eax, I_MAP_VAL_AT
    je .map_at
    cmp eax, I_SET_ADD
    je .set_add
    cmp eax, I_RANGE_HAS
    je .range_has
    cmp eax, I_PARSE_INT
    je .parse
    cmp eax, I_PARSE_FLOAT
    je .parse
    cmp eax, I_ABS
    je .abs
    cmp eax, I_CMATH
    je .cmath
    cmp eax, I_STREAM_NEXT
    je .stream_next
    STR rdi, "internal error: native code generator: intrinsic %d is not supported"
    mov esi, [rbx + CExpr.op]
    and rsp, -16
    xor eax, eax
    call fatal

.len:
    mov rdi, r13
    mov esi, 1
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    cmp dword [r15 + Type.kind], TY_RANGE
    jne .len_count
    lea rdi, [l_]
    lea rsi, [c_]
    mov edx, 8
    call lplus
    mov edi, G_RAX
    lea rsi, [l_]
    mov rdx, [rel t_int]
    call load_int
    mov edi, G_RCX
    lea rsi, [c_]
    mov rdx, [rel t_int]
    call load_int
    MOVRI G_RDX, 0
    E x_alu_rr, ALU_SUB, G_RAX, G_RCX
    E x_cmov, CC_LE, G_RAX, G_RDX
    jmp .post_int
.len_count:                           ; len of a string or list, count of a map or set
    mov edi, G_RAX
    lea rsi, [c_]
    mov rdx, r15
    call load_int
    XLOAD_B G_RAX, G_RAX, 8, 8, 0
.post_int:
    mov rsi, [rel t_int]
    jmp .post

.list_push:
    mov rax, [r15 + Type.elem]
    mov [et_], rax
    call .lv0
    call .scope_q
    lea rdi, [v_]
    mov rsi, [r13 + 8]
    call ev_tmp
    call .unscope
    call .arg_l_td
    CALL_RT "csn_list_push_slot", A_, 0
.slot_value:                          ; the slot's address in rax: the owned value at v goes there
    lea rdi, [s_]
    call tmp8
    XSTORE_B G_RBP, [s_ + VL.off], G_RAX, 8
    mov eax, [s_ + VL.off]
    LIND rsp + LOC + 288, eax, 0
    lea rdi, [s_]
    lea rsi, [v_]
    mov rdx, [et_]
    call copy_loc
    xor esi, esi
    jmp .post

.list_pop:
    mov rax, [r15 + Type.elem]
    mov [et_], rax
    call .lv0
    call .r_dst
    call .arg_l_td
    lea rdi, [A_]
    lea rsi, [r_]
    call arg_ptr
    call .arg_loc
    CALL_RT "csn_list_pop", A_, 0
.load_r:                              ; a scalar result is loaded from r
    mov rdi, [et_]
    call vc_of
    cmp eax, VC_AGG
    je .post_et
    lea rdi, [r_]
    mov rsi, [et_]
    call load_v
.post_et:
    mov rsi, [et_]
    jmp .post

.list_insert:
    mov rax, [r15 + Type.elem]
    mov [et_], rax
    call .lv0
    call .scope_q
    lea rdi, [i_]
    mov rsi, [r13 + 8]
    call ev_tmp
    lea rdi, [v_]
    mov rsi, [r13 + 16]
    call ev_tmp
    call .unscope
    call .arg_l_td
    lea rdi, [A_]
    lea rsi, [i_]
    call arg_word
    call .arg_loc
    CALL_RT "csn_list_insert_slot", A_, 0
    jmp .slot_value

.list_remove_at:
    mov rax, [r15 + Type.elem]
    mov [et_], rax
    call .lv0
    call .scope_q
    lea rdi, [i_]
    mov rsi, [r13 + 8]
    call ev_tmp
    call .unscope
    call .r_dst
    call .arg_l_td
    lea rdi, [A_]
    lea rsi, [i_]
    call arg_word
    lea rdi, [A_]
    lea rsi, [r_]
    call arg_ptr
    call .arg_loc
    CALL_RT "csn_list_remove_at", A_, 0
    jmp .load_r

.list_unique:
    call .lv0
    lea rdi, [l_]
    mov rsi, r15
    call list_unique
    xor esi, esi
    jmp .post

.list_extend:
    lea rdi, [v_]                     ; the other list
    mov rsi, [r13 + 8]
    call ev_tmp
    mov rax, [r13 + 8]
    lea rdi, [q_]
    lea rsi, [v_]
    mov rdx, [rax + CExpr.type]
    call post_add
    call .scope_q
    call .lv0
    call .unscope
    lea rdi, [A_]
    lea rsi, [l_]
    call arg_ptr
    lea rdi, [A_]
    lea rsi, [v_]
    call arg_word
    mov rdi, [r15 + Type.elem]
    call .arg_td
    CALL_RT "csn_list_extend", A_, 0
    xor esi, esi
    jmp .post

.mutex_new:
    lea rdi, [v_]
    mov rsi, [r13]
    call ev_tmp
    mov rdi, r15
    call .arg_td
    lea rdi, [A_]
    lea rsi, [v_]
    call arg_ptr
    CALL_RT "csn_mutex_new", A_, 0
    jmp .out

.list_clear:
    call .lv0
    lea rdi, [A_]
    lea rsi, [l_]
    call arg_ptr
    mov rdi, [r15 + Type.elem]
    call .arg_td
    CALL_RT "csn_list_clear", A_, 0
    xor esi, esi
    jmp .post

.list_contains:
    call .borrow0_key1
    lea rdi, [A_]
    lea rsi, [l_]
    call arg_word
    lea rdi, [A_]
    lea rsi, [v_]
    call arg_ptr
    mov rdi, [r15 + Type.elem]
    call .arg_td
    CALL_RT "csn_list_contains", A_, [rel t_bool]
    jmp .post_bool

.map_has:
    call .borrow0_key1
    call .arg_m_k_tds
    CALL_RT "csn_map_has", A_, [rel t_bool]
.post_bool:
    mov rsi, [rel t_bool]
    jmp .post

.map_getopt:
    call .borrow0_key1
    call .arg_m_k_tds
    CALL_RT "csn_map_find", A_, 0
    lea rdi, [s_]                     ; p: the value's address (or null)
    call tmp8
    XSTORE_B G_RBP, [s_ + VL.off], G_RAX, 8
    NEWLABEL
    mov [n1_], eax                    ; none
    NEWLABEL
    mov [n2_], eax                    ; done
    mov rdi, [rbx + CExpr.type]
    call type_opt_is_pointer
    test al, al
    je .getopt_value
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_E, [n2_]
    XLOAD_B G_RAX, G_RAX, 0, 8, 0
    call retain_rax
    BIND [n2_]
    jmp .post_type
.getopt_value:
    mov rdi, [rbx + CExpr.type]
    call size_of
    mov rdi, r12
    mov esi, eax
    call zero_bytes
    XLOAD_B G_RAX, G_RBP, [s_ + VL.off], 8, 0
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_E, [n1_]
    lea rdi, [i_]
    mov rsi, r12
    mov edx, G_R10
    call lmem
    XMOVMI_P i_, 1, 1
    mov rdi, [rbx + CExpr.type]
    call tl
    lea rdi, [v_]                     ; vd
    mov rsi, r12
    mov edx, [rax + TL.voff]
    call lplus
    mov eax, [s_ + VL.off]
    LIND rsp + LOC + 288, eax, 0
    lea rdi, [v_]
    lea rsi, [s_]
    mov rdx, [r15 + Type.val]
    call copy_loc
    lea rdi, [v_]
    mov rsi, [r15 + Type.val]
    call retain_at
    BIND [n1_]
.post_type:
    mov rsi, [rbx + CExpr.type]
    jmp .post

.map_set:
    call .lv0
    call .scope_q
    lea rdi, [i_]                     ; the key is worked out before the value, as written
    mov rsi, [r13 + 8]
    call ev_tmp
    lea rdi, [i_]
    mov rsi, [r15 + Type.elem]
    call sc_add
    lea rdi, [v_]
    mov rsi, [r13 + 16]
    call ev_tmp
    call .unscope
    lea rdi, [l_]
    mov rsi, r15
    lea rdx, [i_]
    lea rcx, [v_]
    call map_put_slot
    xor esi, esi
    jmp .post

.map_remove:
    call .lv0
    call .scope_q
    lea rdi, [v_]
    mov rsi, [r13 + 8]
    lea rdx, [q_]
    call addr_of
    call .unscope
    lea rdi, [A_]
    lea rsi, [l_]
    call arg_ptr
    lea rdi, [A_]
    lea rsi, [v_]
    call arg_ptr
    lea rdi, [A_]
    mov rsi, r15
    call map_tds
    CALL_RT "csn_map_remove", A_, 0
    xor esi, esi
    jmp .post

.map_clear:
    call .lv0
    lea rdi, [A_]
    lea rsi, [l_]
    call arg_ptr
    lea rdi, [A_]
    mov rsi, r15
    call map_tds
    CALL_RT "csn_map_clear", A_, 0
    xor esi, esi
    jmp .post

.map_cap:
    mov rdi, r13
    mov esi, 1
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    mov edi, G_RAX
    lea rsi, [c_]
    mov rdx, r15
    call load_int
    XLOAD_B G_RAX, G_RAX, 16, 8, 0
    jmp .post_int

.map_at:
    mov rdi, r13
    mov esi, 2
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    mov rax, [r15 + Type.elem]
    cmp dword [rbx + CExpr.op], I_MAP_KEY_AT
    je .at_type
    mov rax, [r15 + Type.val]
.at_type:
    mov [et_], rax                    ; rt_: the key or value type
    lea rdi, [A_]
    lea rsi, [c_]
    call arg_word
    lea rdi, [A_]
    mov rsi, [rel t_int]
    lea rdx, [c_ + VL_size]
    call arg_val
    lea rdi, [A_]
    mov rsi, r15
    call map_tds
    lea rsi, [A_]
    xor edx, edx
    cmp dword [rbx + CExpr.op], I_MAP_KEY_AT
    jne .val_at
    STR rdi, "csn_map_key_at"
    jmp .at_call
.val_at:
    STR rdi, "csn_map_val_at"
.at_call:
    call call_rt
    lea rdi, [s_]
    call tmp8
    XSTORE_B G_RBP, [s_ + VL.off], G_RAX, 8
    mov eax, [s_ + VL.off]
    LIND rsp + LOC + 288, eax, 0
    mov rdi, [et_]
    call vc_of
    cmp eax, VC_AGG
    jne .at_scalar
    mov rdi, r12
    lea rsi, [s_]
    mov rdx, [et_]
    call copy_loc
    mov rdi, r12
    mov rsi, [et_]
    call retain_at
    jmp .post_et
.at_scalar:
    lea rdi, [s_]
    mov rsi, [et_]
    call load_v
    mov rdi, [et_]
    call managed
    test al, al
    je .post_et
    call retain_rax
    jmp .post_et

.set_add:
    call .lv0
    call .scope_q
    lea rdi, [l_]
    mov rsi, r15
    mov rdx, [r13 + 8]
    xor ecx, ecx
    call map_put_x
    call .unscope
    xor esi, esi
    jmp .post

.range_has:
    mov rdi, r13
    mov esi, 2
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    NEWLABEL
    mov [n1_], eax                    ; no
    NEWLABEL
    mov [n2_], eax                    ; done
    mov edi, G_RCX
    lea rsi, [c_ + VL_size]
    mov rdx, [rel t_int]
    call load_int
    mov edi, G_RAX
    lea rsi, [c_]
    mov rdx, [rel t_int]
    call load_int
    E x_alu_rr, ALU_CMP, G_RCX, G_RAX
    E x_jcc, CC_L, [n1_]
    lea rdi, [l_]
    lea rsi, [c_]
    mov edx, 8
    call lplus
    mov edi, G_RAX
    lea rsi, [l_]
    mov rdx, [rel t_int]
    call load_int
    E x_alu_rr, ALU_CMP, G_RCX, G_RAX
    E x_jcc, CC_GE, [n1_]
    MOVRI G_RAX, 1
    E x_jmp, [n2_]
    BIND [n1_]
    MOVRI G_RAX, 0
    BIND [n2_]
    jmp .post_bool

.parse:
    mov rdi, r13
    mov esi, 1
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    mov rdi, [rbx + CExpr.type]
    call size_of
    mov rdi, r12
    mov esi, eax
    call zero_bytes
    mov rdi, [rbx + CExpr.type]
    call tl
    lea rdi, [v_]
    mov rsi, r12
    mov edx, [rax + TL.voff]
    call lplus
    lea rdi, [A_]
    lea rsi, [c_]
    call arg_word
    lea rdi, [A_]
    lea rsi, [v_]
    call arg_ptr
    lea rsi, [A_]
    mov rdx, [rel t_bool]
    cmp dword [rbx + CExpr.op], I_PARSE_INT
    jne .parse_float
    STR rdi, "csn_parse_int"
    jmp .parse_call
.parse_float:
    STR rdi, "csn_parse_float"
.parse_call:
    call call_rt
    lea rdi, [i_]
    mov rsi, r12
    mov edx, G_R10
    call lmem
    XSTORE_P i_, G_RAX, 1
    xor esi, esi
    jmp .post

.abs:
    mov rdi, r13
    mov esi, 1
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    mov r15, [rbx + CExpr.type]
    mov rdi, r15
    call type_is_float
    test al, al
    je .abs_int
    lea rsi, [c_]
    cmp dword [c_ + VL.k], L_IMM
    jne .abs_load
    lea rdi, [l_]
    mov rdx, r15
    call in_mem
    lea rsi, [l_]
.abs_load:
    xor edi, edi
    mov rdx, r15
    call load_flt
    mov rdi, 0x7fffffffffffffff
    cmp r15, [rel t_f32]
    jne .abs_mask
    mov edi, 0x7fffffff
.abs_mask:
    call .and_mask
    jmp .abs_done
.abs_int:
    mov edi, G_RAX
    lea rsi, [c_]
    mov rdx, r15
    call load_int
    mov rdi, r15
    call type_is_signed
    test al, al
    je .abs_done
    NEWLABEL
    mov [n2_], eax
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_NS, [n2_]
    mov rdi, r15
    call size_of
    cmp eax, 8
    jne .abs_narrow
    E x_unary, 3, G_RAX
    call .overflow_stub
    E x_jcc, CC_O, eax
    jmp .abs_bound
.abs_narrow:
    lea ecx, [rax*8 - 1]
    mov rdx, -1
    shl rdx, cl                       ; -(1 << (size * 8 - 1))
    ALURI ALU_CMP, G_RAX, rdx
    call .overflow_stub
    E x_jcc, CC_E, eax
    E x_unary, 3, G_RAX
.abs_bound:
    BIND [n2_]
.abs_done:
    mov rsi, r15
    jmp .post

.cmath:
    cmp dword [rbx + CExpr.nargs], 1
    jne .cmath_call
    mov rdi, [rbx + CExpr.sval]
    STR rsi, "sqrt"
    call strcmp
    test eax, eax
    je .cmath_inline
    mov rdi, [rbx + CExpr.sval]
    STR rsi, "fabs"
    call strcmp
    test eax, eax
    jne .cmath_call
.cmath_inline:
    mov rdi, [r13]
    call ev
    mov rax, [rbx + CExpr.sval]
    cmp byte [rax], 's'
    jne .cmath_fabs
    E x_fop, 0x51, 0, 0, 0
    jmp .out
.cmath_fabs:
    mov rdi, 0x7fffffffffffffff
    call .and_mask
    jmp .out
.cmath_call:
    mov rdi, r13
    mov esi, [rbx + CExpr.nargs]
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    xor r15d, r15d
.cmath_arg:
    cmp r15d, [rbx + CExpr.nargs]
    jge .cmath_args_done
    mov rsi, r15
    shl rsi, 5
    lea rax, [c_]
    add rsi, rax
    cmp dword [rsi + VL.k], L_IMM
    jne .cmath_f64
    lea rdi, [l_]
    mov rdx, [rel t_float]
    call in_mem
    lea rsi, [l_]
.cmath_f64:
    lea rdi, [A_]
    call arg_f64
    inc r15d
    jmp .cmath_arg
.cmath_args_done:
    STR rdi, "csn_m_%s"
    mov rsi, [rbx + CExpr.sval]
    xor eax, eax
    call xfmt
    mov rdi, rax
    lea rsi, [A_]
    xor edx, edx
    call call_rt
    mov rsi, [rel t_float]
    jmp .post

.stream_next:
    ; the stream is held for the length of the call: the generator's body is free to
    ; drop other holders
    lea rdi, [l_]                     ; g
    call tmp8
    mov rdi, [r13]
    call ev
    XSTORE_B G_RBP, [l_ + VL.off], G_RAX, 8
    mov rdi, [rbx + CExpr.type]
    call type_opt_is_pointer
    test al, al
    je .next_value
    lea rdi, [r_]
    call tmp8
    XMOVMI_B G_RBP, [r_ + VL.off], 0, 8
    lea rdi, [A_]
    lea rsi, [l_]
    call arg_word
    lea rdi, [A_]
    lea rsi, [r_]
    call arg_ptr
    call .arg_loc
    CALL_RT "csn_gen_next", A_, [rel t_bool]
    NEWLABEL
    mov [n1_], eax
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_NE, [n1_]
    XMOVMI_B G_RBP, [r_ + VL.off], 0, 8
    BIND [n1_]
    call .release_g
    mov edi, G_RAX
    lea rsi, [r_]
    mov rdx, [rel t_int]
    call load_int
    jmp .out
.next_value:
    mov rdi, [rbx + CExpr.type]
    call size_of
    mov rdi, r12
    mov esi, eax
    call zero_bytes
    lea rdi, [A_]
    lea rsi, [l_]
    call arg_word
    mov rdi, [rbx + CExpr.type]
    call tl
    lea rdi, [v_]
    mov rsi, r12
    mov edx, [rax + TL.voff]
    call lplus
    lea rdi, [A_]
    lea rsi, [v_]
    call arg_ptr
    call .arg_loc
    CALL_RT "csn_gen_next", A_, [rel t_bool]
    lea rdi, [i_]
    mov rsi, r12
    mov edx, G_R10
    call lmem
    XSTORE_P i_, G_RAX, 1
    call .release_g
    jmp .out

.post:                                ; run_post(&q, rsi)
    lea rdi, [q_]
    call run_post
.out:
    GLEAVE

; inner helpers of intr_x: they run on its frame, which is 8 bytes further up
%define IX(x) rsp + 8 + LOC + x
; .lv0: l = lv(args[0], &q)
.lv0:
    lea rdi, [IX(160)]
    mov rsi, [r13]
    lea rdx, [IX(0)]
    jmp lv
; .r_dst: r = dst ? *dst : tmp_for(et)
.r_dst:
    test r12, r12
    je .r_tmp
    VLCOPY rsp + 8 + LOC + 224, r12
    ret
.r_tmp:
    lea rdi, [IX(224)]
    mov rsi, [IX(328)]
    jmp tmp_for
; .arg_l_td: arg_ptr(&A, l); arg_lab(&A, td_label(et))
.arg_l_td:
    sub rsp, 8
    lea rdi, [rsp + 16 + LOC + 16]
    lea rsi, [rsp + 16 + LOC + 160]
    call arg_ptr
    mov rdi, [rsp + 16 + LOC + 328]
    add rsp, 8
; .arg_td: arg_lab(&A, td_label(rdi))
.arg_td:
    sub rsp, 8
    call td_label
    lea rdi, [rsp + 16 + LOC + 16]
    mov esi, eax
    call arg_lab
    add rsp, 8
    ret
; .arg_loc: arg_imm(&A, loc)
.arg_loc:
    lea rdi, [IX(16)]
    movsxd rsi, r14d
    jmp arg_imm
; .borrow0_key1: l = borrow1(args[0], &q); v = addr_of(args[1], &q)
.borrow0_key1:
    sub rsp, 8
    lea rdi, [rsp + 16 + LOC + 160]
    mov rsi, [r13]
    lea rdx, [rsp + 16 + LOC]
    call borrow1
    xor edi, edi                      ; the container is released if the key leaves early
    call push_sc
    lea rdi, [rsp + 16 + LOC]
    xor esi, esi
    call sc_add_post
    lea rdi, [rsp + 16 + LOC + 192]
    mov rsi, [r13 + 8]
    lea rdx, [rsp + 16 + LOC]
    call addr_of
    xor edi, edi
    call pop_sc
    add rsp, 8
    ret
; .scope_q: push_sc(0); sc_add_post(&q, 0): what q holds is released if what follows
; leaves early
.scope_q:
    sub rsp, 8
    xor edi, edi
    call push_sc
    lea rdi, [rsp + 16 + LOC]
    xor esi, esi
    call sc_add_post
    add rsp, 8
    ret
; .unscope: pop_sc(false)
.unscope:
    xor edi, edi
    jmp pop_sc
; .arg_m_k_tds: arg_word(&A, l); arg_ptr(&A, v); map_tds(&A, args[0]->type)
.arg_m_k_tds:
    sub rsp, 8
    lea rdi, [rsp + 16 + LOC + 16]
    lea rsi, [rsp + 16 + LOC + 160]
    call arg_word
    lea rdi, [rsp + 16 + LOC + 16]
    lea rsi, [rsp + 16 + LOC + 192]
    call arg_ptr
    lea rdi, [rsp + 16 + LOC + 16]
    mov rsi, r15
    call map_tds
    add rsp, 8
    ret
; .overflow_stub: eax = stub(ST_OVERFLOW, loc, 0, 0)
.overflow_stub:
    mov edi, ST_OVERFLOW
    mov esi, r14d
    xor edx, edx
    xor ecx, ecx
    jmp stub
; .and_mask: xmm1 = the 16-byte constant rdi; xmm0 &= xmm1
.and_mask:
    sub rsp, 40
    mov esi, 16
    call const_label
    lea rdi, [rsp]
    mov esi, eax
    xor edx, edx
    call mabs
    lea r11, [rsp]
    mov edi, 1
    xor esi, esi
    lea rax, [rel x_movf_rm]
    call callm
    E x_andp, 0, 1
    add rsp, 40
    ret
; .release_g: load_int(RAX, g, t_int); release_rax(args[0]->type)
.release_g:
    sub rsp, 8
    mov edi, G_RAX
    lea rsi, [rsp + 16 + LOC + 160]
    mov rdx, [rel t_int]
    call load_int
    mov rax, [r13]
    mov rdi, [rax + CExpr.type]
    call release_rax
    add rsp, 8
    ret

; ======================================================================== conversions

; Float to whole number: the range each target type accepts (as doubles), by kind.
section .rodata
align 8
f2i_ranges:                           ; kind, lo, hi, (unused: rows of 32 bytes as below)
    dq TY_I8, -128.0, 127.0, 0
    dq TY_I16, -32768.0, 32767.0, 0
    dq TY_I32, -2147483648.0, 2147483647.0, 0
    dq TY_U8, 0.0, 255.0, 0
    dq TY_U16, 0.0, 65535.0, 0
    dq TY_U32, 0.0, 4294967295.0, 0
    dq TY_U64, 0.0, 18446744073709549568.0, 0
    dq -1, -9223372036854775808.0, 9223372036854774784.0, 0  ; any other
two63_f:    dq 9223372036854775808.0
; Whole number to whole number: kind, lo, hi, hi_max (-1: the target holds every
; non-negative value of a signed source)
i2i_ranges:
    dq TY_I8, -128, 127, 0
    dq TY_I16, -32768, 32767, 0
    dq TY_I32, -2147483648, 2147483647, 0
    dq TY_U8, 0, 255, 0
    dq TY_U16, 0, 65535, 0
    dq TY_U32, 0, 4294967295, 0
    dq TY_U64, 0, 0, 1
    dq TY_CHAR, 0, 0x10FFFF, 0
    dq -1, 0x8000000000000000, 0x7fffffffffffffff, -1           ; any other
section .text

; range_row(table rdi, kind esi): the row for the kind (the last row when none is)
range_row:
.look:
    cmp qword [rdi], -1
    je .found
    cmp [rdi], rsi
    je .found
    add rdi, 32
    jmp .look
.found:
    mov rax, rdi
    ret

; void u64_to_f(int f32): rax holds an unsigned 64-bit number; xmm0 = it as a float.
; A whole number past 2^63 does not fit the signed conversion: halve it, keeping the
; low bit, convert, double.   ebx = f32, r12d = big label, r13d = done label
u64_to_f:
    push rbx
    push r12
    push r13
    mov ebx, edi
    NEWLABEL
    mov r12d, eax
    NEWLABEL
    mov r13d, eax
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_S, r12d
    E x_cvtsi2f, 0, G_RAX, ebx
    E x_jmp, r13d
    BIND r12d
    E x_mov_rr, G_RCX, G_RAX
    E x_shift_ri, 5, G_RCX, 1
    ALURI ALU_AND, G_RAX, 1
    E x_alu_rr, ALU_OR, G_RCX, G_RAX
    E x_cvtsi2f, 0, G_RCX, ebx
    E x_fop, 0x58, 0, 0, ebx
    BIND r13d
    pop r13
    pop r12
    pop rbx
    ret

; movf_const(int x, uint64_t bits): x_movf_rm(x, mabs(const_label(bits, 8), 0), 0)
;   ebx = x
%define m_ rsp+LOC
movf_const:
    GENTER 32
    mov ebx, edi
    mov rdi, rsi
    mov esi, 8
    call const_label
    lea rdi, [m_]
    mov esi, eax
    xor edx, edx
    call mabs
    XMOVFRM_P ebx, m_, 0
    GLEAVE

; static void conv_x(CExpr *e): a conversion between number types
;   rbx = e, r12 = from, r13 = to, r14d = loc, r15 = a row of a range table
%define big_ rsp+LOC
%define done_ rsp+LOC+4
%define uns_ rsp+LOC+8
conv_x:
    GENTER 16
    mov rbx, rdi
    mov rax, [rbx + CExpr.a]
    mov r12, [rax + CExpr.type]
    mov r13, [rbx + CExpr.type]
    LOCID rbx + CExpr.loc
    mov r14d, eax
    mov rdi, [rbx + CExpr.a]
    call ev
    mov rdi, r13
    call type_is_float
    test al, al
    je .to_int
    ; to a float
    xor r15d, r15d
    cmp r13, [rel t_f32]
    sete r15b                         ; f32
    mov rdi, r12
    call type_is_float
    test al, al
    je .from_int
    cmp r12, r13
    je .out
    E x_cvtf2f, 0, 0, r15d
    jmp .out
.from_int:
    cmp dword [r12 + Type.kind], TY_U64
    jne .signed_to_f
    mov edi, r15d
    call u64_to_f
    jmp .out
.signed_to_f:
    E x_cvtsi2f, 0, G_RAX, r15d
    jmp .out
.to_int:
    mov rdi, r12
    call type_is_float
    test al, al
    je .int_to_int
    ; float to whole number: checked against the target's range by the run time
    lea rdi, [rel f2i_ranges]
    mov esi, [r13 + Type.kind]
    call range_row
    mov r15, rax
    cmp r12, [rel t_f32]
    jne .bounds
    E x_cvtf2f, 0, 0, 0
.bounds:
    mov edi, 1
    mov rsi, [r15 + 8]
    call movf_const
    mov edi, 2
    mov rsi, [r15 + 16]
    call movf_const
    call .type_name
    E x_lea_label, G_RDI, eax
    movsxd rsi, r14d
    MOVRI G_RSI, rsi
    XCALL_RT "csn_f2i_check"
    cmp dword [r13 + Type.kind], TY_U64
    jne .f2i_signed
    ; past 2^63: subtract it first, then put the top bit back
    NEWLABEL
    mov [big_], eax
    NEWLABEL
    mov [done_], eax
    mov edi, 1
    mov rsi, [rel two63_f]
    call movf_const
    E x_ucomi, 0, 1, 0
    E x_jcc, CC_AE, [big_]
    E x_cvttf2si, G_RAX, 0, 0
    E x_jmp, [done_]
    BIND [big_]
    E x_fop, 0x5C, 0, 1, 0
    E x_cvttf2si, G_RAX, 0, 0
    mov rsi, 0x8000000000000000
    MOVRI G_RCX, rsi
    E x_alu_rr, ALU_XOR, G_RAX, G_RCX
    BIND [done_]
    jmp .out
.f2i_signed:
    E x_cvttf2si, G_RAX, 0, 0
    jmp .norm
.int_to_int:
    mov rdi, rbx
    call chk
    test eax, eax
    je .norm
    ; the value must fit: compare it, read with its own signedness, against the
    ; target's range
    mov rdi, r12
    call type_is_signed
    xor ecx, ecx
    test al, al
    sete cl
    mov [uns_], ecx
    lea rdi, [rel i2i_ranges]
    mov esi, [r13 + Type.kind]
    call range_row
    mov r15, rax
    call .type_name
    mov ecx, eax
    mov edi, ST_FIT
    mov esi, r14d
    mov edx, [uns_]
    call stub
    mov [big_], eax                   ; bad
    ; hi_max of the last row: !src_unsigned
    mov rax, [r15 + 24]
    cmp rax, -1
    jne .hi_max_known
    xor eax, eax
    cmp dword [uns_], 0
    sete al
.hi_max_known:
    mov [done_], eax                  ; hi_max
    cmp dword [uns_], 0
    je .signed_src
    ; 0 <= v; only the top can be passed
    cmp dword [r13 + Type.kind], TY_INT
    jne .uns_hi
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_S, [big_]
    jmp .norm
.uns_hi:
    cmp dword [done_], 0
    jne .norm
    MOVRI G_RCX, [r15 + 16]
    E x_alu_rr, ALU_CMP, G_RAX, G_RCX
    E x_jcc, CC_A, [big_]
    jmp .norm
.signed_src:
    mov rax, 0x8000000000000000
    cmp [r15 + 8], rax
    je .hi
    MOVRI G_RCX, [r15 + 8]
    E x_alu_rr, ALU_CMP, G_RAX, G_RCX
    E x_jcc, CC_L, [big_]
.hi:
    cmp dword [done_], 0
    jne .norm
    mov rax, 0x7fffffffffffffff
    cmp [r15 + 16], rax
    je .norm
    MOVRI G_RCX, [r15 + 16]
    E x_alu_rr, ALU_CMP, G_RAX, G_RCX
    E x_jcc, CC_G, [big_]
.norm:
    mov edi, G_RAX
    mov rsi, r13
    call norm
.out:
    GLEAVE
; .type_name: eax = cstr_label(type_str(to), strlen(...))   (r13 = to)
.type_name:
    push rbx
    mov rdi, r13
    call type_str
    mov rbx, rax
    mov rdi, rax
    call strlen
    mov rdi, rbx
    mov esi, eax
    call cstr_label
    pop rbx
    ret

; ======================================================================== text building

; static void strbuild_x(CExpr *e): an interpolated string, built in a cs_buf on the
; stack frame
;   rbx = e, r12d = i, r13 = the part, r14 = its format (or NULL), r15 = its type
%define b_ rsp+LOC              ; VL: the buffer
%define v_ rsp+LOC+32           ; VL: the part's value
%define st_ rsp+LOC+64          ; VL: the length before the part
%define q_ rsp+LOC+96           ; Post
%define a_ rsp+LOC+112          ; Args
%define w_ rsp+LOC+128          ; Args
%define m_ rsp+LOC+144          ; Mem / VL
%define mark_ rsp+LOC+176       ; int
%define width_ rsp+LOC+180      ; int
%define prec_ rsp+LOC+184       ; int
%define hex_ rsp+LOC+188        ; int
%define pre_ rsp+LOC+192        ; VL *: the parts worked out first, or NULL
strbuild_x:
    GENTER 200
    mov rbx, rdi
    mov edi, CSN_BUF_SIZE
    mov esi, 8
    call tmp
    LFRAME rsp + LOC, eax
    MOVRI G_RAX, 0
    mov eax, [b_ + VL.off]
    XSTORE_B G_RBP, eax, G_RAX, 8
    mov eax, [b_ + VL.off]
    add eax, 8
    XSTORE_B G_RBP, eax, G_RAX, 8
    mov eax, [b_ + VL.off]
    add eax, 16
    XSTORE_B G_RBP, eax, G_RAX, 8
    ; when a part can leave early, every part is worked out before anything goes into
    ; the buffer
    mov qword [pre_], 0
    mov rdi, rbx
    call has_block
    test eax, eax
    je .parts
    mov edi, [rbx + CExpr.nargs]
    inc edi
    shl edi, 5
    call xalloc
    mov [pre_], rax
    xor edi, edi
    call push_sc
    xor r12d, r12d
.pre:
    cmp r12d, [rbx + CExpr.nargs]
    jge .pre_done
    mov rax, [rbx + CExpr.args]
    mov r13, [rax + r12*8]
    mov rdi, r13
    call is_lit
    test eax, eax
    jne .pre_next
    mov r15, r12
    shl r15, 5
    add r15, [pre_]                   ; &pre[i]
    mov rdi, r15
    mov rsi, r13
    call ev_tmp
    mov rdi, r15
    mov rsi, [r13 + CExpr.type]
    call sc_add
.pre_next:
    inc r12d
    jmp .pre
.pre_done:
    xor edi, edi
    call pop_sc
.parts:
    xor r12d, r12d
.part:
    cmp r12d, [rbx + CExpr.nargs]
    jge .take
    mov rax, [rbx + CExpr.args]
    mov r13, [rax + r12*8]
    xor r14d, r14d
    mov rax, [rbx + CExpr.fmts]
    test rax, rax
    je .fmt_known
    mov r14, [rax + r12*8]
.fmt_known:
    mov eax, [rel fdepth]
    mov [mark_], eax
    cmp dword [r13 + CExpr.kind], CE_STR
    jne .value
    test r14, r14
    jne .value
    ; literal text
    cmp dword [r13 + CExpr.slen], 0
    je .next_part
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [a_]
    lea rsi, [b_]
    call arg_ptr
    mov rdi, [r13 + CExpr.sval]
    mov esi, [r13 + CExpr.slen]
    call cstr_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
    lea rdi, [a_]
    movsxd rsi, dword [r13 + CExpr.slen]
    call arg_imm
    CALL_RT "csn_buf_put", a_, 0
    jmp .next_part
.value:
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    cmp qword [pre_], 0
    je .borrow
    mov rdi, r13
    call is_lit
    test eax, eax
    jne .borrow
    mov rax, r12                      ; the part worked out first: released after use
    shl rax, 5
    add rax, [pre_]
    VLCOPY rsp + LOC + 32, rax
    lea rdi, [q_]
    lea rsi, [v_]
    mov rdx, [r13 + CExpr.type]
    call post_add
    jmp .borrowed
.borrow:
    lea rdi, [v_]
    mov rsi, r13
    lea rdx, [q_]
    call borrow1
.borrowed:
    mov r15, [r13 + CExpr.type]
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    test r14, r14
    je .show
    ; a format: [width][.prec][x]
    xor eax, eax
    mov [width_], eax
    mov [hex_], eax
    mov dword [prec_], -1
    mov rsi, r14
.width:
    movzx ecx, byte [rsi]
    sub ecx, '0'
    cmp ecx, 9
    ja .dot
    imul eax, [width_], 10
    add eax, ecx
    mov [width_], eax
    inc rsi
    jmp .width
.dot:
    cmp byte [rsi], '.'
    jne .hex
    inc rsi
    mov dword [prec_], 0
.prec:
    movzx ecx, byte [rsi]
    sub ecx, '0'
    cmp ecx, 9
    ja .hex
    imul eax, [prec_], 10
    add eax, ecx
    mov [prec_], eax
    inc rsi
    jmp .prec
.hex:
    cmp byte [rsi], 'x'
    jne .parsed
    mov dword [hex_], 1
.parsed:
    lea rdi, [st_]
    call tmp8
    mov eax, [b_ + VL.off]
    add eax, 8
    XLOAD_B G_RAX, G_RBP, eax, 8, 0
    XSTORE_B G_RBP, [st_ + VL.off], G_RAX, 8
    cmp dword [hex_], 0
    je .fixed
    lea rdi, [a_]
    lea rsi, [b_]
    call arg_ptr
    lea rdi, [a_]
    mov rsi, r15
    lea rdx, [v_]
    call arg_val
    CALL_RT "csn_show_hex", a_, 0
    jmp .pad
.fixed:
    cmp dword [prec_], 0
    jl .general
    ; the value as a double
    mov rdi, r15
    call type_is_float
    test al, al
    je .fixed_int
    lea rsi, [v_]
    cmp dword [v_ + VL.k], L_IMM
    jne .fixed_load
    lea rdi, [m_]
    mov rdx, r15
    call in_mem
    lea rsi, [m_]
.fixed_load:
    xor edi, edi
    mov rdx, r15
    call load_flt
    cmp r15, [rel t_f32]
    jne .fixed_call
    E x_cvtf2f, 0, 0, 0
    jmp .fixed_call
.fixed_int:
    mov edi, G_RAX
    lea rsi, [v_]
    mov rdx, r15
    call load_int
    cmp dword [r15 + Type.kind], TY_U64
    jne .fixed_signed
    xor edi, edi
    call u64_to_f
    jmp .fixed_call
.fixed_signed:
    E x_cvtsi2f, 0, G_RAX, 0
.fixed_call:
    mov edi, G_RDI
    lea rsi, [b_]
    call lea_loc
    movsxd rsi, dword [prec_]
    MOVRI G_RSI, rsi
    XCALL_RT "csn_show_fixed"
    jmp .pad
.general:
    call .g_show
.pad:
    cmp dword [width_], 0
    je .post
    mov qword [w_], 0
    mov qword [w_ + 8], 0
    lea rdi, [w_]
    lea rsi, [b_]
    call arg_ptr
    lea rdi, [w_]
    lea rsi, [st_]
    call arg_word
    lea rdi, [w_]
    movsxd rsi, dword [width_]
    call arg_imm
    mov rdi, r15
    call type_is_number
    xor esi, esi
    test al, al
    sete sil
    lea rdi, [w_]
    call arg_imm
    CALL_RT "csn_pad", w_, 0
    jmp .post
.show:
    call .g_show
.post:
    lea rdi, [q_]
    xor esi, esi
    call run_post
    mov eax, [mark_]
    mov [rel fdepth], eax
.next_part:
    inc r12d
    jmp .part
.take:
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [a_]
    lea rsi, [b_]
    call arg_ptr
    CALL_RT "csn_buf_take", a_, 0
    GLEAVE
; .g_show: csn_g_show(td, &buf, in_mem(v), 0)   (on strbuild_x's frame, 8 bytes up)
.g_show:
    sub rsp, 8
    mov rdi, r15
    call td_label
    lea rdi, [rsp + 16 + LOC + 112]
    mov esi, eax
    call arg_lab
    lea rdi, [rsp + 16 + LOC + 112]
    lea rsi, [rsp + 16 + LOC]
    call arg_ptr
    lea rdi, [rsp + 16 + LOC + 144]
    lea rsi, [rsp + 16 + LOC + 32]
    mov rdx, r15
    call in_mem
    lea rdi, [rsp + 16 + LOC + 112]
    lea rsi, [rsp + 16 + LOC + 144]
    call arg_ptr
    lea rdi, [rsp + 16 + LOC + 112]
    xor esi, esi
    call arg_imm
    CALL_RT "csn_g_show", rsp + 16 + LOC + 112, 0
    add rsp, 8
    ret

; ======================================================================== blocks

; static void block_x(CExpr *e, VL *dst): a block with a value
;   rbx = e, r12 = dst, r13d = saved, [r_] = where the value waits
%define r_ rsp+LOC
block_x:
    GENTER 32
    mov rbx, rdi
    mov r12, rsi
    xor edi, edi
    call push_sc
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    call st_list
    VLZERO rsp + LOC
    xor r13d, r13d
    cmp qword [rbx + CExpr.a], 0
    je .pop
    mov rax, [rbx + CExpr.type]
    cmp rax, [rel t_void]
    je .void
    mov rdi, rax
    call vc_of
    cmp eax, VC_AGG
    jne .scalar
    mov rdi, [rbx + CExpr.a]
    mov rsi, r12
    call ev_to
    jmp .pop
.scalar:
    mov rdi, [rbx + CExpr.a]
    call ev
    lea rdi, [r_]
    mov rsi, [rbx + CExpr.type]
    call save_v
    mov r13d, 1
    jmp .pop
.void:
    mov rdi, [rbx + CExpr.a]
    call ev
.pop:
    mov edi, 1
    call pop_sc
    test r13d, r13d
    je .done
    lea rdi, [r_]
    mov rsi, [rbx + CExpr.type]
    call load_v
.done:
    GLEAVE

; ======================================================================== comparison helpers

; static int cc_for(int op, bool sign): the condition that means op holds
cc_for:
    cmp edi, OP_EQ
    je .eq
    cmp edi, OP_NE
    je .ne
    test sil, sil
    je .unsigned
    mov eax, CC_L
    cmp edi, OP_LT
    je .done
    mov eax, CC_LE
    cmp edi, OP_LE
    je .done
    mov eax, CC_G
    cmp edi, OP_GT
    je .done
    mov eax, CC_GE
    ret
.unsigned:
    mov eax, CC_B
    cmp edi, OP_LT
    je .done
    mov eax, CC_BE
    cmp edi, OP_LE
    je .done
    mov eax, CC_A
    cmp edi, OP_GT
    je .done
    mov eax, CC_AE
    ret
.eq:
    mov eax, CC_E
    ret
.ne:
    mov eax, CC_NE
.done:
    ret

; static bool is_scalar(Type *t): numbers, bools, chars, plain enums
;   rbx = t
is_scalar:
    push rbx
    mov rbx, rdi
    call type_is_number
    test al, al
    jne .yes
    mov eax, [rbx + Type.kind]
    cmp eax, TY_BOOL
    je .yes
    cmp eax, TY_CHAR
    je .yes
    cmp eax, TY_ENUM
    jne .no
    mov rdi, rbx
    call type_is_boxed_enum
    test al, al
    jne .no
.yes:
    mov eax, 1
    pop rbx
    ret
.no:
    xor eax, eax
    pop rbx
    ret

; static bool simple_loc(CExpr *e, VL *out): a whole number or float that can be read
; where it is, with no code and no test that could stop: a literal, a variable, a
; field of a struct variable
;   rbx = e, r12 = out, [b_] = the base
%define b_ rsp+LOC
simple_loc:
    GENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INT
    je .lit
    cmp eax, CE_BOOL
    je .lit
    cmp eax, CE_FLOAT
    je .lit
    cmp eax, CE_VAR
    je .var
    cmp eax, CE_FIELD
    je .field
    cmp eax, CE_TUPLE_GET
    je .field
    jmp .no
.lit:
    mov rdi, r12
    mov rsi, rbx
    call lit_loc
    jmp .yes
.var:
    lea rdi, [rel var_locs]
    mov rsi, [rbx + CExpr.var]
    call pmap_get
    test rax, rax
    je .no
    VLCOPY r12, rax
    jmp .yes
.field:
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_CLASS
    je .no
    mov rdi, [rbx + CExpr.a]
    lea rsi, [b_]
    call simple_loc
    test eax, eax
    je .no
    lea rdi, [b_]
    call is_mem
    test eax, eax
    je .no
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rbx + CExpr.kind], CE_TUPLE_GET
    jne .foff
    cmp dword [rax + Type.kind], TY_RANGE
    jne .foff
    mov edx, [rbx + CExpr.index]
    shl edx, 3
    jmp .plus
.foff:
    mov rdi, rax
    call tl
    mov rax, [rax + TL.foff]
    movsxd rcx, dword [rbx + CExpr.index]
    mov edx, [rax + rcx*4]
.plus:
    mov rdi, r12
    lea rsi, [b_]
    call lplus
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    GLEAVE

; static bool fits32(int64_t v)
fits32:
    movsxd rax, edi
    cmp rax, rdi
    sete al
    movzx eax, al
    ret

; static void alu_with(int op, VL b, Type *bt): rax = rax <op> b
;   edi = op, rsi = b, rdx = bt.   ebx = op, r12 = b, r13 = bt
%define m_ rsp+LOC
alu_with:
    GENTER 32
    mov ebx, edi
    mov r12, rsi
    mov r13, rdx
    mov eax, [r12 + VL.k]
    cmp eax, L_IMM
    jne .reg
    mov rdi, [r12 + VL.imm]
    call fits32
    test eax, eax
    je .reg
    ALURI ebx, G_RAX, [r12 + VL.imm]
    jmp .done
.reg:
    cmp dword [r12 + VL.k], L_REG
    jne .mem
    E x_alu_rr, ebx, G_RAX, [r12 + VL.reg]
    jmp .done
.mem:
    mov rdi, r12
    call is_mem
    test eax, eax
    je .load
    mov rdi, r13
    call size_of
    cmp eax, 8
    jne .load
    lea rdi, [m_]
    mov rsi, r12
    mov edx, G_R11
    call lmem
    XALURM_P ebx, G_RAX, m_
    jmp .done
.load:
    mov edi, G_RCX
    mov rsi, r12
    mov rdx, r13
    call load_int
    E x_alu_rr, ebx, G_RAX, G_RCX
.done:
    GLEAVE

; static bool no_calls(CExpr *e): can e be worked out without calling anything (so
; that caller-saved registers survive)?
;   rbx = e
no_calls:
    push rbx
    mov rbx, rdi
    test rbx, rbx
    je .yes
    mov rdi, [rbx + CExpr.type]
    call managed
    test al, al
    jne .no
    mov rdi, [rbx + CExpr.type]
    call vc_of
    cmp eax, VC_AGG
    je .no
    mov rdi, rbx
    call is_path
    test eax, eax
    je .kinds
    mov rdi, rbx
    call has_par_chk
    xor eax, 1
    pop rbx
    ret
.kinds:
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_BINOP
    je .binop
    cmp eax, CE_UNOP
    je .a
    cmp eax, CE_NOT
    je .a
    cmp eax, CE_CMP
    je .cmp
    cmp eax, CE_AND
    je .ab
    cmp eax, CE_OR
    je .ab
    cmp eax, CE_COND
    je .abc
    cmp eax, CE_CONV
    je .conv
    cmp eax, CE_INTR
    je .intr
    jmp .no
.binop:
    mov rdi, [rbx + CExpr.type]
    call type_is_float
    test al, al
    je .ab
    cmp dword [rbx + CExpr.op], OP_MOD
    je .no
    jmp .ab
.cmp:
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call is_scalar
    test eax, eax
    je .no
.ab:
    mov rdi, [rbx + CExpr.a]
    call no_calls
    test eax, eax
    je .no
    mov rdi, [rbx + CExpr.b]
    jmp .tail
.abc:
    mov rdi, [rbx + CExpr.a]
    call no_calls
    test eax, eax
    je .no
    mov rdi, [rbx + CExpr.b]
    call no_calls
    test eax, eax
    je .no
    mov rdi, [rbx + CExpr.c]
    jmp .tail
.conv:
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call type_is_float
    test al, al
    je .a
    mov rdi, [rbx + CExpr.type]
    call type_is_float
    test al, al
    je .no
.a:
    mov rdi, [rbx + CExpr.a]
.tail:
    call no_calls
    pop rbx
    ret
.intr:
    cmp dword [rbx + CExpr.op], I_CMATH
    jne .no
    cmp dword [rbx + CExpr.nargs], 1
    jne .no
    mov rdi, [rbx + CExpr.sval]
    STR rsi, "sqrt"
    call strcmp
    test eax, eax
    je .intr_arg
    mov rdi, [rbx + CExpr.sval]
    STR rsi, "fabs"
    call strcmp
    test eax, eax
    jne .no
.intr_arg:
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax]
    jmp .tail
.yes:
    mov eax, 1
    pop rbx
    ret
.no:
    xor eax, eax
    pop rbx
    ret

; static void two_operands_c(CExpr *ea, CExpr *eb, VL *b, bool commutes): work out two
; whole-number or float operands for an operation that only looks at them: the
; first ends up in rax / xmm0, the second is described by *b (a simple location, or
; rcx / xmm1). Same order of work as borrow_all.
;   rbx = ea, r12 = eb, r13 = b, r14d = fl (floats), r15d = a scratch register,
;   [a_] = ea's location, [m_] = a Mem, [t_] = a temporary
%define a_ rsp+LOC
%define t_ rsp+LOC+32
%define m_ rsp+LOC+64
two_operands_c:
    GENTER 96
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov [t_], ecx                     ; commutes (for a moment)
    mov rdi, [rbx + CExpr.type]
    call type_is_float
    movzx r14d, al
    cmp dword [t_], 0
    je .b_simple
    mov rdi, r12
    call has_effects
    test eax, eax
    jne .b_simple
    mov rdi, r12
    mov rsi, r13
    call simple_loc
    test eax, eax
    jne .b_simple
    mov rdi, rbx
    lea rsi, [a_]
    call simple_loc
    test eax, eax
    je .b_simple
    test r14d, r14d
    je .swap
    cmp dword [a_ + VL.k], L_IMM
    je .b_simple
.swap:                                ; commutes: b first, a read in place
    mov rdi, r12
    call ev
    VLCOPY r13, rsp + LOC
    jmp .done
.b_simple:
    mov rdi, r12
    mov rsi, r13
    call simple_loc
    test eax, eax
    je .a_simple
    mov rdi, rbx
    call ev
    test r14d, r14d
    je .done
    cmp dword [r13 + VL.k], L_IMM
    jne .done
    mov rdi, r13
    mov rsi, r13
    mov rdx, [r12 + CExpr.type]
    call in_mem
    jmp .done
.a_simple:
    ; (a plain value read before b in borrow_all; reading it after is the same when
    ; b changes nothing)
    mov rdi, r12
    call has_effects
    test eax, eax
    jne .path
    mov rdi, rbx
    lea rsi, [a_]
    call simple_loc
    test eax, eax
    je .path
    mov rdi, r12
    call ev
    test r14d, r14d
    je .a_simple_int
    E x_movf_rr, 1, 0
    lea rsi, [a_]
    cmp dword [a_ + VL.k], L_IMM
    jne .a_simple_flt
    lea rdi, [t_]
    mov rdx, [rbx + CExpr.type]
    call in_mem
    lea rsi, [t_]
.a_simple_flt:
    xor edi, edi
    mov rdx, [rbx + CExpr.type]
    call load_flt
    jmp .b_xmm1
.a_simple_int:
    E x_mov_rr, G_RCX, G_RAX
    mov edi, G_RAX
    lea rsi, [a_]
    mov rdx, [rbx + CExpr.type]
    call load_int
    jmp .b_rcx
.path:
    test r14d, r14d
    je .general
    mov rdi, r12
    call is_path
    test eax, eax
    je .general
    mov rdi, [r12 + CExpr.type]
    call managed
    test al, al
    jne .general
    mov rdi, r12
    call has_par_chk
    test eax, eax
    jne .general
    mov rdi, rbx
    call ev
    mov rdi, r12
    lea rsi, [m_]
    call path_mem
    test eax, eax
    je .path_peek
    xor ecx, ecx
    mov rax, [r12 + CExpr.type]
    cmp rax, [rel t_f32]
    sete cl
    XMOVFRM_P 1, m_, ecx
    jmp .b_xmm1
.path_peek:
    lea rdi, [t_]
    mov rsi, r12
    call peek
    mov edi, 1
    lea rsi, [t_]
    mov rdx, [r12 + CExpr.type]
    call load_flt
    jmp .b_xmm1
.general:
    mov rdi, rbx
    call ev
    mov rdi, r12
    call no_calls
    test eax, eax
    je .spill
    test r14d, r14d
    je .scratch_int
    cmp dword [rel flt_depth], 6
    jge .spill
    mov r15d, [rel flt_depth]
    add r15d, 2
    inc dword [rel flt_depth]
    E x_movf_rr, r15d, 0
    mov rdi, r12
    call ev
    dec dword [rel flt_depth]
    E x_movf_rr, 1, 0
    E x_movf_rr, 0, r15d
    jmp .b_xmm1
.scratch_int:
    cmp dword [rel int_depth], 4
    jge .spill
    movsxd rax, dword [rel int_depth]
    lea rcx, [rel int_scratch]
    mov r15d, [rcx + rax*4]
    inc dword [rel int_depth]
    E x_mov_rr, r15d, G_RAX
    mov rdi, r12
    call ev
    dec dword [rel int_depth]
    E x_mov_rr, G_RCX, G_RAX
    E x_mov_rr, G_RAX, r15d
    jmp .b_rcx
.spill:
    lea rdi, [t_]
    mov rsi, [rbx + CExpr.type]
    call save_v
    mov rdi, r12
    call ev
    test r14d, r14d
    je .spill_int
    E x_movf_rr, 1, 0
    xor edi, edi
    lea rsi, [t_]
    mov rdx, [rbx + CExpr.type]
    call load_flt
    jmp .b_xmm1
.spill_int:
    E x_mov_rr, G_RCX, G_RAX
    mov edi, G_RAX
    lea rsi, [t_]
    mov rdx, [rbx + CExpr.type]
    call load_int
.b_rcx:
    LREG r13, G_RCX
    jmp .done
.b_xmm1:
    LXREG r13, 1
.done:
    GLEAVE

; static void two_operands(CExpr *ea, CExpr *eb, VL *b)
two_operands:
    xor ecx, ecx
    jmp two_operands_c

; static void fop_with(int op, VL b, Type *t): xmm0 = xmm0 <op> b
;   ebx = op, r12 = b, r13d = f32
%define m_ rsp+LOC
fop_with:
    GENTER 32
    mov ebx, edi
    mov r12, rsi
    xor r13d, r13d
    cmp rdx, [rel t_f32]
    sete r13b
    cmp dword [r12 + VL.k], L_XREG
    jne .mem
    E x_fop, ebx, 0, [r12 + VL.reg], r13d
    jmp .done
.mem:
    lea rdi, [m_]
    mov rsi, r12
    mov edx, G_R11
    call lmem
    XFOPM_P ebx, 0, m_, r13d
.done:
    GLEAVE

; static void ucomi_with(VL b, Type *t, bool swap): compare xmm0 with b (or b with xmm0)
;   rbx = b, r12 = t, r13d = f32, r14d = swap
ucomi_with:
    GENTER 0
    mov rbx, rdi
    mov r12, rsi
    movzx r14d, dl
    xor r13d, r13d
    cmp rsi, [rel t_f32]
    sete r13b
    test r14d, r14d
    jne .swapped
    cmp dword [rbx + VL.k], L_XREG
    jne .load
    E x_ucomi, 0, [rbx + VL.reg], r13d
    jmp .done
.load:
    mov edi, 1
    mov rsi, rbx
    mov rdx, r12
    call load_flt
    E x_ucomi, 0, 1, r13d
    jmp .done
.swapped:
    mov edi, 1
    mov rsi, rbx
    mov rdx, r12
    call load_flt
    E x_ucomi, 1, 0, r13d
.done:
    GLEAVE

; static int scalar_cmp_flags(CExpr *e): compare two scalars: the flags are set, and
; the condition that means "true" is returned. For floats, == and != also need the
; parity flag (see the callers).
;   rbx = e, r12 = ot (the operands' type), [a_], [b_] = locations
%define a_ rsp+LOC
%define b_ rsp+LOC+32
%define m_ rsp+LOC+64
scalar_cmp_flags:
    GENTER 96
    mov rbx, rdi
    mov rax, [rbx + CExpr.a]
    mov r12, [rax + CExpr.type]
    mov rdi, r12
    call type_is_float
    test al, al
    jne .general
    mov rdi, [rbx + CExpr.a]
    lea rsi, [a_]
    call simple_loc
    test eax, eax
    je .general
    cmp dword [a_ + VL.k], L_REG
    jne .general
    mov rdi, [rbx + CExpr.b]
    lea rsi, [b_]
    call simple_loc
    test eax, eax
    je .general
    mov rdi, r12
    call size_of
    cmp eax, 8
    jne .general
    mov rax, [rbx + CExpr.b]
    mov rdi, [rax + CExpr.type]
    call size_of
    cmp eax, 8
    jne .general
    ; a variable in a register against a simple operand
    cmp dword [b_ + VL.k], L_IMM
    jne .reg_reg
    mov rdi, [b_ + VL.imm]
    call fits32
    test eax, eax
    je .reg_reg
    ALURI ALU_CMP, [a_ + VL.reg], [b_ + VL.imm]
    jmp .cc
.reg_reg:
    cmp dword [b_ + VL.k], L_REG
    jne .reg_mem
    E x_alu_rr, ALU_CMP, [a_ + VL.reg], [b_ + VL.reg]
    jmp .cc
.reg_mem:
    lea rdi, [b_]
    call is_mem
    test eax, eax
    je .reg_load
    lea rdi, [m_]
    lea rsi, [b_]
    mov edx, G_R11
    call lmem
    XALURM_P ALU_CMP, [a_ + VL.reg], m_
    jmp .cc
.reg_load:
    mov rax, [rbx + CExpr.b]
    mov edi, G_RCX
    lea rsi, [b_]
    mov rdx, [rax + CExpr.type]
    call load_int
    E x_alu_rr, ALU_CMP, [a_ + VL.reg], G_RCX
    jmp .cc
.general:
    mov rdi, [rbx + CExpr.a]
    mov rsi, [rbx + CExpr.b]
    lea rdx, [b_]
    call two_operands
    mov rdi, r12
    call type_is_float
    test al, al
    je .ints
    mov eax, [rbx + CExpr.op]
    lea rdi, [b_]
    mov rsi, r12
    cmp eax, OP_LT
    je .lt
    cmp eax, OP_LE
    je .le
    cmp eax, OP_GT
    je .gt
    cmp eax, OP_GE
    je .ge
    xor edx, edx
    call ucomi_with
    mov eax, CC_NE
    mov ecx, CC_E
    cmp dword [rbx + CExpr.op], OP_EQ
    cmove eax, ecx
    jmp .out
.lt:
    mov edx, 1
    call ucomi_with
    mov eax, CC_A
    jmp .out
.le:
    mov edx, 1
    call ucomi_with
    mov eax, CC_AE
    jmp .out
.gt:
    xor edx, edx
    call ucomi_with
    mov eax, CC_A
    jmp .out
.ge:
    xor edx, edx
    call ucomi_with
    mov eax, CC_AE
    jmp .out
.ints:
    mov rax, [rbx + CExpr.b]
    mov edi, ALU_CMP
    lea rsi, [b_]
    mov rdx, [rax + CExpr.type]
    call alu_with
.cc:
    mov rdi, r12
    call type_is_signed
    movzx esi, al
    cmp dword [r12 + Type.kind], TY_ENUM
    jne .sign
    mov esi, 1
.sign:
    mov edi, [rbx + CExpr.op]
    call cc_for
.out:
    GLEAVE

; static void cmp_x(CExpr *e): a comparison, the result (0 / 1) in rax
;   rbx = e, r12 = ot, [c_] = VL c[2], [q_] = Post, [a_] = Args
%define q_ rsp+LOC
%define a_ rsp+LOC+16
%define ops_ rsp+LOC+32
%define c_ rsp+LOC+48
%define m_ rsp+LOC+112
cmp_x:
    GENTER 144
    mov rbx, rdi
    mov rax, [rbx + CExpr.a]
    mov r12, [rax + CExpr.type]
    mov rdi, r12
    call is_scalar
    test eax, eax
    je .general
    mov rdi, rbx
    call scalar_cmp_flags
    mov r13d, eax
    mov rdi, r12
    call type_is_float
    test al, al
    je .setcc
    mov eax, [rbx + CExpr.op]
    cmp eax, OP_EQ
    je .float_eq
    cmp eax, OP_NE
    jne .setcc
    ; equal only when ordered
    E x_setcc, r13d, G_RAX
    E x_setcc, CC_P, G_RCX
    E x_alu_rr, ALU_OR, G_RAX, G_RCX
    jmp .done
.float_eq:
    E x_setcc, r13d, G_RAX
    E x_setcc, CC_NP, G_RCX
    E x_alu_rr, ALU_AND, G_RAX, G_RCX
    jmp .done
.setcc:
    E x_setcc, r13d, G_RAX
    jmp .done
.general:
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    mov rax, [rbx + CExpr.a]
    mov [ops_], rax
    mov rax, [rbx + CExpr.b]
    mov [ops_ + 8], rax
    lea rdi, [ops_]
    mov esi, 2
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    cmp r12, [rel t_string]
    jne .generic
    mov eax, [rbx + CExpr.op]
    cmp eax, OP_EQ
    je .str_eq
    cmp eax, OP_NE
    jne .generic
.str_eq:
    lea rdi, [a_]
    lea rsi, [c_]
    call arg_word
    lea rdi, [a_]
    lea rsi, [c_ + VL_size]
    call arg_word
    CALL_RT "csn_str_eq", a_, [rel t_bool]
    jmp .ne_flip
.generic:
    mov rdi, r12
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
    lea rdi, [m_]
    lea rsi, [c_]
    mov rdx, r12
    call in_mem
    lea rdi, [a_]
    lea rsi, [m_]
    call arg_ptr
    lea rdi, [m_]
    lea rsi, [c_ + VL_size]
    mov rdx, r12
    call in_mem
    lea rdi, [a_]
    lea rsi, [m_]
    call arg_ptr
    mov eax, [rbx + CExpr.op]
    cmp eax, OP_EQ
    je .g_eq
    cmp eax, OP_NE
    je .g_eq
    CALL_RT "csn_g_cmp", a_, [rel t_i32]
    ALURI ALU_CMP, G_RAX, 0
    mov edi, [rbx + CExpr.op]
    mov esi, 1
    call cc_for
    E x_setcc, eax, G_RAX
    jmp .post
.g_eq:
    CALL_RT "csn_g_eq", a_, [rel t_bool]
.ne_flip:
    cmp dword [rbx + CExpr.op], OP_NE
    jne .post
    ALURI ALU_XOR, G_RAX, 1
.post:
    lea rdi, [q_]
    mov rsi, [rel t_bool]
    call run_post
.done:
    GLEAVE

; static int log2_exact(int64_t v): k when v = 2^k (v > 1), else -1
log2_exact:
    mov eax, -1
    cmp rdi, 1
    jle .done
    lea rcx, [rdi - 1]
    test rdi, rcx
    jne .done
    bsf rax, rdi
.done:
    ret

; static void cond_jump(CExpr *e, bool when, int label): jump to label when e is
; `when`; fall through otherwise
;   rbx = e, r12d = when, r13d = label, r14d = a label / mark / cc
cond_jump:
    GENTER 0
    mov rbx, rdi
    movzx r12d, sil
    mov r13d, edx
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_BOOL
    je .bool
    cmp eax, CE_NOT
    je .not
    cmp eax, CE_AND
    je .andor
    cmp eax, CE_OR
    je .andor
    cmp eax, CE_CMP
    je .cmp
    jmp .value
.bool:
    xor eax, eax
    cmp qword [rbx + CExpr.ival], 0
    setne al
    cmp eax, r12d
    jne .done
    E x_jmp, r13d
    jmp .done
.not:
    mov rdi, [rbx + CExpr.a]
    mov esi, r12d
    xor esi, 1
    mov edx, r13d
    call cond_jump
    jmp .done
.andor:
    xor eax, eax
    cmp dword [rbx + CExpr.kind], CE_AND
    sete al
    cmp eax, r12d
    je .both
    ; and/false, or/true: either side decides
    mov rdi, [rbx + CExpr.a]
    mov esi, r12d
    mov edx, r13d
    call cond_jump
    mov rdi, [rbx + CExpr.b]
    mov esi, r12d
    mov edx, r13d
    call cond_jump
    jmp .done
.both:
    NEWLABEL
    mov r14d, eax
    mov rdi, [rbx + CExpr.a]
    mov esi, r12d
    xor esi, 1
    mov edx, r14d
    call cond_jump
    mov rdi, [rbx + CExpr.b]
    mov esi, r12d
    mov edx, r13d
    call cond_jump
    BIND r14d
    jmp .done
.cmp:
    ; x % 2^k == 0 (or !=): a mask and a test
    mov eax, [rbx + CExpr.op]
    cmp eax, OP_EQ
    je .mod_pattern
    cmp eax, OP_NE
    jne .scalar
.mod_pattern:
    mov rax, [rbx + CExpr.b]
    cmp dword [rax + CExpr.kind], CE_INT
    jne .scalar
    cmp qword [rax + CExpr.ival], 0
    jne .scalar
    mov rax, [rbx + CExpr.a]
    cmp dword [rax + CExpr.kind], CE_BINOP
    jne .scalar
    cmp dword [rax + CExpr.op], OP_MOD
    jne .scalar
    mov rcx, [rax + CExpr.b]
    cmp dword [rcx + CExpr.kind], CE_INT
    jne .scalar
    mov rdi, [rcx + CExpr.ival]
    call log2_exact
    test eax, eax
    jle .scalar
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call type_is_int
    test al, al
    je .scalar
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.a]
    call ev
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.b]
    mov r14, [rax + CExpr.ival]
    dec r14                           ; mask
    mov rdi, r14
    call fits32
    test eax, eax
    je .mask_wide
    ALURI ALU_AND, G_RAX, r14
    jmp .masked
.mask_wide:
    MOVRI G_RCX, r14
    E x_alu_rr, ALU_AND, G_RAX, G_RCX
.masked:
    xor eax, eax
    cmp dword [rbx + CExpr.op], OP_EQ
    sete al
    mov esi, CC_NE
    mov ecx, CC_E
    cmp eax, r12d                     ; jump if zero: (op == EQ) == when
    cmove esi, ecx
    E x_jcc, esi, r13d
    jmp .done
.scalar:
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call is_scalar
    test eax, eax
    je .value
    mov r14d, [rel fdepth]
    mov rdi, rbx
    call scalar_cmp_flags
    mov [rel fdepth], r14d
    mov r14d, eax                     ; cc
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call type_is_float
    test al, al
    je .jcc
    mov eax, [rbx + CExpr.op]
    cmp eax, OP_EQ
    je .float_eq
    cmp eax, OP_NE
    jne .jcc
.float_eq:
    xor eax, eax
    cmp dword [rbx + CExpr.op], OP_EQ
    sete al
    cmp eax, r12d
    jne .jump_if_unequal
    NEWLABEL
    mov r14d, eax
    E x_jcc, CC_P, r14d
    E x_jcc, CC_E, r13d
    BIND r14d
    jmp .done
.jump_if_unequal:
    E x_jcc, CC_P, r13d
    E x_jcc, CC_NE, r13d
    jmp .done
.jcc:
    mov edi, r14d
    test r12d, r12d
    jne .jcc_emit
    xor edi, 1                        ; cc_not
.jcc_emit:
    E x_jcc, edi, r13d
    jmp .done
.value:
    mov rdi, rbx
    call ev
    E x_test_rr, G_RAX, G_RAX
    mov edi, CC_E
    mov eax, CC_NE
    test r12d, r12d
    cmovne edi, eax
    E x_jcc, edi, r13d
.done:
    GLEAVE

; ======================================================================== arithmetic

; magic_signed(int64_t d): the multiplier (rax) and shift (edx) that divide a signed
; 64-bit number by d (d >= 2), from Hacker's Delight (magic numbers for signed
; division). All arithmetic is unsigned 64-bit.
;   r8 = ad, r9 = anc, r10 = q1, r11 = r1, rsi = q2, rdi = r2, ecx = p
magic_signed:
    push rbx
    mov r8, rdi                       ; ad = d
    mov rax, rdi
    shr rax, 63
    mov rbx, 0x8000000000000000
    add rax, rbx                      ; t = 2^63 + (d >> 63)
    mov rcx, rax
    xor edx, edx
    div r8                            ; rdx = t % ad
    mov r9, rcx
    dec r9
    sub r9, rdx                       ; anc = t - 1 - t % ad
    mov ecx, 63                       ; p
    mov rax, rbx
    xor edx, edx
    div r9
    mov r10, rax                      ; q1 = 2^63 / anc
    mov r11, rdx                      ; r1 = 2^63 - q1 * anc
    mov rax, rbx
    xor edx, edx
    div r8
    mov rsi, rax                      ; q2 = 2^63 / ad
    mov rdi, rdx                      ; r2 = 2^63 - q2 * ad
.step:
    inc ecx
    add r10, r10
    add r11, r11
    cmp r11, r9
    jb .r1_ok
    inc r10
    sub r11, r9
.r1_ok:
    add rsi, rsi
    add rdi, rdi
    cmp rdi, r8
    jb .r2_ok
    inc rsi
    sub rdi, r8
.r2_ok:
    mov rax, r8
    sub rax, rdi                      ; delta = ad - r2
    cmp r10, rax
    jb .step
    jne .done
    test r11, r11
    je .step
.done:
    lea rax, [rsi + 1]                ; M = q2 + 1
    lea edx, [rcx - 64]               ; sh = p - 64
    pop rbx
    ret

; static void binop_x(CExpr *e): an arithmetic operation, the result in rax / xmm0
;   rbx = e, r12 = t, r13 = tl(t), r14d = loc, r15 = b.imm; the frame:
%define b_ rsp+LOC              ; VL: the second operand
%define sg_ rsp+LOC+32          ; int: signed
%define wide_ rsp+LOC+36        ; int: 8 bytes
%define cb_ rsp+LOC+40          ; int: b is an immediate
%define c__ rsp+LOC+44          ; int: checked
%define k_ rsp+LOC+48           ; int
%define done_ rsp+LOC+52        ; int: a label
%define M_ rsp+LOC+56           ; int64
%define sh_ rsp+LOC+64          ; int
%define bt_ rsp+LOC+72          ; Type *: e->b->type
binop_x:
    GENTER 80
    mov rbx, rdi
    mov r12, [rbx + CExpr.type]
    LOCID rbx + CExpr.loc
    mov r14d, eax
    mov eax, [rbx + CExpr.op]
    xor ecx, ecx                      ; commutes: + * & | ^
    cmp eax, OP_ADD
    je .commutes
    cmp eax, OP_MUL
    je .commutes
    cmp eax, OP_BAND
    je .commutes
    cmp eax, OP_BOR
    je .commutes
    cmp eax, OP_BXOR
    jne .operands
.commutes:
    mov ecx, 1
.operands:
    mov rdi, [rbx + CExpr.a]
    mov rsi, [rbx + CExpr.b]
    lea rdx, [b_]
    call two_operands_c
    mov rdi, r12
    call type_is_float
    test al, al
    je .whole
    mov eax, [rbx + CExpr.op]
    mov edi, 0x58
    cmp eax, OP_ADD
    je .fop
    mov edi, 0x5C
    cmp eax, OP_SUB
    je .fop
    mov edi, 0x59
    cmp eax, OP_MUL
    je .fop
    mov edi, 0x5E
    cmp eax, OP_DIV
    je .fop
    ; % on floats: fmod (on doubles)
    mov edi, 1
    lea rsi, [b_]
    mov rdx, r12
    call load_flt
    cmp r12, [rel t_f32]
    jne .fmod
    E x_cvtf2f, 0, 0, 0
    E x_cvtf2f, 1, 1, 0
.fmod:
    XCALL_RT "csn_m_fmod"
    cmp r12, [rel t_f32]
    jne .out
    E x_cvtf2f, 0, 0, 1
    jmp .out
.fop:
    lea rsi, [b_]
    mov rdx, r12
    call fop_with
    jmp .out
.whole:
    mov rdi, r12
    call tl
    mov r13, rax
    mov rdi, r12
    call type_is_signed
    movzx eax, al
    mov [sg_], eax
    xor eax, eax
    cmp dword [r13 + TL.size], 8
    sete al
    mov [wide_], eax
    mov rax, [rbx + CExpr.b]
    mov rax, [rax + CExpr.type]
    mov [bt_], rax
    xor eax, eax
    cmp dword [b_ + VL.k], L_IMM
    sete al
    mov [cb_], eax
    mov r15, [b_ + VL.imm]
    mov eax, [rbx + CExpr.op]
    cmp eax, OP_ADD
    je .addsubmul
    cmp eax, OP_SUB
    je .addsubmul
    cmp eax, OP_MUL
    je .addsubmul
    cmp eax, OP_DIV
    je .divmod
    cmp eax, OP_MOD
    je .divmod
    cmp eax, OP_SHL
    je .shift
    cmp eax, OP_SHR
    je .shift
    mov edi, ALU_AND
    cmp eax, OP_BAND
    je .bitwise
    mov edi, ALU_OR
    cmp eax, OP_BOR
    je .bitwise
    mov edi, ALU_XOR
.bitwise:
    lea rsi, [b_]
    mov rdx, [bt_]
    call alu_with
    jmp .out

.addsubmul:
    mov rdi, rbx
    call chk
    test eax, eax
    je .c_set
    xor eax, eax
    cmp byte [rbx + CExpr.wrapping], 0
    sete al
.c_set:
    mov [c__], eax
    cmp dword [rbx + CExpr.op], OP_MUL
    jne .addsub
    cmp dword [c__], 0
    je .mul
    cmp dword [wide_], 0
    je .mul
    cmp dword [sg_], 0
    jne .mul
    ; unsigned 64-bit, checked: mul sets the overflow flag
    mov edi, G_RCX
    lea rsi, [b_]
    mov rdx, [bt_]
    call load_int
    E x_unary, 4, G_RCX
    call .overflow_stub
    E x_jcc, CC_O, eax
    jmp .out
.mul:
    mov dword [k_], -1
    cmp dword [cb_], 0
    je .mul_k
    mov rdi, r15
    call log2_exact
    mov [k_], eax
.mul_k:
    cmp dword [c__], 0
    jne .mul_imm
    cmp dword [k_], 0
    jle .mul_lea
    E x_shift_ri, 4, G_RAX, [k_]
    jmp .mul_done
.mul_lea:
    cmp dword [cb_], 0
    je .mul_imm
    cmp r15, 3
    je .mul_lea_ok
    cmp r15, 5
    je .mul_lea_ok
    cmp r15, 9
    jne .mul_imm
.mul_lea_ok:                          ; x * 3, 5, 9: lea rax, [rax + rax * (n - 1)]
    sub rsp, 32
    mov rdi, rsp
    mov esi, G_RAX
    mov edx, G_RAX
    lea ecx, [r15 - 1]
    xor r8d, r8d
    call mbi
    mov r11, rsp
    mov edi, G_RAX
    lea rax, [rel x_lea]
    call callm
    add rsp, 32
    jmp .mul_done
.mul_imm:
    cmp dword [cb_], 0
    je .mul_reg
    mov rdi, r15
    call fits32
    test eax, eax
    je .mul_reg
    E x_imul_rri, G_RAX, G_RAX, r15d
    jmp .mul_done
.mul_reg:
    cmp dword [b_ + VL.k], L_REG
    jne .mul_load
    E x_imul_rr, G_RAX, [b_ + VL.reg]
    jmp .mul_done
.mul_load:
    mov edi, G_RCX
    lea rsi, [b_]
    mov rdx, [bt_]
    call load_int
    E x_imul_rr, G_RAX, G_RCX
    jmp .mul_done
.addsub:
    mov edi, ALU_ADD
    cmp dword [rbx + CExpr.op], OP_ADD
    je .addsub_op
    mov edi, ALU_SUB
.addsub_op:
    lea rsi, [b_]
    mov rdx, [bt_]
    call alu_with
.mul_done:
    cmp dword [c__], 0
    je .norm
    cmp dword [wide_], 0
    je .narrow_check
    mov edi, CC_B
    cmp dword [sg_], 0
    je .wide_cc
    mov edi, CC_O
.wide_cc:
    mov [k_], edi
    call .overflow_stub
    E x_jcc, [k_], eax
    jmp .out
.narrow_check:                        ; the result must survive cutting to its width
    E x_mov_rr, G_RDX, G_RAX
    E x_ext, G_RDX, [r13 + TL.size], [sg_]
    E x_alu_rr, ALU_CMP, G_RDX, G_RAX
    call .overflow_stub
    E x_jcc, CC_NE, eax
    jmp .out

.divmod:
    mov dword [k_], -1
    cmp dword [cb_], 0
    je .div_k
    mov rdi, r15
    call log2_exact
    mov [k_], eax
    cmp r15, 1
    jne .div_k
    ; by 1
    cmp dword [rbx + CExpr.op], OP_MOD
    jne .out
    MOVRI G_RAX, 0
    jmp .out
.div_k:
    cmp dword [k_], 0
    jle .div_magic
    cmp dword [wide_], 0
    jne .div_pow2
    cmp dword [sg_], 0
    jne .div_magic
.div_pow2:
    ; by a power of two: shifts and masks (rounding toward zero for signed numbers)
    cmp dword [sg_], 0
    jne .div_pow2_signed
    cmp dword [rbx + CExpr.op], OP_DIV
    jne .mod_pow2_unsigned
    E x_shift_ri, 5, G_RAX, [k_]
    jmp .out
.mod_pow2_unsigned:
    call .mask_rax
    jmp .out
.div_pow2_signed:
    E x_mov_rr, G_RDX, G_RAX
    E x_shift_ri, 7, G_RDX, 63
    mov eax, 64
    sub eax, [k_]
    E x_shift_ri, 5, G_RDX, eax
    E x_alu_rr, ALU_ADD, G_RAX, G_RDX
    cmp dword [rbx + CExpr.op], OP_DIV
    jne .mod_pow2_signed
    E x_shift_ri, 7, G_RAX, [k_]
    jmp .out
.mod_pow2_signed:
    call .mask_rax
    E x_alu_rr, ALU_SUB, G_RAX, G_RDX
    jmp .out
.div_magic:
    cmp dword [cb_], 0
    je .div_general
    cmp r15, 3
    jl .div_general
    cmp dword [sg_], 0
    jne .magic
    cmp dword [r13 + TL.size], 4
    jg .div_general
.magic:
    ; by another constant: multiply by its reciprocal (the value is a signed 64-bit
    ; number here)
    mov rdi, r15
    call magic_signed
    mov [M_], rax
    mov [sh_], edx
    E x_mov_rr, G_RCX, G_RAX
    MOVRI G_RDX, [M_]
    E x_unary, 5, G_RDX               ; rdx:rax = n * M
    cmp qword [M_], 0
    jge .magic_shift
    E x_alu_rr, ALU_ADD, G_RDX, G_RCX
.magic_shift:
    cmp dword [sh_], 0
    je .magic_round
    E x_shift_ri, 7, G_RDX, [sh_]
.magic_round:
    E x_mov_rr, G_RAX, G_RDX
    E x_shift_ri, 5, G_RAX, 63
    E x_alu_rr, ALU_ADD, G_RDX, G_RAX ; the quotient, rounded toward zero
    cmp dword [rbx + CExpr.op], OP_DIV
    jne .magic_mod
    E x_mov_rr, G_RAX, G_RDX
    jmp .norm
.magic_mod:
    mov rdi, r15
    call fits32
    test eax, eax
    je .magic_mod_wide
    E x_imul_rri, G_RDX, G_RDX, r15d
    jmp .magic_sub
.magic_mod_wide:
    MOVRI G_RAX, r15
    E x_imul_rr, G_RDX, G_RAX
.magic_sub:
    E x_mov_rr, G_RAX, G_RCX
    E x_alu_rr, ALU_SUB, G_RAX, G_RDX
    jmp .norm
.div_general:
    mov rdi, rbx
    call chk
    mov [c__], eax
    NEWLABEL
    mov [done_], eax
    mov edi, G_RCX
    lea rsi, [b_]
    mov rdx, [bt_]
    call load_int
    cmp dword [c__], 0
    je .div_minus1
    cmp dword [cb_], 0
    je .div_zero_test
    test r15, r15
    jne .div_minus1
.div_zero_test:
    E x_test_rr, G_RCX, G_RCX
    mov edi, ST_DIV
    mov esi, r14d
    xor edx, edx
    xor ecx, ecx
    call stub
    E x_jcc, CC_E, eax
.div_minus1:
    cmp dword [c__], 0
    je .divide
    cmp dword [sg_], 0
    je .divide
    cmp dword [cb_], 0
    je .minus1_test
    cmp r15, -1
    jne .divide
.minus1_test:
    NEWLABEL
    mov [k_], eax                     ; ok
    ALURI ALU_CMP, G_RCX, -1
    E x_jcc, CC_NE, [k_]
    cmp dword [rbx + CExpr.op], OP_MOD
    jne .minus1_div
    MOVRI G_RAX, 0
    E x_jmp, [done_]
    jmp .minus1_ok
.minus1_div:
    mov rsi, 0x8000000000000000
    cmp dword [wide_], 0
    jne .minus1_min
    mov ecx, [r13 + TL.size]
    shl ecx, 3
    dec ecx
    mov rsi, -1
    shl rsi, cl
.minus1_min:
    MOVRI G_RDX, rsi
    E x_alu_rr, ALU_CMP, G_RAX, G_RDX
    call .overflow_stub
    E x_jcc, CC_E, eax
.minus1_ok:
    BIND [k_]
.divide:
    cmp dword [sg_], 0
    je .unsigned_div
    call x_cqo
    E x_unary, 7, G_RCX
    jmp .divided
.unsigned_div:
    MOVRI G_RDX, 0
    E x_unary, 6, G_RCX
.divided:
    cmp dword [rbx + CExpr.op], OP_MOD
    jne .div_norm
    E x_mov_rr, G_RAX, G_RDX
.div_norm:
    mov edi, G_RAX
    mov rsi, r12
    call norm
    BIND [done_]
    jmp .out

.shift:
    cmp dword [cb_], 0
    je .shift_cl
    test r15, r15
    js .shift_cl
    mov eax, [r13 + TL.size]
    shl eax, 3
    cmp r15, rax
    jge .shift_cl
    test r15, r15
    je .norm
    call .shift_ext
    E x_shift_ri, eax, G_RAX, r15d
    jmp .norm
.shift_cl:
    mov edi, G_RCX
    lea rsi, [b_]
    mov rdx, [bt_]
    call load_int
    mov rdi, rbx
    call chk
    test eax, eax
    je .shift_do
    mov edx, [r13 + TL.size]
    shl edx, 3
    ALURI ALU_CMP, G_RCX, rdx
    mov edi, ST_SHIFT
    mov esi, r14d
    xor edx, edx
    xor ecx, ecx
    call stub
    E x_jcc, CC_AE, eax
.shift_do:
    call .shift_ext
    E x_shift_cl, eax, G_RAX
.norm:
    mov edi, G_RAX
    mov rsi, r12
    call norm
.out:
    GLEAVE
; inner helpers of binop_x (on its frame, 8 bytes further up)
; .overflow_stub: eax = stub(ST_OVERFLOW, loc, 0, 0)
.overflow_stub:
    mov edi, ST_OVERFLOW
    mov esi, r14d
    xor edx, edx
    xor ecx, ecx
    jmp stub
; .shift_ext: eax = 4 (shl), 7 (sar) or 5 (shr)
.shift_ext:
    mov eax, 4
    cmp dword [rbx + CExpr.op], OP_SHL
    je .ext_done
    mov eax, 5
    cmp dword [rsp + 8 + LOC + 32], 0
    je .ext_done
    mov eax, 7
.ext_done:
    ret
; .mask_rax: rax &= (1 << k) - 1
.mask_rax:
    sub rsp, 8
    mov ecx, [rsp + 16 + LOC + 48]
    mov edx, 1
    shl rdx, cl
    dec rdx
    cmp ecx, 32
    jge .mask_wide
    ALURI ALU_AND, G_RAX, rdx
    add rsp, 8
    ret
.mask_wide:
    MOVRI G_RCX, rdx
    E x_alu_rr, ALU_AND, G_RAX, G_RCX
    add rsp, 8
    ret

; static void unop_x(CExpr *e): - and ~
;   rbx = e, r12 = t, r13d = loc
unop_x:
    GENTER 0
    mov rbx, rdi
    mov r12, [rbx + CExpr.type]
    mov rdi, [rbx + CExpr.a]
    call ev
    mov rdi, r12
    call type_is_float
    test al, al
    je .whole
    ; a float: flip the sign bit
    mov edi, 0x80000000
    mov rax, 0x8000000000000000
    cmp r12, [rel t_f32]
    cmovne rdi, rax
    mov esi, 16
    call const_label
    sub rsp, 32
    mov rdi, rsp
    mov esi, eax
    xor edx, edx
    call mabs
    mov r11, rsp
    mov edi, 1
    xor esi, esi
    lea rax, [rel x_movf_rm]
    call callm
    add rsp, 32
    E x_xorp, 0, 1
    jmp .done
.whole:
    cmp dword [rbx + CExpr.op], OP_BITNOT
    jne .neg
    E x_unary, 2, G_RAX
    jmp .norm
.neg:
    mov rdi, rbx
    call chk
    test eax, eax
    je .negate
    mov rdi, r12
    call type_is_int
    test al, al
    je .negate
    LOCID rbx + CExpr.loc
    mov r13d, eax
    mov rdi, r12
    call size_of
    cmp eax, 8
    jne .narrow
    E x_unary, 3, G_RAX
    mov edi, ST_OVERFLOW
    mov esi, r13d
    xor edx, edx
    xor ecx, ecx
    call stub
    E x_jcc, CC_O, eax
    jmp .done
.narrow:
    lea ecx, [rax*8 - 1]
    mov rdx, -1
    shl rdx, cl
    ALURI ALU_CMP, G_RAX, rdx
    mov edi, ST_OVERFLOW
    mov esi, r13d
    xor edx, edx
    xor ecx, ecx
    call stub
    E x_jcc, CC_E, eax
.negate:
    E x_unary, 3, G_RAX
.norm:
    mov edi, G_RAX
    mov rsi, r12
    call norm
.done:
    GLEAVE

; ======================================================================== making values

; static void ev_field(CExpr *e, VL dst): a part of a value being built. One kept in
; memory that can leave early is built in a temporary of its own, then moved in, so
; that it is not released twice (by its own scope and by the value being built).
;   rbx = e, r12 = dst, [t_] = the temporary
%define t_ rsp+LOC
ev_field:
    GENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov rdi, [rbx + CExpr.type]
    call vc_of
    cmp eax, VC_AGG
    jne .direct
    mov rdi, rbx
    call has_block
    test eax, eax
    je .direct
    lea rdi, [t_]
    mov rsi, rbx
    call ev_tmp
    mov rdi, r12
    lea rsi, [t_]
    mov rdx, [rbx + CExpr.type]
    call copy_loc
    jmp .done
.direct:
    mov rdi, rbx
    mov rsi, r12
    call ev_to
.done:
    GLEAVE

; static void tuple_x(CExpr *e, VL *dst): a tuple or struct value, field by field
;   rbx = e, r12 = dst, r13 = tl(type), r14d = i, r15d = the frame depth mark, [p_]
%define p_ rsp+LOC
tuple_x:
    GENTER 32
    mov rbx, rdi
    mov r12, rsi
    mov rdi, [rbx + CExpr.type]
    call tl
    mov r13, rax
    mov rdi, r12
    mov esi, [r13 + TL.size]
    call zero_bytes
    xor edi, edi
    call push_sc
    mov rdi, r12
    mov rsi, [rbx + CExpr.type]
    call sc_add
    xor r14d, r14d
.field:
    cmp r14d, [rbx + CExpr.nargs]
    jge .done
    mov r15d, [rel fdepth]
    mov rax, [r13 + TL.foff]
    lea rdi, [p_]
    mov rsi, r12
    mov edx, [rax + r14*4]
    call lplus
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r14*8]
    lea rsi, [p_]
    call ev_field
    mov [rel fdepth], r15d
    inc r14d
    jmp .field
.done:
    xor edi, edi
    call pop_sc
    GLEAVE

; static void list_x(CExpr *e): a list literal
;   rbx = e, r12 = the element type, r13d = its size, r14d = i, r15d = the mark,
;   [l_] = the list's slot, [v_], [el_]
%define l_ rsp+LOC
%define v_ rsp+LOC+32
%define el_ rsp+LOC+64
%define a_ rsp+LOC+96
list_x:
    GENTER 112
    mov rbx, rdi
    mov rax, [rbx + CExpr.type]
    mov r12, [rax + Type.elem]
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    mov rdi, r12
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
    lea rdi, [a_]
    movsxd rsi, dword [rbx + CExpr.nargs]
    call arg_imm
    CALL_RT "csn_list_new", a_, 0
    lea rdi, [l_]
    call tmp8
    XSTORE_B G_RBP, [l_ + VL.off], G_RAX, 8
    xor edi, edi
    call push_sc
    lea rdi, [l_]
    mov rsi, [rbx + CExpr.type]
    call sc_add
    mov rdi, r12
    call size_of
    mov r13d, eax
    xor r14d, r14d
.elem:
    cmp r14d, [rbx + CExpr.nargs]
    jge .done
    mov r15d, [rel fdepth]
    mov rdi, r12
    call vc_of
    cmp eax, VC_AGG
    jne .scalar
    lea rdi, [v_]
    mov rax, [rbx + CExpr.args]
    mov rsi, [rax + r14*8]
    call ev_tmp
    XLOAD_B G_RAX, G_RBP, [l_ + VL.off], 8, 0
    XLOAD_B G_RAX, G_RAX, 24, 8, 0
    lea rdi, [el_]
    call tmp8
    mov eax, r14d
    imul eax, r13d
    XLEA_B G_RAX, G_RAX, eax
    XSTORE_B G_RBP, [el_ + VL.off], G_RAX, 8
    mov eax, [el_ + VL.off]
    LIND rsp + LOC + 64, eax, 0
    lea rdi, [el_]
    lea rsi, [v_]
    mov rdx, r12
    call copy_loc
    jmp .count
.scalar:
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r14*8]
    call ev
    XLOAD_B G_R10, G_RBP, [l_ + VL.off], 8, 0
    XLOAD_B G_R10, G_R10, 24, 8, 0
    mov rdi, r12
    call vc_of
    mov ecx, r14d
    imul ecx, r13d
    cmp eax, VC_INT
    jne .flt
    XSTORE_B G_R10, ecx, G_RAX, r13d
    jmp .count
.flt:
    xor edx, edx
    cmp eax, VC_F32
    sete dl
    XMOVFMR_B G_R10, ecx, 0, edx
.count:
    XLOAD_B G_RAX, G_RBP, [l_ + VL.off], 8, 0
    lea eax, [r14 + 1]
    XMOVMI_B G_RAX, 8, eax, 8
    mov [rel fdepth], r15d
    inc r14d
    jmp .elem
.done:
    xor edi, edi
    call pop_sc
    XLOAD_B G_RAX, G_RBP, [l_ + VL.off], 8, 0
    GLEAVE

; static void map_x(CExpr *e): a map or set literal
;   rbx = e, r12 = its type, r14d = i, r15d = the mark, [m_] = the map's slot
%define m_ rsp+LOC
%define k_ rsp+LOC+32
%define v_ rsp+LOC+64
%define a_ rsp+LOC+96
map_x:
    GENTER 112
    mov rbx, rdi
    mov r12, [rbx + CExpr.type]
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    CALL_RT "csn_map_new", a_, 0
    lea rdi, [m_]
    call tmp8
    XSTORE_B G_RBP, [m_ + VL.off], G_RAX, 8
    xor edi, edi
    call push_sc
    lea rdi, [m_]
    mov rsi, r12
    call sc_add
    xor r14d, r14d
    cmp dword [rbx + CExpr.kind], CE_SET
    jne .pair
.elem:
    cmp r14d, [rbx + CExpr.nargs]
    jge .done
    mov r15d, [rel fdepth]
    mov rax, [rbx + CExpr.args]
    lea rdi, [m_]
    mov rsi, r12
    mov rdx, [rax + r14*8]
    xor ecx, ecx
    call map_put_x
    mov [rel fdepth], r15d
    inc r14d
    jmp .elem
.pair:
    lea eax, [r14 + 1]
    cmp eax, [rbx + CExpr.nargs]
    jge .done
    mov r15d, [rel fdepth]
    mov rax, [rbx + CExpr.args]
    lea rdi, [k_]
    mov rsi, [rax + r14*8]
    call ev_tmp
    xor edi, edi                      ; the key is released if the value leaves early
    call push_sc
    lea rdi, [k_]
    mov rsi, [r12 + Type.elem]
    call sc_add
    mov rax, [rbx + CExpr.args]
    lea rdi, [v_]
    mov rsi, [rax + r14*8 + 8]
    call ev_tmp
    xor edi, edi
    call pop_sc
    lea rdi, [m_]
    mov rsi, r12
    lea rdx, [k_]
    lea rcx, [v_]
    call map_put_slot
    mov [rel fdepth], r15d
    add r14d, 2
    jmp .pair
.done:
    xor edi, edi
    call pop_sc
    XLOAD_B G_RAX, G_RBP, [m_ + VL.off], 8, 0
    GLEAVE

; static VL new_block(int size): a new counted block: alloc0(size); rc = 1; its
; pointer stays in rax and goes to a fresh slot
;   rdi = out, esi = size.   rbx = out
%define a_ rsp+LOC
new_block:
    GENTER 16
    mov rbx, rdi
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [a_]
    movsxd rsi, esi
    call arg_imm
    CALL_RT "csn_alloc0", a_, 0
    XMOVMI_B G_RAX, 0, 1, 8
    mov rdi, rbx
    call tmp8
    XSTORE_B G_RBP, [rbx + VL.off], G_RAX, 8
    mov rax, rbx
    GLEAVE

; static void enum_x(CExpr *e): an enum value (a number, a constant block, or a new block)
;   rbx = e, r12 = its type, r13 = tl(type), r14d = i, r15d = the mark, [r_], [p_]
%define r_ rsp+LOC
%define p_ rsp+LOC+32
enum_x:
    GENTER 64
    mov rbx, rdi
    mov r12, [rbx + CExpr.type]
    mov rdi, r12
    call type_is_boxed_enum
    test al, al
    jne .boxed
    movsxd rsi, dword [rbx + CExpr.index]
    MOVRI G_RAX, rsi
    jmp .out
.boxed:
    cmp dword [rbx + CExpr.nargs], 0
    jne .block
    mov rdi, r12
    mov esi, [rbx + CExpr.index]
    call enum_const_label
    E x_lea_label, G_RAX, eax
    jmp .out
.block:
    mov rdi, r12
    call tl
    mov r13, rax
    lea rdi, [r_]
    mov esi, [r13 + TL.objsize]
    call new_block
    XMOVMI_B G_RAX, CSN_BENUM_TAG, [rbx + CExpr.index], 4
    xor edi, edi
    call push_sc
    lea rdi, [r_]
    mov rsi, r12
    call sc_add
    xor r14d, r14d
.field:
    cmp r14d, [rbx + CExpr.nargs]
    jge .done
    mov r15d, [rel fdepth]
    mov rax, [r13 + TL.coff]
    movsxd rcx, dword [rbx + CExpr.index]
    mov rax, [rax + rcx*8]
    mov ecx, [rax + r14*4]
    mov eax, [r_ + VL.off]
    LIND rsp + LOC + 32, eax, ecx
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r14*8]
    lea rsi, [p_]
    call ev_field
    mov [rel fdepth], r15d
    inc r14d
    jmp .field
.done:
    xor edi, edi
    call pop_sc
    XLOAD_B G_RAX, G_RBP, [r_ + VL.off], 8, 0
.out:
    GLEAVE

; static void new_x(CExpr *e): a new object of a class, field by field
;   rbx = e, r12 = its type, r13 = tl(type), r14d = i, r15d = the mark
new_x:
    GENTER 64
    mov rbx, rdi
    mov r12, [rbx + CExpr.type]
    mov rdi, r12
    call tl
    mov r13, rax
    lea rdi, [r_]
    mov esi, [r13 + TL.objsize]
    call new_block
    mov rdi, r12
    call cls_label
    E x_lea_label, G_RCX, eax
    XSTORE_B G_RAX, 8, G_RCX, 8
    xor edi, edi
    call push_sc
    lea rdi, [r_]
    mov rsi, r12
    call sc_add
    xor r14d, r14d
.field:
    cmp r14d, [rbx + CExpr.nargs]
    jge .done
    mov r15d, [rel fdepth]
    mov rax, [r13 + TL.foff]
    mov ecx, [rax + r14*4]
    mov eax, [r_ + VL.off]
    LIND rsp + LOC + 32, eax, ecx
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r14*8]
    lea rsi, [p_]
    call ev_field
    mov [rel fdepth], r15d
    inc r14d
    jmp .field
.done:
    xor edi, edi
    call pop_sc
    XLOAD_B G_RAX, G_RBP, [r_ + VL.off], 8, 0
    GLEAVE

; ---- closures and function values

; static CloInfo *clo_info(Func *f): the layout of a lambda's captured values
;   rbx = f, r12 = the CloInfo, r13d = pos, r14d = i, r15 = the capture
clo_info:
    GENTER 0
    mov rbx, rdi
    lea rdi, [rel clo_infos]
    mov rsi, rbx
    call pmap_get
    test rax, rax
    jne .out
    mov edi, CloInfo_size
    call xalloc
    mov r12, rax
    mov dword [r12 + CloInfo.clo], -1
    mov dword [r12 + CloInfo.rec], -1
    mov dword [r12 + CloInfo.drop], -1
    movsxd rdi, dword [rbx + Func.ncaptures]
    lea rdi, [rdi*4 + 4]
    call xalloc
    mov [r12 + CloInfo.off], rax
    mov r13d, CSN_CLO_HDR
    xor r14d, r14d
.capture:
    cmp r14d, [rbx + Func.ncaptures]
    jge .sized
    mov rax, [rbx + Func.captures]
    mov r15, [rax + r14*8]
    mov rdi, [r15 + CVar.type]
    call tl
    mov ecx, 8                        ; a ref capture holds the variable's address
    mov edx, 8
    cmp byte [r15 + CVar.is_ref], 0
    jne .place
    mov ecx, [rax + TL.size]
    mov edx, [rax + TL.align]
.place:
    mov r15d, ecx                     ; sz
    mov edi, r13d
    mov esi, edx
    call align_up
    mov rcx, [r12 + CloInfo.off]
    mov [rcx + r14*4], eax
    lea r13d, [rax + r15]
    inc r14d
    jmp .capture
.sized:
    mov edi, r13d
    mov esi, 8
    call align_up
    mov [r12 + CloInfo.size], eax
    lea rdi, [rel clo_infos]
    mov rsi, rbx
    mov rdx, r12
    call pmap_put
    mov rax, r12
.out:
    GLEAVE

; static int static_closure(int fn_label): a closure that never goes away:
; { rc = -1, fn, drop = NULL, size = 0 } in the data segment
;   ebx = fn_label, r12 = the data segment, r13d = the new label
static_closure:
    push rbx
    push r12
    push r13
    mov ebx, edi
    lea r12, [rel segs + SEG_DATA * Bytes_size]
    mov rdi, r12
    mov esi, 16
    call bytes_align
    NEWLABEL
    mov r13d, eax
    mov edi, r13d
    mov esi, SEG_DATA
    movsxd rdx, dword [r12 + Bytes.len]
    call bind_label_at
    mov rdi, r12
    mov rsi, -1
    call put64
    mov edi, SEG_DATA
    mov esi, ebx
    call put_addr
    mov rdi, r12
    xor esi, esi
    call put64
    mov rdi, r12
    xor esi, esi
    call put64
    mov eax, r13d
    pop r13
    pop r12
    pop rbx
    ret

; static void closure_x(CExpr *e): a lambda value: a static closure when it captures
; nothing, else a new block holding the captured values (or variables' addresses)
;   rbx = e, r12 = f, r13 = its CloInfo, r14d = i, r15d = the mark, [r_], [p_], [v_]
%define r_ rsp+LOC
%define p_ rsp+LOC+32
%define v_ rsp+LOC+64
%define m_ rsp+LOC+96
closure_x:
    GENTER 128
    mov rbx, rdi
    mov r12, [rbx + CExpr.fn]
    mov rdi, r12
    call clo_info
    mov r13, rax
    cmp dword [r12 + Func.ncaptures], 0
    jne .captures
    cmp dword [r13 + CloInfo.clo], 0
    jge .static
    mov rdi, r12
    call func_label
    mov edi, eax
    call static_closure
    mov [r13 + CloInfo.clo], eax
.static:
    E x_lea_label, G_RAX, [r13 + CloInfo.clo]
    jmp .out
.captures:
    cmp dword [r13 + CloInfo.drop], 0
    jge .drop_known
    ; the record description of the captures, and its drop function (made later)
    movsxd rdi, dword [r12 + Func.ncaptures]
    shl rdi, 3
    call xalloc
    mov r15, rax
    xor r14d, r14d
.ft:
    cmp r14d, [r12 + Func.ncaptures]
    jge .ft_done
    mov rax, [r12 + Func.captures]
    mov rax, [rax + r14*8]
    mov rcx, [rel t_int]
    cmp byte [rax + CVar.is_ref], 0
    jne .ft_set
    mov rcx, [rax + CVar.type]
.ft_set:
    mov [r15 + r14*8], rcx
    inc r14d
    jmp .ft
.ft_done:
    mov edi, [r12 + Func.ncaptures]
    mov rsi, [r13 + CloInfo.off]
    mov rdx, r15
    call record_td
    mov [r13 + CloInfo.rec], eax
    NEWLABEL
    mov [r13 + CloInfo.drop], eax
    lea rdi, [rel pending]
    mov esi, Pending_size
    call vslot
    mov dword [rax + Pending.kind], 2
    mov qword [rax + Pending.f], 0
    mov ecx, [r13 + CloInfo.drop]
    mov [rax + Pending.label], ecx
    mov ecx, [r13 + CloInfo.rec]
    mov [rax + Pending.rec], ecx
.drop_known:
    lea rdi, [r_]
    mov esi, [r13 + CloInfo.size]
    call new_block
    mov rdi, r12
    call func_label
    E x_lea_label, G_RCX, eax
    XSTORE_B G_RAX, 8, G_RCX, 8
    E x_lea_label, G_RCX, [r13 + CloInfo.drop]
    XSTORE_B G_RAX, 16, G_RCX, 8
    XMOVMI_B G_RAX, 24, [r13 + CloInfo.size], 8
    xor r14d, r14d
.capture:
    cmp r14d, [r12 + Func.ncaptures]
    jge .done
    mov r15d, [rel fdepth]
    mov rax, [r13 + CloInfo.off]
    mov ecx, [rax + r14*4]
    mov eax, [r_ + VL.off]
    LIND rsp + LOC + 32, eax, ecx
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    je .value
    cmp byte [rax + r14], 0
    je .value
    ; the variable's address
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r14*8]
    lea rdi, [v_]
    mov rsi, [rax + CExpr.var]
    call var_loc
    mov edi, G_RAX
    lea rsi, [v_]
    call lea_loc
    lea rdi, [m_]
    lea rsi, [p_]
    mov edx, G_R10
    call lmem
    XSTORE_P m_, G_RAX, 8
    jmp .next
.value:
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r14*8]
    lea rsi, [p_]
    call ev_to
.next:
    mov [rel fdepth], r15d
    inc r14d
    jmp .capture
.done:
    XLOAD_B G_RAX, G_RBP, [r_ + VL.off], 8, 0
.out:
    GLEAVE

; static void funcref_x(CExpr *e): a named function used as a value: a static closure
; around a forwarder (made later, between functions)
;   rbx = e, r12 = the int holding the closure's label
funcref_x:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    lea rdi, [rel funcref_clos]
    mov rsi, [rbx + CExpr.fn]
    call pmap_get
    test rax, rax
    jne .have
    mov edi, 4
    call xalloc
    mov r12, rax
    NEWLABEL
    push rax
    sub rsp, 8
    lea rdi, [rel pending]
    mov esi, Pending_size
    call vslot
    add rsp, 8
    pop rcx
    mov dword [rax + Pending.kind], 0
    mov rdx, [rbx + CExpr.fn]
    mov [rax + Pending.f], rdx
    mov [rax + Pending.label], ecx
    mov dword [rax + Pending.rec], 0
    mov edi, ecx
    call static_closure
    mov [r12], eax
    lea rdi, [rel funcref_clos]
    mov rsi, [rbx + CExpr.fn]
    mov rdx, r12
    call pmap_put
    mov rax, r12
.have:
    E x_lea_label, G_RAX, [rax]
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void to_iface_x(CExpr *e, VL *dst): an object or struct as an interface
; value { object, itab }; a struct is first copied into a box
;   rbx = e, r12 = dst, r13 = the source type, [v_] = the object's slot
%define v_ rsp+LOC
%define p_ rsp+LOC+32
%define m_ rsp+LOC+64
%define a_ rsp+LOC+96
%define sv_ rsp+LOC+112
to_iface_x:
    GENTER 144
    mov rbx, rdi
    mov r12, rsi
    mov rax, [rbx + CExpr.a]
    mov r13, [rax + CExpr.type]
    cmp dword [r13 + Type.kind], TY_STRUCT
    jne .object
    ; a struct that can leave early is worked out before its box exists
    mov rdi, [rbx + CExpr.a]
    call has_block
    mov r14d, eax                     ; pre
    VLZERO rsp + LOC + 112
    test r14d, r14d
    je .box
    lea rdi, [sv_]
    mov rsi, [rbx + CExpr.a]
    call ev_tmp
.box:
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    mov rdi, r13
    call tl
    mov edi, [rax + TL.size]
    add edi, CSN_OBJ_HDR
    mov esi, 8
    call align_up
    lea rdi, [a_]
    movsxd rsi, eax
    call arg_imm
    CALL_RT "csn_alloc0", a_, 0
    XMOVMI_B G_RAX, 0, 1, 8
    mov rdi, r13
    call cls_label
    E x_lea_label, G_RCX, eax
    XSTORE_B G_RAX, 8, G_RCX, 8
    lea rdi, [v_]
    call tmp8
    XSTORE_B G_RBP, [v_ + VL.off], G_RAX, 8
    mov eax, [v_ + VL.off]
    LIND rsp + LOC + 32, eax, CSN_OBJ_HDR
    test r14d, r14d
    je .in_box
    lea rdi, [p_]
    lea rsi, [sv_]
    mov rdx, r13
    call copy_loc
    jmp .boxed
.in_box:
    mov rdi, [rbx + CExpr.a]
    lea rsi, [p_]
    call ev_to
.boxed:
    mov dword [a_ + Vec.len], 0
    mov rdi, r13
    call cls_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
    mov rax, [rbx + CExpr.type]
    lea rdi, [a_]
    movsxd rsi, dword [rax + Type.id]
    call arg_imm
    CALL_RT "csn_find_itab", a_, 0
    jmp .store
.object:
    lea rdi, [v_]
    call tmp8
    mov rdi, [rbx + CExpr.a]
    call ev
    XSTORE_B G_RBP, [v_ + VL.off], G_RAX, 8
    XLOAD_B G_RDI, G_RAX, 8, 8, 0
    mov rax, [rbx + CExpr.type]
    movsxd rsi, dword [rax + Type.id]
    MOVRI G_RSI, rsi
    XCALL_RT "csn_find_itab"
.store:
    lea rdi, [p_]
    mov rsi, r12
    mov edx, 8
    call lplus
    lea rdi, [m_]
    lea rsi, [p_]
    mov edx, G_R10
    call lmem
    XSTORE_P m_, G_RAX, 8
    mov edi, G_RAX
    lea rsi, [v_]
    mov rdx, [rel t_int]
    call load_int
    lea rdi, [m_]
    mov rsi, r12
    mov edx, G_R10
    call lmem
    XSTORE_P m_, G_RAX, 8
    GLEAVE

; static void call_iface_x(CExpr *e, VL *dst): a method called through an interface
; value: the function comes from the itab
;   rbx = e, r12 = dst, r13d = i, r14 = the result type, [r_] = the interface value
%define q_ rsp+LOC
%define a_ rsp+LOC+16
%define r_ rsp+LOC+32
%define t_ rsp+LOC+64
%define m_ rsp+LOC+96
call_iface_x:
    GENTER 128
    mov rbx, rdi
    mov r12, rsi
    mov r14, [rbx + CExpr.type]
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    mov rax, [rbx + CExpr.args]
    lea rdi, [r_]
    mov rsi, [rax]
    call ev_tmp
    mov rdi, r14
    call vc_of
    cmp eax, VC_AGG
    jne .recv
    VLCOPY rsp + LOC + 64, r12
    lea rdi, [a_]
    lea rsi, [t_]
    call arg_ptr
.recv:
    lea rdi, [a_]
    lea rsi, [r_]
    call arg_word
    ; what is already worked out is released if a later argument leaves early (`try`)
    xor edi, edi
    call push_sc
    mov rax, [rbx + CExpr.args]
    mov rax, [rax]
    lea rdi, [r_]
    mov rsi, [rax + CExpr.type]
    call sc_add
    mov r13d, 1
.arg:
    cmp r13d, [rbx + CExpr.nargs]
    jge .call
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    je .value
    cmp byte [rax + r13], 0
    je .value
    mov rax, [rbx + CExpr.args]
    lea rdi, [t_]
    mov rsi, [rax + r13*8]
    lea rdx, [q_]
    call lv
    lea rdi, [a_]
    lea rsi, [t_]
    call arg_ptr
    jmp .next
.value:
    mov rax, [rbx + CExpr.args]
    lea rdi, [t_]
    mov rsi, [rax + r13*8]
    call ev_tmp
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r13*8]
    lea rdi, [t_]
    mov rsi, [rax + CExpr.type]
    call sc_add
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r13*8]
    lea rdi, [a_]
    mov rsi, [rax + CExpr.type]
    lea rdx, [t_]
    call arg_val
.next:
    inc r13d
    jmp .arg
.call:
    xor edi, edi
    call pop_sc
    lea rdi, [t_]                     ; fp
    call tmp8
    lea rdi, [m_]
    lea rsi, [r_]
    mov edx, 8
    call lplus
    lea rdi, [m_]
    lea rsi, [m_]
    mov edx, G_R11
    call lmem
    XLOAD_P G_RAX, m_, 8, 0
    mov eax, [rbx + CExpr.index]
    shl eax, 3
    XLOAD_B G_RAX, G_RAX, eax, 8, 0
    XSTORE_B G_RBP, [t_ + VL.off], G_RAX, 8
    lea rdi, [a_]
    mov esi, -1
    lea rdx, [t_]
    call do_call
    lea rdi, [q_]
    mov rsi, r14
    call run_post
    GLEAVE

; static void call_closure_x(CExpr *e, VL *dst): a call of a function value
;   rbx = e, r12 = dst, r13d = i / mem_ret, r14 = the result type, [f_] = the closure
%define q_ rsp+LOC
%define a_ rsp+LOC+16
%define f_ rsp+LOC+32
%define t_ rsp+LOC+64
%define m_ rsp+LOC+96
%define mr_ rsp+LOC+128
call_closure_x:
    GENTER 144
    mov rbx, rdi
    mov r12, rsi
    mov r14, [rbx + CExpr.type]
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [f_]
    mov rsi, [rbx + CExpr.a]
    lea rdx, [q_]
    call borrow1
    mov rdi, [rbx + CExpr.a]
    call is_path
    test eax, eax
    je .args
    cmp dword [rbx + CExpr.nargs], 0
    je .args
    ; the function value is read before its arguments are worked out
    lea rdi, [t_]
    call tmp8
    mov rax, [rbx + CExpr.a]
    mov edi, G_RAX
    lea rsi, [f_]
    mov rdx, [rax + CExpr.type]
    call load_int
    XSTORE_B G_RBP, [t_ + VL.off], G_RAX, 8
    VLCOPY rsp + LOC + 32, rsp + LOC + 64
.args:
    mov rdi, r14
    call vc_of
    xor ecx, ecx
    cmp eax, VC_AGG
    sete cl
    mov [mr_], ecx
    jne .self
    lea rdi, [a_]
    mov rsi, r12
    call arg_ptr
.self:
    mov rax, [rbx + CExpr.a]
    lea rdi, [m_]
    lea rsi, [f_]
    mov rdx, [rax + CExpr.type]
    call in_mem
    lea rdi, [a_]
    lea rsi, [m_]
    call arg_word
    ; what is already worked out is released if a later argument leaves early (`try`)
    xor edi, edi
    call push_sc
    mov rdi, [rbx + CExpr.a]
    call is_path
    test eax, eax
    jne .args_scoped
    mov rax, [rbx + CExpr.a]          ; a function value worked out here
    lea rdi, [f_]
    mov rsi, [rax + CExpr.type]
    call sc_add
.args_scoped:
    xor r13d, r13d
.arg:
    cmp r13d, [rbx + CExpr.nargs]
    jge .call
    mov rax, [rbx + CExpr.args]
    lea rdi, [t_]
    mov rsi, [rax + r13*8]
    call ev_tmp
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r13*8]
    lea rdi, [t_]
    mov rsi, [rax + CExpr.type]
    call sc_add
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r13*8]
    lea rdi, [a_]
    mov rsi, [rax + CExpr.type]
    lea rdx, [t_]
    call arg_val
    inc r13d
    jmp .arg
.call:
    xor edi, edi
    call pop_sc
    lea rdi, [t_]                     ; fp
    call tmp8
    mov eax, [mr_]
    imul rsi, rax, Arg_size
    add rsi, [a_ + Vec.data]
    add rsi, Arg.src
    mov edi, G_RAX
    mov rdx, [rel t_int]
    call load_int
    XLOAD_B G_RAX, G_RAX, 8, 8, 0
    XSTORE_B G_RBP, [t_ + VL.off], G_RAX, 8
    lea rdi, [a_]
    mov esi, -1
    lea rdx, [t_]
    call do_call
    lea rdi, [q_]
    mov rsi, r14
    call run_post
    GLEAVE

; static void slice_x(CExpr *e): a slice of a list or string
;   rbx = e, [b_] = the borrowed value, [base_], [lo_], [hi_] = slots
%define q_ rsp+LOC
%define a_ rsp+LOC+16
%define b_ rsp+LOC+32
%define base_ rsp+LOC+64
%define lo_ rsp+LOC+96
%define hi_ rsp+LOC+128
slice_x:
    GENTER 160
    mov rbx, rdi
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [b_]
    mov rsi, [rbx + CExpr.a]
    lea rdx, [q_]
    call borrow1
    lea rdi, [base_]
    call tmp8
    lea rdi, [lo_]
    call tmp8
    lea rdi, [hi_]
    call tmp8
    mov rax, [rbx + CExpr.a]
    mov edi, G_RAX
    lea rsi, [b_]
    mov rdx, [rax + CExpr.type]
    call load_int
    XSTORE_B G_RBP, [base_ + VL.off], G_RAX, 8
    xor edi, edi                      ; released if a bound leaves early
    call push_sc
    lea rdi, [q_]
    xor esi, esi
    call sc_add_post
    mov rdi, [rbx + CExpr.b]
    test rdi, rdi
    je .lo_zero
    call ev
    jmp .lo
.lo_zero:
    MOVRI G_RAX, 0
.lo:
    XSTORE_B G_RBP, [lo_ + VL.off], G_RAX, 8
    mov rdi, [rbx + CExpr.c]
    test rdi, rdi
    je .hi_len
    call ev
    jmp .hi
.hi_len:
    XLOAD_B G_RAX, G_RBP, [base_ + VL.off], 8, 0
    XLOAD_B G_RAX, G_RAX, 8, 8, 0
.hi:
    xor edi, edi
    call pop_sc
    XSTORE_B G_RBP, [hi_ + VL.off], G_RAX, 8
    lea rdi, [a_]
    lea rsi, [base_]
    call arg_word
    lea rdi, [a_]
    lea rsi, [lo_]
    call arg_word
    lea rdi, [a_]
    lea rsi, [hi_]
    call arg_word
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp rax, [rel t_string]
    jne .list
    call .loc_chk
    CALL_RT "csn_str_slice", a_, 0
    jmp .post
.list:
    mov rax, [rbx + CExpr.type]
    mov rdi, [rax + Type.elem]
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
    call .loc_chk
    CALL_RT "csn_list_slice", a_, 0
.post:
    lea rdi, [q_]
    mov rsi, [rbx + CExpr.type]
    call run_post
    GLEAVE
; .loc_chk: arg_imm(&a, locid(e->loc)); arg_imm(&a, chk(e))   (on slice_x's frame)
.loc_chk:
    sub rsp, 8
    LOCID rbx + CExpr.loc
    lea rdi, [rsp + 16 + LOC + 16]
    movsxd rsi, eax
    call arg_imm
    mov rdi, rbx
    call chk
    lea rdi, [rsp + 16 + LOC + 16]
    mov esi, eax
    call arg_imm
    add rsp, 8
    ret

; ======================================================================== the expression switch

; static void gen(CExpr *e, VL *dst): evaluate e to an owned value: in rax / xmm0, or
; written to *dst for values kept in memory
;   rbx = e, r12 = dst, r13 = e->type, r14d = the frame depth mark, r15d = vc(type); the frame:
%define q_ rsp+LOC              ; Post
%define a_ rsp+LOC+16           ; Args
%define d_ rsp+LOC+32           ; VL
%define p_ rsp+LOC+64           ; VL
%define c_ rsp+LOC+96           ; VL c[2]
%define ops_ rsp+LOC+160        ; CExpr *ops[2]
%define pm_ rsp+LOC+176         ; Mem
%define lbl_ rsp+LOC+200        ; int, int: labels
%define fake_ rsp+LOC+208       ; CVar
%define base_ rsp+LOC+208+CVar_size                 ; CExpr
%define tmpv_ rsp+LOC+208+CVar_size+CExpr_size      ; CExpr
%define GEN_FRAME 208+CVar_size+2*CExpr_size
gen:
    GENTER GEN_FRAME
    mov rbx, rdi
    mov r12, rsi
    mov r13, [rbx + CExpr.type]
    cmp dword [r13 + Type.kind], TY_ERROR
    je .out
    mov r14d, [rel fdepth]
    mov rdi, r13
    call vc_of
    mov r15d, eax
    cmp eax, VC_AGG
    jne .path_mem
    test r12, r12
    jne .path
    ; a value kept in memory that nobody wants: work it out, then let it go
    lea rdi, [d_]
    mov rsi, r13
    call tmp_for
    mov rdi, rbx
    lea rsi, [d_]
    call gen
    lea rdi, [d_]
    mov rsi, r13
    call release_at
    jmp .done
.path_mem:
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_INDEX
    je .try_mem
    cmp eax, CE_FIELD
    je .try_mem
    cmp eax, CE_TUPLE_GET
    jne .path
.try_mem:
    mov rdi, rbx
    lea rsi, [pm_]
    call path_mem
    test eax, eax
    je .path
    call .load_pm
    jmp .done
.path:
    mov rdi, rbx
    call is_path
    test eax, eax
    je .switch
    lea rdi, [p_]
    mov rsi, rbx
    call peek
    cmp r15d, VC_AGG
    jne .path_scalar
    mov rdi, r12
    lea rsi, [p_]
    mov rdx, r13
    call copy_loc
    cmp dword [rbx + CExpr.kind], CE_NONE
    je .done
    mov rdi, r12
    mov rsi, r13
    call retain_at
    jmp .done
.path_scalar:
    lea rdi, [p_]
    mov rsi, r13
    call load_v
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_STR
    je .done
    cmp eax, CE_NONE
    je .done
    mov rdi, r13
    call managed
    test al, al
    je .done
    call retain_rax
    jmp .done

.switch:
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_FIELD
    je .part
    cmp eax, CE_TUPLE_GET
    je .part
    cmp eax, CE_INDEX
    je .part
    cmp eax, CE_MAP_GET
    je .map_get
    cmp eax, CE_OPT_GET
    je .opt_get
    cmp eax, CE_ENUM_GET
    je .part
    cmp eax, CE_UNOP
    je .unop
    cmp eax, CE_BINOP
    je .binop
    cmp eax, CE_CMP
    je .cmp
    cmp eax, CE_AND
    je .andor
    cmp eax, CE_OR
    je .andor
    cmp eax, CE_NOT
    je .not
    cmp eax, CE_COND
    je .cond
    cmp eax, CE_CALL
    je .call
    cmp eax, CE_CALL_VIRT
    je .call
    cmp eax, CE_CALL_IFACE
    je .call_iface
    cmp eax, CE_CALL_CLOSURE
    je .call_closure
    cmp eax, CE_INTR
    je .intr
    cmp eax, CE_LIST
    je .list
    cmp eax, CE_MAP
    je .map
    cmp eax, CE_SET
    je .map
    cmp eax, CE_TUPLE
    je .tuple
    cmp eax, CE_STRUCT
    je .tuple
    cmp eax, CE_ENUM
    je .enum
    cmp eax, CE_NEW
    je .new
    cmp eax, CE_CLOSURE
    je .closure
    cmp eax, CE_FUNCREF
    je .funcref
    cmp eax, CE_CONV
    je .conv
    cmp eax, CE_OPT_WRAP
    je .opt_wrap
    cmp eax, CE_OPT_HAS
    je .opt_has
    cmp eax, CE_ENUM_TAG
    je .enum_tag
    cmp eax, CE_IS
    je .is
    cmp eax, CE_DOWNCAST
    je .cast
    cmp eax, CE_UPCAST
    je .cast
    cmp eax, CE_TO_IFACE
    je .to_iface
    cmp eax, CE_BLOCK
    je .block
    cmp eax, CE_STRBUILD
    je .strbuild
    cmp eax, CE_RANGE
    je .range
    cmp eax, CE_SLICE
    je .slice
.bad:
    STR rdi, "internal error: native code generator: expression kind %d"
    mov esi, [rbx + CExpr.kind]
    and rsp, -16
    xor eax, eax
    call fatal

.map_get:
    mov rax, [rbx + CExpr.a]
    lea rdi, [c_]
    mov rsi, rax
    lea rdx, [q_]
    call borrow1
    xor edi, edi                      ; the map is released if the key leaves early
    call push_sc
    lea rdi, [q_]
    xor esi, esi
    call sc_add_post
    lea rdi, [c_ + VL_size]
    mov rsi, [rbx + CExpr.b]
    lea rdx, [q_]
    call addr_of
    xor edi, edi
    call pop_sc
    lea rdi, [a_]
    lea rsi, [c_]
    call arg_word
    lea rdi, [a_]
    lea rsi, [c_ + VL_size]
    call arg_ptr
    mov rax, [rbx + CExpr.a]
    lea rdi, [a_]
    mov rsi, [rax + CExpr.type]
    call map_tds
    LOCID rbx + CExpr.loc
    lea rdi, [a_]
    movsxd rsi, eax
    call arg_imm
    CALL_RT "csn_map_get", a_, 0
.from_rax_ptr:                        ; the value is at the address in rax: take a reference
    lea rdi, [p_]
    call tmp8
    XSTORE_B G_RBP, [p_ + VL.off], G_RAX, 8
    mov eax, [p_ + VL.off]
    LIND rsp + LOC + 64, eax, 0
.take_p:
    cmp r15d, VC_AGG
    jne .take_scalar
    mov rdi, r12
    lea rsi, [p_]
    mov rdx, r13
    call copy_loc
    mov rdi, r12
    mov rsi, r13
    call retain_at
    jmp .post_t
.take_scalar:
    lea rdi, [p_]
    mov rsi, r13
    call load_v
    mov rdi, r13
    call managed
    test al, al
    je .post_t
    call retain_rax
.post_t:
    lea rdi, [q_]
    mov rsi, r13
    call run_post
    jmp .done

.part:                                ; CE_FIELD, CE_TUPLE_GET, CE_ENUM_GET, CE_INDEX
    cmp dword [rbx + CExpr.kind], CE_INDEX
    jne .part_of_tmp
    cmp r15d, VC_AGG
    je .index
    mov rdi, [rbx + CExpr.a]
    call is_quiet_path
    test eax, eax
    je .index
    mov rdi, [rbx + CExpr.b]
    call has_effects
    test eax, eax
    jne .index
    ; as borrow_all does it: the index first, then a look at the list in place
    mov rdi, [rbx + CExpr.b]
    call ev
    E x_mov_rr, G_RCX, G_RAX
    lea rdi, [p_]
    mov rsi, [rbx + CExpr.a]
    call peek
    mov rax, [rbx + CExpr.a]
    mov edi, G_RAX
    lea rsi, [p_]
    mov rdx, [rax + CExpr.type]
    call load_int
    mov rax, [rbx + CExpr.a]
    xor ecx, ecx
    mov rax, [rax + CExpr.type]
    cmp rax, [rel t_string]
    sete cl
    lea rdi, [pm_]
    mov rsi, rbx
    mov rdx, r13
    call index_mem
    call .load_pm
    jmp .done
.index:
    mov rax, [rbx + CExpr.a]
    mov [ops_], rax
    mov rax, [rbx + CExpr.b]
    mov [ops_ + 8], rax
    lea rdi, [ops_]
    mov esi, 2
    lea rdx, [c_]
    lea rcx, [q_]
    call borrow_all
    mov rax, [rbx + CExpr.b]
    mov edi, G_RCX
    lea rsi, [c_ + VL_size]
    mov rdx, [rax + CExpr.type]
    call load_int
    mov rax, [rbx + CExpr.a]
    mov edi, G_RAX
    lea rsi, [c_]
    mov rdx, [rax + CExpr.type]
    call load_int
    mov rax, [rbx + CExpr.a]
    xor edx, edx
    mov rax, [rax + CExpr.type]
    cmp rax, [rel t_string]
    sete dl
    mov rdi, rbx
    mov rsi, r13
    call index_addr
    jmp .from_rax_ptr
.part_of_tmp:
    ; the base is a temporary: take the part out, then let the rest go
    mov rax, [rbx + CExpr.a]
    lea rdi, [d_]
    mov rsi, rax
    call ev_tmp
    mov rax, [rbx + CExpr.a]
    lea rdi, [q_]
    lea rsi, [d_]
    mov rdx, [rax + CExpr.type]
    call post_add
    lea rdi, [fake_]
    xor esi, esi
    mov edx, CVar_size
    call memset
    lea rdi, [base_]
    xor esi, esi
    mov edx, CExpr_size
    call memset
    lea rax, [rel base_name]
    mov [fake_ + CVar.name], rax
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    mov [fake_ + CVar.type], rax
    lea rdi, [fake_]
    lea rsi, [d_]
    call set_var
    mov dword [base_ + CExpr.kind], CE_VAR
    mov rax, [rbx + CExpr.a]
    mov rax, [rax + CExpr.type]
    mov [base_ + CExpr.type], rax
    lea rax, [fake_]
    mov [base_ + CExpr.var], rax
    lea rdi, [tmpv_]
    mov rsi, rbx
    mov edx, CExpr_size
    call memcpy
    lea rax, [base_]
    mov [tmpv_ + CExpr.a], rax
    lea rdi, [p_]
    lea rsi, [tmpv_]
    call peek
    jmp .take_p

.opt_get:
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call type_opt_is_pointer
    test al, al
    jne .cast
    lea rdi, [d_]
    mov rsi, [rbx + CExpr.a]
    call ev_tmp
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call tl
    lea rdi, [p_]
    lea rsi, [d_]
    mov edx, [rax + TL.voff]
    call lplus
    cmp r15d, VC_AGG
    jne .opt_scalar
    mov rdi, r12
    lea rsi, [p_]
    mov rdx, r13
    call copy_loc
    jmp .done
.opt_scalar:
    lea rdi, [p_]
    mov rsi, r13
    call load_v
    jmp .done

.cast:                                ; CE_UPCAST, CE_DOWNCAST (and pointer optionals)
    mov rdi, [rbx + CExpr.a]
    mov rsi, r12
    call gen
    jmp .done
.unop:
    mov rdi, rbx
    call unop_x
    jmp .done
.binop:
    mov rdi, rbx
    call binop_x
    jmp .done
.cmp:
    mov rdi, rbx
    call cmp_x
    jmp .done
.andor:
    NEWLABEL
    mov [lbl_], eax
    mov rdi, [rbx + CExpr.a]
    call ev
    E x_test_rr, G_RAX, G_RAX
    mov edi, CC_E
    mov eax, CC_NE
    cmp dword [rbx + CExpr.kind], CE_AND
    cmovne edi, eax
    E x_jcc, edi, [lbl_]
    mov rdi, [rbx + CExpr.b]
    call ev
    BIND [lbl_]
    jmp .done
.not:
    mov rdi, [rbx + CExpr.a]
    call ev
    ALURI ALU_XOR, G_RAX, 1
    jmp .done
.cond:
    NEWLABEL
    mov [lbl_], eax                   ; els
    NEWLABEL
    mov [lbl_ + 4], eax               ; done
    mov rdi, [rbx + CExpr.a]
    xor esi, esi
    mov edx, [lbl_]
    call cond_jump
    mov rdi, [rbx + CExpr.b]
    mov rsi, r12
    call gen
    E x_jmp, [lbl_ + 4]
    BIND [lbl_]
    mov rdi, [rbx + CExpr.c]
    mov rsi, r12
    call gen
    BIND [lbl_ + 4]
    jmp .done
.call:
    mov rdi, rbx
    mov rsi, r12
    call call_x
    jmp .done
.call_iface:
    mov rdi, rbx
    mov rsi, r12
    call call_iface_x
    jmp .done
.call_closure:
    mov rdi, rbx
    mov rsi, r12
    call call_closure_x
    jmp .done
.intr:
    mov rdi, rbx
    mov rsi, r12
    call intr_x
    jmp .done
.list:
    mov rdi, rbx
    call list_x
    jmp .done
.map:
    mov rdi, rbx
    call map_x
    jmp .done
.tuple:
    mov rdi, rbx
    mov rsi, r12
    call tuple_x
    jmp .done
.enum:
    mov rdi, rbx
    call enum_x
    jmp .done
.new:
    mov rdi, rbx
    call new_x
    jmp .done
.closure:
    mov rdi, rbx
    call closure_x
    jmp .done
.funcref:
    mov rdi, rbx
    call funcref_x
    jmp .done
.conv:
    mov rdi, rbx
    call conv_x
    jmp .done
.opt_wrap:
    mov rdi, r13
    call type_opt_is_pointer
    test al, al
    je .wrap_value
    mov rdi, [rbx + CExpr.a]
    xor esi, esi
    call gen
    jmp .done
.wrap_value:
    mov rdi, r13
    call size_of
    mov rdi, r12
    mov esi, eax
    call zero_bytes
    lea rdi, [pm_]
    mov rsi, r12
    mov edx, G_R10
    call lmem
    XMOVMI_P pm_, 1, 1
    mov rdi, r13
    call tl
    lea rdi, [p_]
    mov rsi, r12
    mov edx, [rax + TL.voff]
    call lplus
    mov rdi, [rbx + CExpr.a]
    lea rsi, [p_]
    call ev_to
    jmp .done
.opt_has:
    lea rdi, [p_]
    mov rsi, [rbx + CExpr.a]
    lea rdx, [q_]
    call borrow1
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call type_opt_is_pointer
    test al, al
    je .has_flag
    mov rax, [rbx + CExpr.a]
    mov edi, G_RAX
    lea rsi, [p_]
    mov rdx, [rax + CExpr.type]
    call load_int
    E x_test_rr, G_RAX, G_RAX
    E x_setcc, CC_NE, G_RAX
    jmp .post_bool
.has_flag:
    lea rdi, [pm_]
    lea rsi, [p_]
    mov edx, G_R11
    call lmem
    XLOAD_P G_RAX, pm_, 1, 0
.post_bool:
    lea rdi, [q_]
    mov rsi, [rel t_bool]
    call run_post
    jmp .done
.enum_tag:
    lea rdi, [p_]
    mov rsi, [rbx + CExpr.a]
    lea rdx, [q_]
    call borrow1
    mov rax, [rbx + CExpr.a]
    mov edi, G_RAX
    lea rsi, [p_]
    mov rdx, [rax + CExpr.type]
    call load_int
    mov rax, [rbx + CExpr.a]
    mov rdi, [rax + CExpr.type]
    call type_is_boxed_enum
    test al, al
    je .tag_post
    XLOAD_B G_RAX, G_RAX, CSN_BENUM_TAG, 4, 1
.tag_post:
    lea rdi, [q_]
    mov rsi, [rel t_int]
    call run_post
    jmp .done
.is:
    lea rdi, [p_]
    mov rsi, [rbx + CExpr.a]
    lea rdx, [q_]
    call borrow1
    mov rax, [rbx + CExpr.a]
    lea rdi, [d_]
    lea rsi, [p_]
    mov rdx, [rax + CExpr.type]
    call in_mem
    lea rdi, [a_]
    lea rsi, [d_]
    call arg_word
    mov rdi, [rbx + CExpr.type2]
    call cls_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
    CALL_RT "csn_obj_is", a_, [rel t_bool]
    jmp .post_bool
.to_iface:
    mov rdi, rbx
    mov rsi, r12
    call to_iface_x
    jmp .done
.block:
    mov rdi, rbx
    mov rsi, r12
    call block_x
    jmp .done
.strbuild:
    mov rdi, rbx
    call strbuild_x
    jmp .done
.range:
    mov rdi, [rbx + CExpr.a]
    call ev
    lea rdi, [pm_]
    mov rsi, r12
    mov edx, G_R10
    call lmem
    XSTORE_P pm_, G_RAX, 8
    mov rdi, [rbx + CExpr.b]
    call ev
    lea rdi, [p_]
    mov rsi, r12
    mov edx, 8
    call lplus
    lea rdi, [pm_]
    lea rsi, [p_]
    mov edx, G_R10
    call lmem
    XSTORE_P pm_, G_RAX, 8
    jmp .done
.slice:
    mov rdi, rbx
    call slice_x
.done:
    mov [rel fdepth], r14d
.out:
    GLEAVE
; .load_pm: the scalar at [pm_] into rax (taking a reference) or xmm0   (gen's frame, 8 up)
.load_pm:
    sub rsp, 8
    cmp r15d, VC_INT
    jne .load_pm_flt
    mov rdi, r13
    call tl
    movzx ecx, byte [rax + TL.sign]
    mov edx, [rax + TL.size]
    lea r11, [rsp + 16 + LOC + 176]
    mov edi, G_RAX
    mov esi, edx
    mov edx, ecx
    lea rax, [rel x_load]
    call callm
    mov rdi, r13
    call managed
    test al, al
    je .load_pm_done
    call retain_rax
    jmp .load_pm_done
.load_pm_flt:
    xor esi, esi
    cmp r15d, VC_F32
    sete sil
    lea r11, [rsp + 16 + LOC + 176]
    xor edi, edi
    lea rax, [rel x_movf_rm]
    call callm
.load_pm_done:
    add rsp, 8
    ret

section .rodata
base_name: db "<base>", 0
section .text

; ======================================================================== statements

; static void st_list(CStmt **ss, int n)
;   rbx = ss, r12d = n, r13d = i
st_list:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.loop:
    cmp r13d, r12d
    jge .done
    mov rdi, [rbx + r13*8]
    call stmt
    inc r13d
    jmp .loop
.done:
    pop r13
    pop r12
    pop rbx
    ret

; static void st_block(CStmt **ss, int n): statements in a scope of their own
;   rbx = ss, r12d = n, r13d = the frame depth mark
st_block:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12d, esi
    mov r13d, [rel fdepth]
    xor edi, edi
    call push_sc
    mov rdi, rbx
    mov esi, r12d
    call st_list
    mov edi, 1
    call pop_sc
    mov [rel fdepth], r13d
    pop r13
    pop r12
    pop rbx
    ret

; static CExpr **find_place_read(CExpr **pe, bool *others_have_effects): where the
; target of a compound assignment is read in its value (others: whether anything else
; in the value does something)
;   rbx = pe / e, r12 = others, r13 = found, r14d = i
find_place_read:
    GENTER 0
    mov r12, rsi
    mov rax, [rdi]
    test rax, rax
    je .null
    cmp byte [rax + CExpr.place_read], 0
    je .search
    mov rax, rdi
    jmp .out
.null:
    xor eax, eax
    jmp .out
.search:
    mov rbx, rax
    xor r13d, r13d
    xor r14d, r14d                    ; the kids a, b, c
.kid:
    cmp r14d, 3
    jge .args
    lea rax, [rel kid_offsets]
    movsxd rdi, dword [rax + r14*4]
    add rdi, rbx                      ; &e->a, &e->b, &e->c
    cmp qword [rdi], 0
    je .kid_next
    mov rsi, r12
    call find_place_read
    test rax, rax
    je .kid_effects
    mov r13, rax
    jmp .kid_next
.kid_effects:
    lea rax, [rel kid_offsets]
    movsxd rdi, dword [rax + r14*4]
    mov rdi, [rbx + rdi]
    call has_effects
    test eax, eax
    je .kid_next
    mov byte [r12], 1
.kid_next:
    inc r14d
    jmp .kid
.args:
    xor r14d, r14d
.arg:
    cmp r14d, [rbx + CExpr.nargs]
    jge .kind
    mov rdi, [rbx + CExpr.args]
    lea rdi, [rdi + r14*8]
    mov rsi, r12
    call find_place_read
    test rax, rax
    je .arg_effects
    mov r13, rax
    jmp .arg_next
.arg_effects:
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r14*8]
    call has_effects
    test eax, eax
    je .arg_next
    mov byte [r12], 1
.arg_next:
    inc r14d
    jmp .arg
.kind:
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_BLOCK
    je .effects
    cmp eax, CE_CALL
    je .effects
    cmp eax, CE_CALL_VIRT
    je .effects
    cmp eax, CE_CALL_CLOSURE
    je .effects
    cmp eax, CE_CALL_IFACE
    jne .found
.effects:
    mov byte [r12], 1
.found:
    mov rax, r13
.out:
    GLEAVE

section .rodata
align 4
kid_offsets: dd CExpr.a, CExpr.b, CExpr.c
section .text

; static void store_plain(Mem m, VL v, Type *t, Type *vt): store a plain value
; (described by v) at m; m's registers are not touched
;   rdi = m, rsi = v, rdx = t, rcx = vt.   rbx = m, r12 = v, r13 = t, r14 = vt
store_plain:
    GENTER 0
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    mov rdi, r13
    call vc_of
    cmp eax, VC_INT
    jne .flt
    cmp dword [r12 + VL.k], L_IMM
    jne .reg
    mov rdi, [r12 + VL.imm]
    call fits32
    test eax, eax
    je .reg
    mov rdi, r13
    call size_of
    XMOVMI_P rbx, [r12 + VL.imm], eax
    jmp .done
.reg:
    mov edi, G_RDX
    mov rsi, r12
    mov rdx, r14
    call load_int
    mov rdi, r13
    call size_of
    XSTORE_P rbx, G_RDX, eax
    jmp .done
.flt:
    mov edi, 2
    mov rsi, r12
    mov rdx, r14
    call load_flt
    mov rdi, r13
    call vc_of
    xor ecx, ecx
    cmp eax, VC_F32
    sete cl
    XMOVFMR_P rbx, 2, ecx
.done:
    GLEAVE

; static bool assign_in_place(CVar *var, VL v, CExpr *e): `x = y` and `x = x op y`
; when x is in a register: no trip through rax
;   rbx = var, r12 = v, r13 = e, r14 = e->type, r15d = op, [b_] = y's location
%define b_ rsp+LOC
%define m_ rsp+LOC+32
assign_in_place:
    GENTER 64
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [r12 + VL.k]
    cmp eax, L_REG
    je .reg
    cmp eax, L_XREG
    jne .no
.reg:
    mov rdi, r13
    lea rsi, [b_]
    call simple_loc
    test eax, eax
    je .op
    mov edi, [r12 + VL.reg]
    lea rsi, [b_]
    mov rdx, [r13 + CExpr.type]
    cmp dword [r12 + VL.k], L_REG
    jne .load_flt
    call load_int
    jmp .yes
.load_flt:
    call load_flt
    jmp .yes
.op:
    cmp dword [r13 + CExpr.kind], CE_BINOP
    jne .no
    mov rax, [r13 + CExpr.a]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .no
    cmp [rax + CExpr.var], rbx
    jne .no
    mov rdi, [r13 + CExpr.b]
    lea rsi, [b_]
    call simple_loc
    test eax, eax
    je .no
    mov r14, [r13 + CExpr.type]
    mov eax, [r13 + CExpr.op]
    cmp dword [r12 + VL.k], L_XREG
    jne .int
    mov r15d, 0x58
    cmp eax, OP_ADD
    je .fop
    mov r15d, 0x5C
    cmp eax, OP_SUB
    je .fop
    mov r15d, 0x59
    cmp eax, OP_MUL
    je .fop
    mov r15d, 0x5E
    cmp eax, OP_DIV
    jne .no
.fop:
    xor ecx, ecx
    cmp r14, [rel t_f32]
    sete cl
    cmp dword [b_ + VL.k], L_XREG
    jne .fop_mem
    E x_fop, r15d, [r12 + VL.reg], [b_ + VL.reg], ecx
    jmp .yes
.fop_mem:
    cmp dword [b_ + VL.k], L_IMM
    jne .fop_lmem
    lea rdi, [b_]
    lea rsi, [b_]
    mov rdx, r14
    call in_mem
.fop_lmem:
    lea rdi, [m_]
    lea rsi, [b_]
    mov edx, G_R11
    call lmem
    xor ecx, ecx
    cmp r14, [rel t_f32]
    sete cl
    XFOPM_P r15d, [r12 + VL.reg], m_, ecx
    jmp .yes
.int:
    mov rdi, r14
    call size_of
    cmp eax, 8
    jne .no
    mov eax, [r13 + CExpr.op]
    mov r15d, ALU_ADD
    cmp eax, OP_ADD
    je .alu
    mov r15d, ALU_SUB
    cmp eax, OP_SUB
    je .alu
    mov r15d, ALU_AND
    cmp eax, OP_BAND
    je .alu
    mov r15d, ALU_OR
    cmp eax, OP_BOR
    je .alu
    mov r15d, ALU_XOR
    cmp eax, OP_BXOR
    jne .no
.alu:
    cmp dword [b_ + VL.k], L_IMM
    jne .alu_reg
    mov rdi, [b_ + VL.imm]
    call fits32
    test eax, eax
    je .alu_reg
    ALURI r15d, [r12 + VL.reg], [b_ + VL.imm]
    jmp .overflow
.alu_reg:
    cmp dword [b_ + VL.k], L_REG
    jne .alu_load
    E x_alu_rr, r15d, [r12 + VL.reg], [b_ + VL.reg]
    jmp .overflow
.alu_load:
    mov rax, [r13 + CExpr.b]
    mov edi, G_RCX
    lea rsi, [b_]
    mov rdx, [rax + CExpr.type]
    call load_int
    E x_alu_rr, r15d, [r12 + VL.reg], G_RCX
.overflow:
    mov eax, [r13 + CExpr.op]
    cmp eax, OP_ADD
    je .check
    cmp eax, OP_SUB
    jne .yes
.check:
    mov rdi, r13
    call chk
    test eax, eax
    je .yes
    cmp byte [r13 + CExpr.wrapping], 0
    jne .yes
    LOCID r13 + CExpr.loc
    mov edi, ST_OVERFLOW
    mov esi, eax
    xor edx, edx
    xor ecx, ecx
    call stub
    mov r15d, eax
    mov rdi, r14
    call type_is_signed
    mov edi, CC_B
    mov ecx, CC_O
    test al, al
    cmovne edi, ecx
    E x_jcc, edi, r15d
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    GLEAVE

; static void st_assign(CStmt *s): `target = value` and the compound forms
;   rbx = s, r12 = target, r13 = its type, r14 / r15 = scratch; the frame:
%define q_ rsp+LOC              ; Post
%define l_ rsp+LOC+16           ; VL
%define v_ rsp+LOC+48           ; VL
%define i_ rsp+LOC+80           ; VL
%define n_ rsp+LOC+112          ; VL
%define m_ rsp+LOC+144          ; Mem
%define eff_ rsp+LOC+168        ; bool
%define held_ rsp+LOC+172       ; int
%define rd_ rsp+LOC+176         ; CExpr **
%define saved_ rsp+LOC+184      ; CExpr *
%define vt_ rsp+LOC+192         ; Type *
%define pc_ rsp+LOC+200         ; int
%define fake_ rsp+LOC+208       ; CVar
%define fakev_ rsp+LOC+208+CVar_size                ; CExpr
st_assign:
    GENTER 208+CVar_size+CExpr_size
    mov rbx, rdi
    mov r12, [rbx + CStmt.target]
    mov r13, [r12 + CExpr.type]
    cmp dword [r13 + Type.kind], TY_ERROR
    je .out
    mov qword [q_], 0
    mov qword [q_ + 8], 0
    cmp byte [rbx + CStmt.compound], 0
    je .map_get
    cmp dword [r12 + CExpr.kind], CE_VAR
    je .map_get
    ; a compound assignment to a place: find the target once, then read and write
    ; through that
    mov byte [eff_], 0
    lea rdi, [rbx + CStmt.e]
    lea rsi, [eff_]
    call find_place_read
    mov [rd_], rax
    test rax, rax
    je .map_get
    cmp byte [eff_], 0
    jne .map_get
    lea rdi, [l_]
    mov rsi, r12
    lea rdx, [q_]
    call lv
    mov dword [held_], 0
    cmp dword [l_ + VL.k], L_IND
    jne .place_kind
    mov rdi, r13
    call managed
    test al, al
    jne .place_kind
    mov rdi, r13
    call vc_of
    cmp eax, VC_AGG
    je .place_kind
    mov rdi, [rbx + CStmt.e]
    call no_calls
    test eax, eax
    je .place_kind
    cmp dword [rel int_depth], 4
    jge .place_kind
    ; the place's address stays in a register while the value is worked out
    movsxd rax, dword [rel int_depth]
    lea rcx, [rel int_scratch]
    mov r14d, [rcx + rax*4]
    inc dword [rel int_depth]
    mov dword [held_], 1
    XLOAD_B r14d, G_RBP, [l_ + VL.off], 8, 0
    mov dword [l_ + VL.k], L_RMEM
    mov [l_ + VL.reg], r14d
    jmp .placed
.place_kind:
    mov eax, [l_ + VL.k]
    cmp eax, L_IND
    je .placed
    cmp eax, L_FRAME
    je .placed
    cmp eax, L_ABS
    je .placed
    lea rdi, [n_]
    call tmp8
    mov edi, G_RAX
    lea rsi, [l_]
    call lea_loc
    XSTORE_B G_RBP, [n_ + VL.off], G_RAX, 8
    mov eax, [n_ + VL.off]
    LIND rsp + LOC + 16, eax, 0
.placed:                              ; place = [l_]; a fake variable stands for it
    lea rdi, [fake_]
    xor esi, esi
    mov edx, CVar_size + CExpr_size
    call memset
    lea rax, [rel place_name]
    mov [fake_ + CVar.name], rax
    mov [fake_ + CVar.type], r13
    lea rdi, [fake_]
    lea rsi, [l_]
    call set_var
    mov dword [fakev_ + CExpr.kind], CE_VAR
    mov [fakev_ + CExpr.type], r13
    lea rax, [fake_]
    mov [fakev_ + CExpr.var], rax
    mov rax, [r12 + CExpr.loc]
    mov [fakev_ + CExpr.loc], rax
    mov eax, [r12 + CExpr.loc + 8]
    mov [fakev_ + CExpr.loc + 8], eax
    mov rax, [rd_]
    mov rcx, [rax]
    mov [saved_], rcx
    lea rcx, [fakev_]
    mov [rax], rcx
    mov rdi, r13
    call managed
    test al, al
    jne .compound_owned
    mov rdi, r13
    call vc_of
    cmp eax, VC_AGG
    je .compound_owned
    mov rdi, [rbx + CStmt.e]
    call ev
    mov rax, [rd_]
    mov rcx, [saved_]
    mov [rax], rcx
    lea rdi, [l_]
    mov rsi, r13
    call store_v
    mov eax, [held_]
    sub [rel int_depth], eax
    jmp .post
.compound_owned:
    lea rdi, [n_]
    mov rsi, [rbx + CStmt.e]
    call ev_tmp
    mov rax, [rd_]
    mov rcx, [saved_]
    mov [rax], rcx
    jmp .replace

.map_get:
    cmp dword [r12 + CExpr.kind], CE_MAP_GET
    jne .var
    lea rdi, [v_]
    mov rsi, [rbx + CStmt.e]
    call ev_tmp
    xor edi, edi                      ; the value is released if the key leaves early
    call push_sc
    mov rax, [r12 + CExpr.a]
    mov rax, [rax + CExpr.type]
    lea rdi, [v_]
    mov rsi, [rax + Type.val]
    call sc_add
    lea rdi, [l_]
    mov rsi, [r12 + CExpr.a]
    lea rdx, [q_]
    call lv
    lea rdi, [q_]
    xor esi, esi
    call sc_add_post
    lea rdi, [i_]
    mov rsi, [r12 + CExpr.b]
    call ev_tmp
    xor edi, edi
    call pop_sc
    mov rax, [r12 + CExpr.a]
    lea rdi, [l_]
    mov rsi, [rax + CExpr.type]
    lea rdx, [i_]
    lea rcx, [v_]
    call map_put_slot
    jmp .post

.var:
    cmp dword [r12 + CExpr.kind], CE_VAR
    jne .place
    lea rdi, [l_]
    mov rsi, [r12 + CExpr.var]
    call var_loc
    mov rdi, r13
    call managed
    test al, al
    jne .var_owned
    mov rdi, r13
    call vc_of
    cmp eax, VC_AGG
    jne .var_plain
    lea rdi, [n_]
    mov rsi, [rbx + CStmt.e]
    call ev_tmp
    lea rdi, [l_]
    lea rsi, [n_]
    mov rdx, r13
    call copy_loc
    jmp .out
.var_plain:
    mov rdi, [r12 + CExpr.var]
    lea rsi, [l_]
    mov rdx, [rbx + CStmt.e]
    call assign_in_place
    test eax, eax
    jne .out
    mov rdi, [rbx + CStmt.e]
    call ev
    lea rdi, [l_]
    mov rsi, r13
    call store_v
    jmp .out
.var_owned:
    lea rdi, [n_]
    mov rsi, [rbx + CStmt.e]
    call ev_tmp
    lea rdi, [l_]
    mov rsi, r13
    call release_at
    lea rdi, [l_]
    lea rsi, [n_]
    mov rdx, r13
    call copy_loc
    mov rax, [r12 + CExpr.var]
    cmp byte [rax + CVar.unique], 0
    je .out
    cmp dword [r13 + Type.kind], TY_LIST
    jne .out
    mov rdi, [rbx + CStmt.e]
    call uq_is_fresh
    test al, al
    jne .out
    lea rdi, [l_]
    mov rsi, r13
    call list_unique
    jmp .out

.place:
    mov rdi, r13
    call managed
    test al, al
    jne .owned
    mov rdi, r13
    call vc_of
    cmp eax, VC_AGG
    je .owned
    ; a plain value into a place
    mov rax, [rbx + CStmt.e]
    mov rax, [rax + CExpr.type]
    mov [vt_], rax
    mov rdi, [rbx + CStmt.e]
    lea rsi, [v_]
    call simple_loc
    test eax, eax
    jne .value_known
    mov rdi, [rbx + CStmt.e]
    call ev
    lea rdi, [v_]
    mov rsi, r13
    call save_v
    mov [vt_], r13
.value_known:
    cmp dword [r12 + CExpr.kind], CE_INDEX
    jne .plain_place
    mov rax, [r12 + CExpr.a]
    mov rax, [rax + CExpr.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .plain_place
    ; an element of a list
    mov r14, [r12 + CExpr.a]
    lea rdi, [l_]
    mov rsi, r14
    lea rdx, [q_]
    call lv
    xor r15d, r15d                    ; uniq
    cmp dword [r14 + CExpr.kind], CE_VAR
    jne .uniq_flag
    mov rax, [r14 + CExpr.var]
    movzx r15d, byte [rax + CVar.unique]
.uniq_flag:
    movzx eax, byte [r12 + CExpr.no_cow]
    or r15d, eax
    mov rdi, r12
    call par_chk
    mov [pc_], eax
    mov rdi, [r12 + CExpr.b]
    lea rsi, [i_]
    call simple_loc
    test eax, eax
    je .index_value
    cmp dword [pc_], 0
    je .index_ready
.index_value:
    xor edi, edi                      ; what the place holds is released if the index leaves early
    call push_sc
    lea rdi, [q_]
    xor esi, esi
    call sc_add_post
    mov rdi, [r12 + CExpr.b]
    call ev
    xor edi, edi
    call pop_sc
    test r15d, r15d
    je .index_slot
    cmp dword [pc_], 0
    jne .index_slot
    E x_mov_rr, G_RCX, G_RAX
    LREG rsp + LOC + 80, G_RCX
    jmp .index_ready
.index_slot:
    lea rdi, [i_]
    call tmp8
    XSTORE_B G_RBP, [i_ + VL.off], G_RAX, 8
.index_ready:
    test r15d, r15d
    jne .unique_done
    lea rdi, [l_]
    mov rsi, [r14 + CExpr.type]
    call list_unique
.unique_done:
    cmp dword [pc_], 0
    je .stripe_done
    mov rdi, r12
    lea rsi, [i_]
    call stripe_test
    mov byte [rel no_stripe_once], 1
.stripe_done:
    cmp dword [i_ + VL.k], L_REG
    jne .load_index
    cmp dword [i_ + VL.reg], G_RCX
    je .index_loaded
.load_index:
    mov edi, G_RCX
    lea rsi, [i_]
    mov rdx, [rel t_int]
    call load_int
.index_loaded:
    mov edi, G_RAX
    lea rsi, [l_]
    mov rdx, [r14 + CExpr.type]
    call load_int
    lea rdi, [m_]
    mov rsi, r12
    mov rdx, r13
    xor ecx, ecx
    call index_mem
    jmp .store_plain
.plain_place:
    lea rdi, [l_]
    mov rsi, r12
    lea rdx, [q_]
    call lv
    mov eax, [l_ + VL.k]
    cmp eax, L_REG
    je .to_reg
    cmp eax, L_XREG
    je .to_reg
    lea rdi, [m_]
    lea rsi, [l_]
    mov edx, G_R10
    call lmem
.store_plain:
    lea rdi, [m_]
    lea rsi, [v_]
    mov rdx, r13
    mov rcx, [vt_]
    call store_plain
    jmp .post
.to_reg:
    lea rdi, [v_]
    mov rsi, [vt_]
    call load_v
    lea rdi, [l_]
    mov rsi, r13
    call store_v
    jmp .post

.owned:
    lea rdi, [n_]
    mov rsi, [rbx + CStmt.e]
    call ev_tmp
    xor edi, edi                      ; released if the place's index leaves early
    call push_sc
    lea rdi, [n_]
    mov rsi, r13
    call sc_add
    lea rdi, [l_]
    mov rsi, r12
    lea rdx, [q_]
    call lv
    xor edi, edi
    call pop_sc
.replace:                             ; release what was at l_, then copy n_ there
    lea rdi, [l_]
    mov rsi, r13
    call release_at
    lea rdi, [l_]
    lea rsi, [n_]
    mov rdx, r13
    call copy_loc
.post:
    lea rdi, [q_]
    xor esi, esi
    call run_post
.out:
    GLEAVE

section .rodata
place_name: db "<place>", 0
section .text

; static void cond_false(CExpr *e, int label): jump to label when e is false
;   rbx = the frame depth mark
cond_false:
    push rbx
    mov ebx, [rel fdepth]
    mov edx, esi
    xor esi, esi
    call cond_jump
    mov [rel fdepth], ebx
    pop rbx
    ret

; static void tailcall(CStmt *s): a tail call: the arguments go where the callee
; expects them, then this frame is reused
;   rbx = the call, r12 = g (the callee), r13d = off (1 for a method), r14 = a[] (VL),
;   r15d = i; the frame:
%define recv_ rsp+LOC           ; VL
%define t_ rsp+LOC+32           ; VL
%define p_ rsp+LOC+64           ; VL
%define all_ rsp+LOC+96         ; Args
%define where_ rsp+LOC+112      ; int *
%define ng_ rsp+LOC+120
%define nx_ rsp+LOC+124
%define ns_ rsp+LOC+128
%define m_ rsp+LOC+136          ; Mem
tailcall:
    GENTER 160
    mov rbx, [rdi + CStmt.e]
    mov r12, [rbx + CExpr.fn]
    movzx r13d, byte [r12 + Func.is_method]
    mov edi, [rbx + CExpr.nargs]
    inc edi
    shl edi, 5
    call xalloc
    mov r14, rax
    mov r15d, r13d
.eval:
    cmp r15d, [rbx + CExpr.nargs]
    jge .evaluated
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    je .eval_value
    cmp byte [rax + r15], 0
    je .eval_value
    ; a ref argument hands on the pointer this function was given
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r15*8]
    lea rdi, [p_]
    mov rsi, [rax + CExpr.var]
    call var_loc
    call .cur_a
    call tmp8
    mov edi, G_RAX
    lea rsi, [p_]
    call lea_loc
    call .cur_a
    XSTORE_B G_RBP, [rdi + VL.off], G_RAX, 8
    jmp .eval_next
.eval_value:
    call .cur_a
    mov rax, [rbx + CExpr.args]
    mov rsi, [rax + r15*8]
    call ev_tmp
.eval_next:
    inc r15d
    jmp .eval
.evaluated:
    cmp r12, [rel fn]
    jne .other
    ; to itself: new values for the parameters, then back to the top
    call release_locals_only
    mov r15d, r13d
.param:
    cmp r15d, [rbx + CExpr.nargs]
    jge .to_top
    mov rax, [rel fn]
    mov rax, [rax + Func.params]
    mov ecx, r15d
    sub ecx, r13d
    mov rax, [rax + rcx*8]
    cmp byte [rax + CVar.is_ref], 0
    jne .param_next
    mov [where_], rax                 ; (the parameter, for a moment)
    lea rdi, [p_]
    mov rsi, rax
    call var_loc
    mov rax, [where_]
    lea rdi, [p_]
    mov rsi, [rax + CVar.type]
    call release_at
    call .cur_a
    mov rsi, rdi
    mov rax, [where_]
    lea rdi, [p_]
    mov rdx, [rax + CVar.type]
    call copy_loc
.param_next:
    inc r15d
    jmp .param
.to_top:
    E x_jmp, [rel top_label]
    jmp .out
.other:
    VLZERO rsp + LOC
    test r13d, r13d
    je .can
    mov rax, [r12 + Func.owner]
    cmp dword [rax + Type.kind], TY_STRUCT
    jne .recv_value
    lea rdi, [recv_]
    call tmp8
    mov rax, [rel fn]
    lea rdi, [p_]
    mov rsi, [rax + Func.this_var]
    call var_loc
    mov edi, G_RAX
    lea rsi, [p_]
    call lea_loc
    XSTORE_B G_RBP, [recv_ + VL.off], G_RAX, 8
    jmp .can
.recv_value:
    mov rax, [rbx + CExpr.args]
    lea rdi, [recv_]
    mov rsi, [rax]
    call ev_tmp
.can:
    mov rdi, [rel fn]
    mov rsi, r12
    call sig_compatible
    test eax, eax
    je .plain_call
    cmp dword [rbx + CExpr.kind], CE_CALL_VIRT
    jne .can2
    cmp byte [r12 + Func.has_overrides], 0
    jne .plain_call
.can2:
    mov rax, [rel fn]
    cmp byte [rax + Func.is_generator], 0
    jne .plain_call
    cmp byte [r12 + Func.is_lambda], 0
    je .jump
.plain_call:
    ; not the same shape: an ordinary call, then return
    mov qword [all_], 0
    mov qword [all_ + 8], 0
    mov rdi, r12
    call ret_in_mem
    test eax, eax
    je .plain_recv
    mov eax, [rel sret_slot]
    LFRAME rsp + LOC + 32, eax
    lea rdi, [all_]
    lea rsi, [t_]
    call arg_word
.plain_recv:
    test r13d, r13d
    je .plain_args
    lea rdi, [all_]
    lea rsi, [recv_]
    call arg_word
.plain_args:
    mov r15d, r13d
.plain_arg:
    cmp r15d, [rbx + CExpr.nargs]
    jge .plain_go
    call .cur_a
    mov rsi, rdi
    lea rdi, [all_]
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    je .plain_val
    cmp byte [rax + r15], 0
    je .plain_val
    call arg_word
    jmp .plain_next
.plain_val:
    mov rdx, rsi
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r15*8]
    mov rsi, [rax + CExpr.type]
    call arg_val
.plain_next:
    inc r15d
    jmp .plain_arg
.plain_go:
    call release_to_function
    mov rdi, r12
    call func_label
    lea rdi, [all_]
    mov esi, eax
    xor edx, edx
    call do_call
    E x_jmp, [rel ret_label]
    jmp .out
.jump:
    call release_to_function
    ; values bigger than a word go into the memory this function's own arguments came in
    mov r15d, r13d
.agg:
    cmp r15d, [rbx + CExpr.nargs]
    jge .regs
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    je .agg_check
    cmp byte [rax + r15], 0
    jne .agg_next
.agg_check:
    call .param_of
    mov [where_], rax
    mov rdi, [rax + CVar.type]
    call vc_of
    cmp eax, VC_AGG
    jne .agg_next
    mov rax, [where_]
    lea rdi, [p_]
    mov rsi, rax
    call var_loc
    call .cur_a
    mov rsi, rdi
    mov rax, [where_]
    lea rdi, [p_]
    mov rdx, [rax + CVar.type]
    call copy_loc
    mov rax, [where_]
    lea rdi, [p_]
    mov rsi, rax
    call var_loc
    call .cur_a
    call tmp8
    XLOAD_B G_RAX, G_RBP, [p_ + VL.off], 8, 0
    call .cur_a
    XSTORE_B G_RBP, [rdi + VL.off], G_RAX, 8
.agg_next:
    inc r15d
    jmp .agg
.regs:
    ; now the registers and this frame's incoming stack slots
    mov qword [all_], 0
    mov qword [all_ + 8], 0
    mov rdi, r12
    call ret_in_mem
    test eax, eax
    je .all_recv
    mov eax, [rel sret_slot]
    LFRAME rsp + LOC + 32, eax
    lea rdi, [all_]
    lea rsi, [t_]
    call arg_word
.all_recv:
    test r13d, r13d
    je .all_args
    lea rdi, [all_]
    lea rsi, [recv_]
    call arg_word
.all_args:
    mov r15d, r13d
.all_arg:
    cmp r15d, [rbx + CExpr.nargs]
    jge .classify
    call .param_of
    mov [where_], rax
    mov rdi, [rax + CVar.type]
    call vc_of
    cmp eax, VC_AGG
    je .all_word
    mov rax, [rbx + CExpr.refs]
    test rax, rax
    je .all_val
    cmp byte [rax + r15], 0
    jne .all_word
.all_val:
    call .cur_a
    mov rdx, rdi
    mov rax, [where_]
    mov rsi, [rax + CVar.type]
    lea rdi, [all_]
    call arg_val
    jmp .all_next
.all_word:
    call .cur_a
    mov rsi, rdi
    lea rdi, [all_]
    call arg_word
.all_next:
    inc r15d
    jmp .all_arg
.classify:
    movsxd rdi, dword [all_ + Vec.len]
    lea rdi, [rdi*4 + 4]
    call xalloc
    mov [where_], rax
    mov dword [ng_], 0
    mov dword [nx_], 0
    mov dword [ns_], 0
    xor r15d, r15d
.class:
    cmp r15d, [all_ + Vec.len]
    jge .stack_args
    imul rax, r15, Arg_size
    add rax, [all_ + Vec.data]
    cmp dword [rax + Arg.cls], VC_INT
    jne .class_x
    mov eax, [ng_]
    cmp eax, 6
    jge .class_stack
    inc dword [ng_]
    jmp .class_set
.class_x:
    mov eax, [nx_]
    cmp eax, 8
    jge .class_stack
    inc dword [nx_]
    jmp .class_set
.class_stack:
    mov eax, [ns_]
    inc dword [ns_]
    not eax
.class_set:
    mov rcx, [where_]
    mov [rcx + r15*4], eax
    inc r15d
    jmp .class
.stack_args:
    xor r15d, r15d
.stack_arg:
    cmp r15d, [all_ + Vec.len]
    jge .reg_args
    mov rax, [where_]
    mov eax, [rax + r15*4]
    test eax, eax
    jns .stack_next
    not eax
    lea edx, [rax*8 + 16]
    lea rdi, [m_]
    mov esi, G_RBP
    call mb
    imul rdi, r15, Arg_size
    add rdi, [all_ + Vec.data]
    cmp dword [rdi + Arg.cls], VC_INT
    je .stack_int
    mov [t_], rdi
    xor esi, esi
    mov edx, 1
    call put_arg
    mov rdi, [t_]
    xor ecx, ecx
    cmp dword [rdi + Arg.cls], VC_F32
    sete cl
    XMOVFMR_P m_, 0, ecx
    jmp .stack_next
.stack_int:
    mov esi, G_RAX
    xor edx, edx
    call put_arg
    XSTORE_P m_, G_RAX, 8
.stack_next:
    inc r15d
    jmp .stack_arg
.reg_args:
    xor r15d, r15d
.reg_arg:
    cmp r15d, [all_ + Vec.len]
    jge .leave
    mov rax, [where_]
    mov eax, [rax + r15*4]
    test eax, eax
    js .reg_next
    imul rdi, r15, Arg_size
    add rdi, [all_ + Vec.data]
    cmp dword [rdi + Arg.cls], VC_INT
    je .reg_gpr
    mov esi, eax
    mov edx, 1
    call put_arg
    jmp .reg_next
.reg_gpr:
    lea rcx, [rel gpr_args]
    mov esi, [rcx + rax*4]
    xor edx, edx
    call put_arg
.reg_next:
    inc r15d
    jmp .reg_arg
.leave:
    call restore_regs
    call x_leave
    mov rdi, r12
    call func_label
    E x_jmp, eax
.out:
    GLEAVE
; inner helpers of tailcall (on its frame, 8 bytes further up)
; .cur_a: rdi = &a[i]
.cur_a:
    mov edi, r15d
    shl edi, 5
    add rdi, r14
    ret
; .param_of: rax = fn->params[i - off]
.param_of:
    mov rax, [rel fn]
    mov rax, [rax + Func.params]
    mov ecx, r15d
    sub ecx, r13d
    mov rax, [rax + rcx*8]
    ret

; static void st(CStmt *s): one statement
;   rbx = s, r12d = the frame depth mark, r13 / r14 / r15 = scratch; the frame:
%define l_ rsp+LOC              ; VL
%define n_ rsp+LOC+32           ; VL
%define a_ rsp+LOC+64           ; Args
%define y_ rsp+LOC+80           ; YieldPt
%define lb_ rsp+LOC+104         ; int, int, int: labels
stmt:
    GENTER 128
    mov rbx, rdi
    mov r12d, [rel fdepth]
    mov eax, [rbx + CStmt.kind]
    cmp eax, CS_LET
    je .let
    cmp eax, CS_ASSIGN
    je .assign
    cmp eax, CS_EXPR
    je .expr
    cmp eax, CS_IF
    je .if
    cmp eax, CS_LOOP
    je .loop
    cmp eax, CS_BREAK
    je .break
    cmp eax, CS_CONTINUE
    je .continue
    cmp eax, CS_YIELD
    je .yield
    cmp eax, CS_RETURN
    je .return
    cmp eax, CS_TAILCALL
    je .tailcall
    cmp eax, CS_BLOCK
    je .block
    cmp eax, CS_CHECK
    je .check
    cmp eax, CS_UNREACHABLE
    je .unreachable
    cmp eax, CS_LOCK
    je .lock
    jmp .done

.let:
    mov r13, [rbx + CStmt.var]
    mov r14, [r13 + CVar.type]
    test r14, r14
    je .out
    cmp dword [r14 + Type.kind], TY_ERROR
    je .out
    cmp r14, [rel t_void]
    je .out
    lea rdi, [rel var_locs]
    mov rsi, r13
    call pmap_get
    mov rcx, [rel fn]
    cmp byte [rcx + Func.is_generator], 0
    je .let_reg
    test rax, rax
    je .let_reg
    VLCOPY rsp + LOC, rax             ; a generator's variable lives in its saved state
    jmp .let_placed
.let_reg:
    mov rdi, r13
    lea rsi, [l_]
    call var_reg
    test eax, eax
    jne .let_set
    lea rdi, [l_]
    mov rsi, r14
    call tmp_for
.let_set:
    mov rdi, r13
    lea rsi, [l_]
    call set_var
.let_placed:
    mov r15d, [rel fdepth]            ; m2
    mov rdi, [rbx + CStmt.e]
    mov eax, [l_ + VL.k]
    test rdi, rdi
    je .let_zero
    cmp eax, L_REG
    je .let_in_place
    cmp eax, L_XREG
    jne .let_value
.let_in_place:
    mov rdi, r13
    lea rsi, [l_]
    mov rdx, [rbx + CStmt.e]
    call assign_in_place
    test eax, eax
    jne .let_scope
.let_value:
    mov rdi, [rbx + CStmt.e]
    lea rsi, [l_]
    call ev_to
    jmp .let_scope
.let_zero:
    cmp eax, L_REG
    jne .let_zero_x
    MOVRI [l_ + VL.reg], 0
    jmp .let_scope
.let_zero_x:
    cmp eax, L_XREG
    jne .let_zero_mem
    E x_xorp, [l_ + VL.reg], [l_ + VL.reg]
    jmp .let_scope
.let_zero_mem:
    mov rdi, r14
    call size_of
    lea rdi, [l_]
    mov esi, eax
    call zero_bytes
.let_scope:
    lea rdi, [l_]
    mov rsi, r14
    call sc_add
    cmp byte [r13 + CVar.unique], 0
    je .let_done
    cmp dword [r14 + Type.kind], TY_LIST
    jne .let_done
    mov rdi, [rbx + CStmt.e]
    test rdi, rdi
    je .let_done
    call uq_is_fresh
    test al, al
    jne .let_done
    lea rdi, [l_]
    mov rsi, r14
    call list_unique
.let_done:
    mov [rel fdepth], r15d
    jmp .out

.assign:
    mov rdi, rbx
    call st_assign
    jmp .done

.expr:
    mov r13, [rbx + CStmt.e]
    cmp dword [r13 + CExpr.kind], CE_BLOCK
    jne .expr_value
    cmp qword [r13 + CExpr.a], 0
    jne .expr_value
    mov rdi, [r13 + CExpr.stmts]
    mov esi, [r13 + CExpr.nstmts]
    call st_block
    jmp .done
.expr_value:
    mov r14, [r13 + CExpr.type]
    cmp r14, [rel t_void]
    je .expr_void
    cmp dword [r14 + Type.kind], TY_ERROR
    je .expr_void
    mov rdi, r14
    call vc_of
    cmp eax, VC_AGG
    jne .expr_scalar
    lea rdi, [n_]
    mov rsi, r13
    call ev_tmp
    lea rdi, [n_]
    mov rsi, r14
    call release_at
    jmp .done
.expr_scalar:
    mov rdi, r13
    call ev
    mov rdi, r14
    call managed
    test al, al
    je .done
    mov rdi, r14
    call release_rax
    jmp .done
.expr_void:
    mov rdi, r13
    call ev
    jmp .done

.if:
    NEWLABEL
    mov [lb_], eax                    ; els
    NEWLABEL
    mov [lb_ + 4], eax                ; done
    mov rdi, [rbx + CStmt.e]
    mov esi, [lb_]
    call cond_false
    mov [rel fdepth], r12d
    mov rdi, [rbx + CStmt.body]
    mov esi, [rbx + CStmt.nbody]
    call st_block
    cmp dword [rbx + CStmt.nels], 0
    je .if_els
    E x_jmp, [lb_ + 4]
.if_els:
    BIND [lb_]
    cmp dword [rbx + CStmt.nels], 0
    je .if_done
    mov rdi, [rbx + CStmt.els]
    mov esi, [rbx + CStmt.nels]
    call st_block
.if_done:
    BIND [lb_ + 4]
    jmp .done

.loop:
    NEWLABEL
    mov [lb_], eax                    ; top
    NEWLABEL
    mov [lb_ + 4], eax                ; brk
    NEWLABEL
    mov [lb_ + 8], eax                ; cont
    BIND [lb_]
    mov rdi, [rbx + CStmt.e]
    test rdi, rdi
    je .loop_body
    mov esi, [lb_ + 4]
    call cond_false
.loop_body:
    mov [rel fdepth], r12d
    mov edi, 1
    call push_sc
    mov rax, [rel scope]
    mov ecx, [lb_ + 4]
    mov [rax + Sc.brk], ecx
    mov ecx, [lb_ + 8]
    mov [rax + Sc.cont], ecx
    mov rdi, [rbx + CStmt.body]
    mov esi, [rbx + CStmt.nbody]
    call st_list
    mov edi, 1
    call pop_sc
    mov [rel fdepth], r12d
    BIND [lb_ + 8]
    cmp dword [rbx + CStmt.nstep], 0
    je .loop_back
    mov rdi, [rbx + CStmt.step]
    mov esi, [rbx + CStmt.nstep]
    call st_block
.loop_back:
    E x_jmp, [lb_]
    BIND [lb_ + 4]
    jmp .done

.break:
    call release_to_loop
    E x_jmp, [rax + Sc.brk]
    jmp .done
.continue:
    call release_to_loop
    E x_jmp, [rax + Sc.cont]
    jmp .done

.yield:
    ; hand back the value, remember where to continue, and come back in at the label
    inc dword [rel gen_nyields]
    mov r13d, [rel gen_nyields]       ; k
    mov rax, [rel fn]
    mov r14, [rax + Func.yield_type]
    lea rdi, [n_]
    mov rsi, [rbx + CStmt.e]
    call ev_tmp
    mov eax, [rel out_slot + VL.off]
    LIND rsp + LOC, eax, 0
    lea rdi, [l_]
    lea rsi, [n_]
    mov rdx, r14
    call copy_loc
    XLOAD_B G_R11, G_RBP, [rel gen_slot + VL.off], 8, 0
    XMOVMI_B G_R11, CSN_GEN_STATE, r13d, 4
    MOVRI G_RAX, 1
    E x_jmp, [rel ret_label]
    NEWLABEL
    mov [y_ + YieldPt.label], eax
    mov qword [y_ + YieldPt.live], 0
    mov qword [y_ + YieldPt.live + 8], 0
    BIND [y_ + YieldPt.label]
    mov r13, [rel scope]
.yield_scope:                         ; what is alive here, innermost first
    test r13, r13
    je .yield_push
    mov r14d, [r13 + Sc.vars + Vec.len]
.yield_var:
    dec r14d
    js .yield_parent
    imul rsi, r14, RV_size
    add rsi, [r13 + Sc.vars + Vec.data]
    lea rdi, [y_ + YieldPt.live]
    mov rdx, [rsi + RV.t]
    call rv_push
    jmp .yield_var
.yield_parent:
    mov r13, [r13 + Sc.parent]
    jmp .yield_scope
.yield_push:
    lea rdi, [rel yields]
    mov esi, YieldPt_size
    call vslot
    mov ecx, [y_ + YieldPt.label]
    mov [rax + YieldPt.label], ecx
    mov rcx, [y_ + YieldPt.live]
    mov [rax + YieldPt.live], rcx
    mov rcx, [y_ + YieldPt.live + 8]
    mov [rax + YieldPt.live + 8], rcx
    jmp .done

.return:
    mov r13, [rel fn]
    cmp byte [r13 + Func.is_generator], 0
    je .return_value
    call release_to_function
    XLOAD_B G_R11, G_RBP, [rel gen_slot + VL.off], 8, 0
    XMOVMI_B G_R11, CSN_GEN_STATE, -1, 4
    MOVRI G_RAX, 0
    jmp .return_jump
.return_value:
    mov rdi, [rbx + CStmt.e]
    test rdi, rdi
    je .return_nothing
    cmp byte [r13 + Func.is_ctor], 0
    jne .return_nothing
    mov rax, [r13 + Func.ret]
    cmp rax, [rel t_void]
    je .return_nothing
    mov rdi, rax
    call vc_of
    cmp eax, VC_AGG
    jne .return_scalar
    mov eax, [rel sret_slot]
    LIND rsp + LOC, eax, 0
    mov rdi, [rbx + CStmt.e]
    lea rsi, [l_]
    call ev_to
    call release_to_function
    jmp .return_jump
.return_scalar:
    call releases_to_function
    test eax, eax
    jne .return_saved
    mov rdi, [rbx + CStmt.e]
    call ev
    jmp .return_jump
.return_saved:
    mov rdi, [rbx + CStmt.e]
    call ev
    lea rdi, [n_]
    mov rsi, [r13 + Func.ret]
    call save_v
    call release_to_function
    lea rdi, [n_]
    mov rsi, [r13 + Func.ret]
    call load_v
    jmp .return_jump
.return_nothing:
    mov rdi, [rbx + CStmt.e]
    test rdi, rdi
    je .return_release
    xor esi, esi
    call gen
.return_release:
    call release_to_function
.return_jump:
    E x_jmp, [rel ret_label]
    jmp .done

.tailcall:
    mov rdi, rbx
    call tailcall
    jmp .done

.block:
    mov rdi, [rbx + CStmt.body]
    mov esi, [rbx + CStmt.nbody]
    call st_block
    jmp .done

.check:
    cmp byte [rbx + CStmt.proved], 0
    je .check_emit
    cmp byte [rel opt_checked], 0
    je .done
.check_emit:
    LOCID rbx + CStmt.loc
    mov r13d, eax                     ; loc
    NEWLABEL
    mov r14d, eax                     ; ok
    mov rdi, [rbx + CStmt.e]
    mov esi, 1
    mov edx, r14d
    call cond_jump
    mov rdi, [rbx + CStmt.msg]
    test rdi, rdi
    je .check_plain
    call ev
    E x_mov_rr, G_RSI, G_RAX
    movsxd rsi, r13d
    MOVRI G_RDI, rsi
    X_CALL_RT "csn_stop_msg"
    jmp .check_ok
.check_plain:
    movsxd rsi, r13d
    MOVRI G_RDI, rsi
    movsxd rsi, dword [rbx + CStmt.stop]
    MOVRI G_RSI, rsi
    X_CALL_RT "csn_stop_check"
.check_ok:
    BIND r14d
    jmp .done

.unreachable:
    LOCID rbx + CStmt.loc
    movsxd rsi, eax
    MOVRI G_RDI, rsi
    X_CALL_RT "csn_unreachable"
    jmp .done

.lock:
    ; the value inside the mutex is reached through `var` for the body; on every way
    ; out the mutex is given back (one thread: unlocking is nothing) and released
    lea rdi, [n_]
    mov rsi, [rbx + CStmt.e]
    call ev_tmp
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [a_]
    lea rsi, [n_]
    call arg_word
    LOCID rbx + CStmt.loc
    lea rdi, [a_]
    movsxd rsi, eax
    call arg_imm
    CALL_RT "csn_mutex_lock", a_, 0
    lea rdi, [l_]
    call tmp8
    mov edi, G_RAX
    lea rsi, [n_]
    mov rdx, [rel t_int]
    call load_int
    XLEA_B G_RAX, G_RAX, CSN_MUTEX_VAL
    XSTORE_B G_RBP, [l_ + VL.off], G_RAX, 8
    mov eax, [l_ + VL.off]
    LIND rsp + LOC, eax, 0
    mov rdi, [rbx + CStmt.var]
    lea rsi, [l_]
    call set_var
    xor edi, edi
    call push_sc
    mov rax, [rbx + CStmt.e]
    lea rdi, [n_]
    mov rsi, [rax + CExpr.type]
    call sc_add
    mov rdi, [rbx + CStmt.body]
    mov esi, [rbx + CStmt.nbody]
    call st_list
    mov edi, 1
    call pop_sc

.done:
    mov [rel fdepth], r12d
.out:
    GLEAVE

; ======================================================================== functions

; ---- choosing which variables live in registers
; Whole-number variables go in the callee-saved rbx, r12-r15; floats in xmm8-15,
; which every call clobbers, so they are saved to a home slot around each call (xcall).
; A variable's weight is the number of its uses, each counted 8 times per loop it is
; in; the heaviest get the registers.

; static bool reg_type(Type *t): a type a register can hold (no counted values)
;   rbx = t
reg_type:
    push rbx
    mov rbx, rdi
    test rbx, rbx
    je .no
    cmp dword [rbx + Type.kind], TY_ERROR
    je .no
    call vc_of
    cmp eax, VC_F64
    je .yes
    cmp eax, VC_F32
    je .yes
    cmp eax, VC_INT
    jne .no
    mov rdi, rbx
    call managed
    test al, al
    jne .no
.yes:
    mov eax, 1
    pop rbx
    ret
.no:
    xor eax, eax
    pop rbx
    ret

; static void ra_cand(CVar *v): v becomes a candidate (once)
;   rbx = v
ra_cand:
    push rbx
    mov rbx, rdi
    mov rdi, [rbx + CVar.type]
    call reg_type
    test eax, eax
    je .done
    cmp byte [rbx + CVar.is_ref], 0
    jne .done
    cmp byte [rbx + CVar.is_global], 0
    jne .done
    lea rdi, [rel cand_of]
    mov rsi, rbx
    call pmap_get
    test rax, rax
    jne .done
    lea rdi, [rel cands]
    mov esi, Cand_size
    call vslot
    mov [rax + Cand.v], rbx
    mov qword [rax + Cand.w], 0
    mov byte [rax + Cand.bad], 0
    lea rdi, [rel cand_of]
    mov rsi, rbx
    movsxd rdx, dword [rel cands + Vec.len]   ; the index + 1
    call pmap_put
.done:
    pop rbx
    ret

; static Cand *ra_get(CVar *v): v's candidate entry, or NULL
ra_get:
    sub rsp, 8
    mov rsi, rdi
    lea rdi, [rel cand_of]
    call pmap_get
    test rax, rax
    je .done
    dec rax
    imul rax, rax, Cand_size
    add rax, [rel cands + Vec.data]
.done:
    add rsp, 8
    ret

; ra_bad_refs(CExpr *call): the variables a call passes by `ref` cannot be in registers
;   rbx = call, r12d = i
ra_bad_refs:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    xor r12d, r12d
.arg:
    cmp r12d, [rbx + CExpr.nargs]
    jge .done
    mov rax, [rbx + CExpr.refs]
    cmp byte [rax + r12], 0
    je .next
    mov rax, [rbx + CExpr.args]
    mov rax, [rax + r12*8]
    cmp dword [rax + CExpr.kind], CE_VAR
    jne .next
    mov rdi, [rax + CExpr.var]
    call ra_get
    test rax, rax
    je .next
    mov byte [rax + Cand.bad], 1
.next:
    inc r12d
    jmp .arg
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void ra_expr(CExpr *e, double w): count the uses in e with weight w
;   rdi = e, xmm0 = w.   rbx = e, r12d = i, [w_] = w
%define w_ rsp+LOC
ra_expr:
    GENTER 16
    mov rbx, rdi
    movsd [w_], xmm0
    test rbx, rbx
    je .done
    mov eax, [rbx + CExpr.kind]
    cmp eax, CE_VAR
    jne .calls
    mov rdi, [rbx + CExpr.var]
    call ra_get
    test rax, rax
    je .done
    movsd xmm0, [rax + Cand.w]
    addsd xmm0, [w_]
    movsd [rax + Cand.w], xmm0
    jmp .done
.calls:
    cmp eax, CE_CALL
    je .call
    cmp eax, CE_CALL_VIRT
    je .call
    cmp eax, CE_CALL_IFACE
    je .call
    cmp eax, CE_CLOSURE
    jne .kids
.call:
    cmp qword [rbx + CExpr.refs], 0
    je .kids
    mov rdi, rbx
    call ra_bad_refs
.kids:
    mov rdi, [rbx + CExpr.a]
    movsd xmm0, [w_]
    call ra_expr
    mov rdi, [rbx + CExpr.b]
    movsd xmm0, [w_]
    call ra_expr
    mov rdi, [rbx + CExpr.c]
    movsd xmm0, [w_]
    call ra_expr
    xor r12d, r12d
.arg:
    cmp r12d, [rbx + CExpr.nargs]
    jge .block
    mov rax, [rbx + CExpr.args]
    mov rdi, [rax + r12*8]
    movsd xmm0, [w_]
    call ra_expr
    inc r12d
    jmp .arg
.block:
    cmp dword [rbx + CExpr.kind], CE_BLOCK
    jne .done
    mov rdi, [rbx + CExpr.stmts]
    mov esi, [rbx + CExpr.nstmts]
    movsd xmm0, [w_]
    call ra_stmts
.done:
    GLEAVE

; static void ra_stmts(CStmt **ss, int n, double w)
;   rbx = ss, r12d = n, r13d = i, r14 = the statement, [w_] = w, [wl_] = w in its loops
%define w_ rsp+LOC
%define wl_ rsp+LOC+8
ra_stmts:
    GENTER 16
    mov rbx, rdi
    mov r12d, esi
    movsd [w_], xmm0
    xor r13d, r13d
.stmt:
    cmp r13d, r12d
    jge .done
    mov r14, [rbx + r13*8]
    movsd xmm0, [w_]
    cmp dword [r14 + CStmt.kind], CS_LOOP
    jne .weight
    mulsd xmm0, [rel eight]
.weight:
    movsd [wl_], xmm0
    cmp dword [r14 + CStmt.kind], CS_LET
    jne .tail
    mov rdi, [r14 + CStmt.var]
    call ra_cand
    mov rdi, [r14 + CStmt.var]
    call ra_get
    test rax, rax
    je .tail
    movsd xmm0, [rax + Cand.w]
    addsd xmm0, [w_]
    movsd [rax + Cand.w], xmm0
.tail:
    cmp dword [r14 + CStmt.kind], CS_TAILCALL
    jne .parts
    mov rdi, [r14 + CStmt.e]
    cmp qword [rdi + CExpr.refs], 0
    je .parts
    call ra_bad_refs
.parts:
    mov rdi, [r14 + CStmt.target]
    movsd xmm0, [wl_]
    call ra_expr
    mov rdi, [r14 + CStmt.e]
    movsd xmm0, [wl_]
    call ra_expr
    mov rdi, [r14 + CStmt.msg]
    movsd xmm0, [w_]
    call ra_expr
    mov rdi, [r14 + CStmt.body]
    mov esi, [r14 + CStmt.nbody]
    movsd xmm0, [wl_]
    call ra_stmts
    mov rdi, [r14 + CStmt.els]
    mov esi, [r14 + CStmt.nels]
    movsd xmm0, [w_]
    call ra_stmts
    mov rdi, [r14 + CStmt.step]
    mov esi, [r14 + CStmt.nstep]
    movsd xmm0, [wl_]
    call ra_stmts
    inc r13d
    jmp .stmt
.done:
    GLEAVE

section .rodata
align 8
eight:  dq 8.0
one:    dq 1.0
three:  dq 3.0
section .text

; static int cmp_cand(const void *a, const void *b): for qsort: heavier first
cmp_cand:
    movsd xmm0, [rdi + Cand.w]        ; x
    movsd xmm1, [rsi + Cand.w]        ; y
    mov eax, 1
    ucomisd xmm1, xmm0
    ja .done                          ; x < y
    mov eax, -1
    ucomisd xmm0, xmm1
    ja .done                          ; x > y
    xor eax, eax
.done:
    ret

; static void alloc_regs(Func *f): pick the registers, save the callee-saved ones this
; function will use
;   rbx = f, r12d = i, r13 = the Cand, r14d = ng, r15d = nf
alloc_regs:
    GENTER 16
    mov rbx, rdi
    mov dword [rel cands + Vec.len], 0
    lea rdi, [rel cand_of]
    xor esi, esi
    mov edx, PMap_size
    call memset
    xor r12d, r12d
.param:
    cmp r12d, [rbx + Func.nparams]
    jge .walk
    mov rax, [rbx + Func.params]
    mov rdi, [rax + r12*8]
    call ra_cand
    inc r12d
    jmp .param
.walk:
    ; CS_LET first, so a variable declared inside a loop is known before its uses there
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    movsd xmm0, [rel one]
    call ra_stmts
    ; a second walk: uses that came before the declaration was seen (loops)
    xor r12d, r12d
.zero:
    cmp r12d, [rel cands + Vec.len]
    jge .walk2
    imul rax, r12, Cand_size
    add rax, [rel cands + Vec.data]
    mov qword [rax + Cand.w], 0
    inc r12d
    jmp .zero
.walk2:
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    movsd xmm0, [rel one]
    call ra_stmts
    mov rdi, [rel cands + Vec.data]
    movsxd rsi, dword [rel cands + Vec.len]
    mov edx, Cand_size
    lea rcx, [rel cmp_cand]
    call qsort
    xor r14d, r14d
    xor r15d, r15d
    xor r12d, r12d
.cand:
    cmp r12d, [rel cands + Vec.len]
    jge .chosen
    imul r13, r12, Cand_size
    add r13, [rel cands + Vec.data]
    cmp byte [r13 + Cand.bad], 0
    jne .next
    movsd xmm0, [r13 + Cand.w]
    movsd xmm1, [rel three]
    ucomisd xmm1, xmm0
    ja .next                          ; w < 3
    mov edi, 4
    call xalloc
    mov [rsp + LOC], rax
    mov rax, [r13 + Cand.v]
    mov rdi, [rax + CVar.type]
    call vc_of
    mov rcx, [rsp + LOC]
    cmp eax, VC_INT
    je .gpr
    cmp r15d, 8
    jge .next
    lea eax, [r15 + 108]              ; xmm8 + nf, as 100 + n
    mov [rcx], eax
    inc r15d
    jmp .put
.gpr:
    cmp r14d, 5
    jge .next
    lea rax, [rel var_gprs]
    mov eax, [rax + r14*4]
    mov [rcx], eax
    inc r14d
.put:
    lea rdi, [rel reg_of]
    mov rsi, [r13 + Cand.v]
    mov rdx, rcx
    call pmap_put
.next:
    inc r12d
    jmp .cand
.chosen:
    mov [rel n_saved], r14d
    mov [rel n_fregs], r15d
    xor r12d, r12d
.save:
    cmp r12d, r14d
    jge .homes
    mov edi, 8
    mov esi, 8
    call tmp
    lea rcx, [rel gpr_slot]
    mov [rcx + r12*4], eax
    lea rcx, [rel var_gprs]
    XSTORE_B G_RBP, eax, [rcx + r12*4], 8
    inc r12d
    jmp .save
.homes:
    xor r12d, r12d
.home:
    cmp r12d, r15d
    jge .done
    mov edi, 8
    mov esi, 8
    call tmp
    lea rcx, [rel freg_home]
    mov [rcx + r12*4], eax
    inc r12d
    jmp .home
.done:
    GLEAVE

; static bool var_reg(CVar *v, VL *out): the register v lives in, if any
;   rbx = out
var_reg:
    push rbx
    mov rbx, rsi
    mov rsi, rdi
    lea rdi, [rel reg_of]
    call pmap_get
    test rax, rax
    je .no
    mov eax, [rax]
    cmp eax, 100
    jl .gpr
    sub eax, 100
    LXREG rbx, eax
    jmp .yes
.gpr:
    LREG rbx, eax
.yes:
    mov eax, 1
    pop rbx
    ret
.no:
    xor eax, eax
    pop rbx
    ret

; static void restore_regs(void): reload the callee-saved registers this function used
;   ebx = i
restore_regs:
    GENTER 0
    xor ebx, ebx
.loop:
    cmp ebx, [rel n_saved]
    jge .done
    lea rax, [rel var_gprs]
    mov ecx, [rax + rbx*4]
    lea rax, [rel gpr_slot]
    XLOAD_B ecx, G_RBP, [rax + rbx*4], 8, 0
    inc ebx
    jmp .loop
.done:
    GLEAVE

; ---- frames

; static InArgs in_args(Func *f, bool for_gen_resume): the classes of a function's
; incoming arguments, in order: the hidden result pointer, a lambda's closure, `this`,
; then the parameters
;   rdi = out (VEC(InArg)), rsi = f.   rbx = out, r12 = f, r13d = i
in_args:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov r12, rsi
    mov qword [rbx], 0
    mov qword [rbx + 8], 0
    mov rdi, r12
    call ret_in_mem
    test eax, eax
    je .self
    xor esi, esi
    mov edx, IN_SRET
    call .push
.self:
    cmp byte [r12 + Func.is_lambda], 0
    je .this
    xor esi, esi
    mov edx, IN_SELF
    call .push
.this:
    mov rsi, [r12 + Func.this_var]
    test rsi, rsi
    je .params
    mov edx, IN_THIS
    call .push
.params:
    xor r13d, r13d
.param:
    cmp r13d, [r12 + Func.nparams]
    jge .done
    mov rax, [r12 + Func.params]
    mov rsi, [rax + r13*8]
    mov edx, IN_PARAM
    call .push
    mov rcx, [r12 + Func.params]
    mov rcx, [rcx + r13*8]
    cmp byte [rcx + CVar.is_ref], 0
    jne .next
    push rax                          ; the new InArg
    sub rsp, 8
    mov rdi, [rcx + CVar.type]
    call vc_of
    add rsp, 8
    pop rcx
    cmp eax, VC_F64
    je .flt
    cmp eax, VC_F32
    jne .next
.flt:
    mov [rcx + InArg.cls], eax
.next:
    inc r13d
    jmp .param
.done:
    mov rax, rbx
    pop r13
    pop r12
    pop rbx
    ret
; .push: append { VC_INT, rsi, edx } to *rbx; rax = the new InArg
.push:
    push rsi
    push rdx
    sub rsp, 8
    mov rdi, rbx
    mov esi, InArg_size
    call vslot
    add rsp, 8
    pop rdx
    pop rsi
    mov dword [rax + InArg.cls], VC_INT
    mov [rax + InArg.v], rsi
    mov [rax + InArg.what], edx
    ret

; static void prologue(int label): push rbp; mov rbp, rsp; sub rsp, imm32 (patched
; when the frame size is known)
;   ebx = label, r12 = the code segment
prologue:
    push rbx
    push r12
    sub rsp, 8
    mov ebx, edi
    lea r12, [rel segs + SEG_CODE * Bytes_size]
    mov rdi, r12
    mov esi, 16
    call bytes_align
    BIND ebx
    E x_push, G_RBP
    E x_mov_rr, G_RBP, G_RSP
    mov rdi, r12
    mov esi, 0x48
    call put8
    mov rdi, r12
    mov esi, 0x81
    call put8
    mov rdi, r12
    mov esi, 0xEC
    call put8
    mov eax, [r12 + Bytes.len]
    mov [rel frame_patch], eax
    mov rdi, r12
    xor esi, esi
    call put32
    add rsp, 8
    pop r12
    pop rbx
    ret

; static void finish_frame(void): the frame size into the prologue's `sub rsp`
finish_frame:
    sub rsp, 8
    mov edi, [rel fmax]
    add edi, [rel out_max]
    mov esi, 16
    call align_up
    movsxd rcx, dword [rel frame_patch]
    add rcx, [rel segs + SEG_CODE * Bytes_size + Bytes.d]
    mov [rcx], eax
    add rsp, 8
    ret

; static void begin_function(Func *f)
begin_function:
    sub rsp, 8
    mov [rel fn], rdi
    xor eax, eax
    mov [rel fdepth], eax
    mov [rel fmax], eax
    mov [rel out_max], eax
    mov [rel scope], rax
    NEWLABEL
    mov [rel ret_label], eax
    NEWLABEL
    mov [rel top_label], eax
    mov dword [rel stubs + Vec.len], 0
    lea rdi, [rel reg_of]
    xor esi, esi
    mov edx, PMap_size
    call memset
    mov dword [rel n_saved], 0
    mov dword [rel n_fregs], 0
    add rsp, 8
    ret

; static void bind_args(Func *f, bool in_frame_vars): store the incoming arguments
; and give each its location
;   rbx = f, r12 = the InArgs, r13d = i, r14 = the InArg, r15d = slot; the frame:
%define ia_ rsp+LOC             ; InArgs
%define ng_ rsp+LOC+16
%define nx_ rsp+LOC+20
%define ns_ rsp+LOC+24
%define x_ rsp+LOC+28           ; int: a float argument
%define rv_ rsp+LOC+32          ; VL
%define l_ rsp+LOC+64           ; VL
bind_args:
    GENTER 96
    mov rbx, rdi
    lea rdi, [ia_]
    mov rsi, rbx
    call in_args
    xor eax, eax
    mov [ng_], eax
    mov [nx_], eax
    mov [ns_], eax
    xor r13d, r13d
.arg:
    cmp r13d, [ia_ + Vec.len]
    jge .done
    imul r14, r13, InArg_size
    add r14, [ia_ + Vec.data]
    xor eax, eax
    cmp dword [r14 + InArg.cls], VC_INT
    setne al
    mov [x_], eax
    ; a parameter kept in a register, coming in a register: moved there directly
    cmp dword [r14 + InArg.what], IN_PARAM
    jne .slot
    mov rax, [r14 + InArg.v]
    cmp byte [rax + CVar.is_ref], 0
    jne .slot
    mov rdi, [rax + CVar.type]
    call vc_of
    cmp eax, VC_AGG
    je .slot
    call .in_reg
    jge .slot
    mov rdi, [r14 + InArg.v]
    lea rsi, [rv_]
    call var_reg
    test eax, eax
    je .slot
    cmp dword [x_], 0
    je .direct_gpr
    mov esi, [nx_]
    inc dword [nx_]
    E x_movf_rr, [rv_ + VL.reg], esi
    jmp .direct_set
.direct_gpr:
    mov eax, [ng_]
    inc dword [ng_]
    lea rcx, [rel gpr_args]
    E x_mov_rr, [rv_ + VL.reg], [rcx + rax*4]
.direct_set:
    mov rdi, [r14 + InArg.v]
    lea rsi, [rv_]
    call set_var
    jmp .next
.slot:
    call .in_reg
    jge .on_stack
    mov edi, 8
    mov esi, 8
    call tmp
    mov r15d, eax
    cmp dword [x_], 0
    je .slot_gpr
    mov ecx, [nx_]
    inc dword [nx_]
    XMOVFMR_B G_RBP, r15d, ecx, 0
    jmp .what
.slot_gpr:
    mov eax, [ng_]
    inc dword [ng_]
    lea rcx, [rel gpr_args]
    mov ecx, [rcx + rax*4]
    XSTORE_B G_RBP, r15d, ecx, 8
    jmp .what
.on_stack:
    mov eax, [ns_]
    inc dword [ns_]
    lea r15d, [rax*8 + 16]
.what:
    mov eax, [r14 + InArg.what]
    cmp eax, IN_SRET
    je .sret
    cmp eax, IN_SELF
    je .self
    cmp eax, IN_THIS
    je .this
    ; a parameter
    mov rax, [r14 + InArg.v]
    cmp byte [rax + CVar.is_ref], 0
    jne .ind
    mov rdi, [rax + CVar.type]
    call vc_of
    cmp eax, VC_AGG
    je .ind
    mov rdi, [r14 + InArg.v]
    lea rsi, [rv_]
    call var_reg
    test eax, eax
    je .frame
    LFRAME rsp + LOC + 64, r15d
    mov rax, [r14 + InArg.v]
    lea rdi, [l_]
    mov rsi, [rax + CVar.type]
    call load_v
    mov rax, [r14 + InArg.v]
    lea rdi, [rv_]
    mov rsi, [rax + CVar.type]
    call store_v
    mov rdi, [r14 + InArg.v]
    lea rsi, [rv_]
    call set_var
    jmp .next
.frame:
    LFRAME rsp + LOC + 64, r15d
    jmp .set
.ind:
    LIND rsp + LOC + 64, r15d, 0
.set:
    mov rdi, [r14 + InArg.v]
    lea rsi, [l_]
    call set_var
    jmp .next
.sret:
    mov [rel sret_slot], r15d
    jmp .next
.self:
    mov [rel self_slot], r15d
    jmp .next
.this:
    mov rax, [rbx + Func.owner]
    cmp dword [rax + Type.kind], TY_STRUCT
    je .ind
    jmp .frame
.next:
    inc r13d
    jmp .arg
.done:
    GLEAVE
; .in_reg: flags of (x ? nx : ng) against (x ? 8 : 6): jl = it comes in a register
.in_reg:
    cmp dword [rsp + 8 + LOC + 28], 0
    je .in_gpr
    cmp dword [rsp + 8 + LOC + 20], 8
    ret
.in_gpr:
    cmp dword [rsp + 8 + LOC + 16], 6
    ret

; static void epilogue(void): the return path, the cold code, the frame size
epilogue:
    sub rsp, 8
    BIND [rel ret_label]
    mov rdi, [rel fn]
    test rdi, rdi
    je .regs
    call ret_in_mem
    test eax, eax
    je .regs
    XLOAD_B G_RAX, G_RBP, [rel sret_slot], 8, 0
.regs:
    call restore_regs
    call x_leave
    call x_ret
    call emit_stubs
    call finish_frame
    add rsp, 8
    ret

; static void gen_collect(CStmt **ss, int n, VarVec *out): a generator's local variables
;   rbx = ss, r12d = n, r13 = out, r14d = i, r15 = the statement
gen_collect:
    GENTER 0
    mov rbx, rdi
    mov r12d, esi
    mov r13, rdx
    xor r14d, r14d
.stmt:
    cmp r14d, r12d
    jge .done
    mov r15, [rbx + r14*8]
    cmp dword [r15 + CStmt.kind], CS_LET
    jne .block
    mov rax, [r15 + CStmt.var]
    mov rcx, [rax + CVar.type]
    test rcx, rcx
    je .block
    cmp dword [rcx + Type.kind], TY_ERROR
    je .block
    cmp rcx, [rel t_void]
    je .block
    mov rdi, r13
    mov esi, 8
    call vslot
    mov rcx, [r15 + CStmt.var]
    mov [rax], rcx
.block:
    cmp dword [r15 + CStmt.kind], CS_EXPR
    jne .nested
    mov rax, [r15 + CStmt.e]
    cmp dword [rax + CExpr.kind], CE_BLOCK
    jne .nested
    cmp qword [rax + CExpr.a], 0
    jne .nested
    mov rdi, [rax + CExpr.stmts]
    mov esi, [rax + CExpr.nstmts]
    mov rdx, r13
    call gen_collect
.nested:
    mov rdi, [r15 + CStmt.body]
    mov esi, [r15 + CStmt.nbody]
    mov rdx, r13
    call gen_collect
    mov rdi, [r15 + CStmt.els]
    mov esi, [r15 + CStmt.nels]
    mov rdx, r13
    call gen_collect
    mov rdi, [r15 + CStmt.step]
    mov esi, [r15 + CStmt.nstep]
    mov rdx, r13
    call gen_collect
    inc r14d
    jmp .stmt
.done:
    GLEAVE

; static void emit_generator(Func *f): generators: the function makes the saved state
; and hands back the stream; the body becomes a function that continues from where
; the last `yield` left off; and dropping an unfinished stream releases whatever was
; alive at that `yield`.
;   rbx = f, r12d = pos, r13 = the owner type (or NULL), r14d = i, r15 = scratch; the frame:
%define resume_ rsp+LOC
%define drop_ rsp+LOC+4
%define this_off_ rsp+LOC+8
%define fsize_ rsp+LOC+12
%define poff_ rsp+LOC+16        ; int *
%define loff_ rsp+LOC+24        ; int *
%define locals_ rsp+LOC+32      ; VarVec
%define start_ rsp+LOC+48       ; VEC(RV): what is alive at the start
%define a_ rsp+LOC+64           ; Args
%define g_ rsp+LOC+80           ; VL
%define p_ rsp+LOC+112          ; VL
%define q_ rsp+LOC+144          ; VL
%define dispatch_ rsp+LOC+176
%define body_ rsp+LOC+180
%define done_ rsp+LOC+184
%define next_ rsp+LOC+188
%define ys_ rsp+LOC+192         ; YieldPt *
%define nys_ rsp+LOC+200        ; int
emit_generator:
    GENTER 208
    mov rbx, rdi
    NEWLABEL
    mov [resume_], eax
    NEWLABEL
    mov [drop_], eax
    ; the saved state: header, then `this`, the parameters, the locals
    mov r12d, CSN_GEN_HDR
    mov dword [this_off_], -1
    xor r13d, r13d
    cmp qword [rbx + Func.this_var], 0
    je .params
    mov r13, [rbx + Func.owner]
    mov rdi, r13
    call tl
    mov r15, rax
    mov edi, r12d
    mov esi, [r15 + TL.align]
    call align_up
    mov [this_off_], eax
    add eax, [r15 + TL.size]
    mov r12d, eax
.params:
    movsxd rdi, dword [rbx + Func.nparams]
    lea rdi, [rdi*4 + 4]
    call xalloc
    mov [poff_], rax
    xor r14d, r14d
.param_off:
    cmp r14d, [rbx + Func.nparams]
    jge .locals
    mov rax, [rbx + Func.params]
    mov rax, [rax + r14*8]
    mov rdi, [rax + CVar.type]
    call tl
    mov r15, rax
    mov edi, r12d
    mov esi, [r15 + TL.align]
    call align_up
    mov rcx, [poff_]
    mov [rcx + r14*4], eax
    add eax, [r15 + TL.size]
    mov r12d, eax
    inc r14d
    jmp .param_off
.locals:
    mov qword [locals_], 0
    mov qword [locals_ + 8], 0
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    lea rdx, [locals_]
    call gen_collect
    movsxd rdi, dword [locals_ + Vec.len]
    lea rdi, [rdi*4 + 4]
    call xalloc
    mov [loff_], rax
    xor r14d, r14d
.local_off:
    cmp r14d, [locals_ + Vec.len]
    jge .sized
    mov rax, [locals_ + Vec.data]
    mov rax, [rax + r14*8]
    mov rdi, [rax + CVar.type]
    call tl
    mov r15, rax
    mov edi, r12d
    mov esi, [r15 + TL.align]
    call align_up
    mov rcx, [loff_]
    mov [rcx + r14*4], eax
    add eax, [r15 + TL.size]
    mov r12d, eax
    inc r14d
    jmp .local_off
.sized:
    mov edi, r12d
    mov esi, 8
    call align_up
    mov [fsize_], eax

    ; the function that makes the stream
    mov rdi, rbx
    call find_unique_locals
    mov rdi, rbx
    call begin_function
    mov rdi, rbx
    call func_label
    mov edi, eax
    call prologue
    mov rdi, rbx
    xor esi, esi
    call bind_args
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    lea rdi, [a_]
    movsxd rsi, dword [fsize_]
    call arg_imm
    lea rdi, [a_]
    mov esi, [resume_]
    call arg_lab
    lea rdi, [a_]
    mov esi, [drop_]
    call arg_lab
    CALL_RT "csn_gen_new", a_, 0
    lea rdi, [g_]
    call tmp8
    XSTORE_B G_RBP, [g_ + VL.off], G_RAX, 8
    test r13, r13
    je .copy_params
    lea rdi, [p_]
    mov rsi, [rbx + Func.this_var]
    call var_loc
    mov eax, [g_ + VL.off]
    mov ecx, [this_off_]
    LIND rsp + LOC + 144, eax, ecx
    lea rdi, [q_]
    lea rsi, [p_]
    mov rdx, r13
    call copy_loc
    cmp dword [r13 + Type.kind], TY_STRUCT
    jne .copy_params
    ; works on its own copy of the struct
    lea rdi, [q_]
    mov rsi, r13
    call retain_at
.copy_params:
    xor r14d, r14d
.copy_param:
    cmp r14d, [rbx + Func.nparams]
    jge .made
    mov rax, [rbx + Func.params]
    lea rdi, [p_]
    mov rsi, [rax + r14*8]
    call var_loc
    mov rcx, [poff_]
    mov ecx, [rcx + r14*4]
    mov eax, [g_ + VL.off]
    LIND rsp + LOC + 144, eax, ecx
    mov rax, [rbx + Func.params]
    mov rax, [rax + r14*8]
    lea rdi, [q_]
    lea rsi, [p_]
    mov rdx, [rax + CVar.type]
    call copy_loc
    inc r14d
    jmp .copy_param
.made:
    XLOAD_B G_RAX, G_RBP, [g_ + VL.off], 8, 0
    mov qword [rel fn], 0
    call epilogue

    ; the body
    mov rdi, rbx
    call begin_function
    mov edi, [resume_]
    call prologue
    mov edi, 8
    mov esi, 8
    call tmp
    LFRAME rel gen_slot, eax
    mov edi, 8
    mov esi, 8
    call tmp
    LFRAME rel out_slot, eax
    XSTORE_B G_RBP, [rel gen_slot + VL.off], G_RDI, 8
    XSTORE_B G_RBP, [rel out_slot + VL.off], G_RSI, 8
    mov edi, 2
    call push_sc
    test r13, r13
    je .bind_params
    mov eax, [rel gen_slot + VL.off]
    mov ecx, [this_off_]
    LIND rsp + LOC + 144, eax, ecx
    mov rdi, [rbx + Func.this_var]
    lea rsi, [q_]
    call set_var
    lea rdi, [q_]
    mov rsi, r13
    call sc_add
.bind_params:
    xor r14d, r14d
.bind_param:
    cmp r14d, [rbx + Func.nparams]
    jge .bind_locals
    mov rcx, [poff_]
    mov ecx, [rcx + r14*4]
    mov eax, [rel gen_slot + VL.off]
    LIND rsp + LOC + 144, eax, ecx
    mov rax, [rbx + Func.params]
    mov rdi, [rax + r14*8]
    lea rsi, [q_]
    call set_var
    mov rax, [rbx + Func.params]
    mov rax, [rax + r14*8]
    lea rdi, [q_]
    mov rsi, [rax + CVar.type]
    call sc_add
    inc r14d
    jmp .bind_param
.bind_locals:
    xor r14d, r14d
.bind_local:
    cmp r14d, [locals_ + Vec.len]
    jge .start_live
    mov rcx, [loff_]
    mov ecx, [rcx + r14*4]
    mov eax, [rel gen_slot + VL.off]
    LIND rsp + LOC + 144, eax, ecx
    mov rax, [locals_ + Vec.data]
    mov rdi, [rax + r14*8]
    lea rsi, [q_]
    call set_var
    inc r14d
    jmp .bind_local
.start_live:
    mov qword [start_], 0
    mov qword [start_ + 8], 0
    mov r15, [rel scope]
    mov r14d, [r15 + Sc.vars + Vec.len]
.live:
    dec r14d
    js .live_done
    imul rsi, r14, RV_size
    add rsi, [r15 + Sc.vars + Vec.data]
    lea rdi, [start_]
    mov rdx, [rsi + RV.t]
    call rv_push
    jmp .live
.live_done:
    mov dword [rel gen_nyields], 0
    mov dword [rel yields + Vec.len], 0
    ; int st = g->state; g->state = -2; then go to where it left off
    lea rdi, [p_]                     ; stv
    call tmp8
    XLOAD_B G_R11, G_RBP, [rel gen_slot + VL.off], 8, 0
    XLOAD_B G_RAX, G_R11, CSN_GEN_STATE, 4, 1
    XSTORE_B G_RBP, [p_ + VL.off], G_RAX, 8
    XMOVMI_B G_R11, CSN_GEN_STATE, -2, 4
    NEWLABEL
    mov [dispatch_], eax
    NEWLABEL
    mov [body_], eax
    E x_jmp, [dispatch_]
    BIND [body_]
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    call st_list
    mov rdi, [rel scope]
    call release_sc
    XLOAD_B G_R11, G_RBP, [rel gen_slot + VL.off], 8, 0
    XMOVMI_B G_R11, CSN_GEN_STATE, -1, 4
    MOVRI G_RAX, 0
    E x_jmp, [rel ret_label]
    BIND [dispatch_]
    XLOAD_B G_RAX, G_RBP, [p_ + VL.off], 8, 0
    E x_test_rr, G_RAX, G_RAX
    E x_jcc, CC_E, [body_]
    xor r14d, r14d
.dispatch:
    cmp r14d, [rel yields + Vec.len]
    jge .dispatched
    lea eax, [r14 + 1]
    ALURI ALU_CMP, G_RAX, rax
    imul rax, r14, YieldPt_size
    add rax, [rel yields + Vec.data]
    E x_jcc, CC_E, [rax + YieldPt.label]
    inc r14d
    jmp .dispatch
.dispatched:
    XLOAD_B G_R11, G_RBP, [rel gen_slot + VL.off], 8, 0
    XSTORE_B G_R11, CSN_GEN_STATE, G_RAX, 4
    MOVRI G_RAX, 0
    xor edi, edi
    call pop_sc
    call epilogue

    ; dropping an unfinished stream
    mov rax, [rel yields + Vec.data]
    mov [ys_], rax
    mov eax, [rel yields + Vec.len]
    mov [nys_], eax
    mov rdi, rbx
    call begin_function
    mov qword [rel fn], 0
    mov edi, [drop_]
    call prologue
    mov edi, 8
    mov esi, 8
    call tmp
    mov r15d, eax                     ; g2
    cmp eax, [rel gen_slot + VL.off]
    je .g2_ok
    FATAL "internal error: native code generator: generator state slot"
.g2_ok:
    XSTORE_B G_RBP, r15d, G_RDI, 8
    NEWLABEL
    mov [done_], eax
    xor r14d, r14d
.drop_case:
    cmp r14d, [nys_]
    jg .drop_done
    NEWLABEL
    mov [next_], eax
    XLOAD_B G_R11, G_RBP, r15d, 8, 0
    XLOAD_B G_RAX, G_R11, CSN_GEN_STATE, 4, 1
    ALURI ALU_CMP, G_RAX, r14
    E x_jcc, CC_NE, [next_]
    lea r12, [start_]                 ; the values alive at the start, or at yield k
    test r14d, r14d
    je .release
    lea eax, [r14 - 1]
    imul r12, rax, YieldPt_size
    add r12, [ys_]
    add r12, YieldPt.live
.release:
    xor r13d, r13d
.release_one:
    cmp r13d, [r12 + Vec.len]
    jge .released
    imul rdi, r13, RV_size
    add rdi, [r12 + Vec.data]
    mov rsi, [rdi + RV.t]
    call release_at
    inc r13d
    jmp .release_one
.released:
    E x_jmp, [done_]
    BIND [next_]
    inc r14d
    jmp .drop_case
.drop_done:
    BIND [done_]
    call epilogue
    GLEAVE

; static void emit_func(Func *f): one function's code
;   rbx = f, r12 = its CloInfo, r13d = i, r14 = scratch, [p_], [l_] = locations
%define p_ rsp+LOC
%define l_ rsp+LOC+32
emit_func:
    GENTER 64
    mov rbx, rdi
    call func_label
    mov r13d, eax
    lea rdi, [rel code_map]
    mov esi, MapEnt_size
    call vslot
    mov [rax + MapEnt.label], r13d
    mov rcx, [rbx + Func.cname]
    mov [rax + MapEnt.name], rcx
    cmp byte [rbx + Func.is_generator], 0
    je .plain
    mov rdi, rbx
    call emit_generator
    jmp .out
.plain:
    mov rdi, rbx
    call find_unique_locals
    mov rdi, rbx
    call begin_function
    mov rdi, rbx
    call func_label
    mov edi, eax
    call prologue
    mov rdi, rbx
    call alloc_regs
    mov rdi, rbx
    xor esi, esi
    call bind_args
    mov edi, 2
    call push_sc
    cmp byte [rbx + Func.is_lambda], 0
    je .this
    mov rdi, rbx
    call clo_info
    mov r12, rax
    xor r13d, r13d
.capture:
    cmp r13d, [rbx + Func.ncaptures]
    jge .seen
    mov rax, [rbx + Func.captures]
    mov r14, [rax + r13*8]
    mov rax, [r12 + CloInfo.off]
    mov r15d, [rax + r13*4]
    cmp byte [r14 + CVar.is_ref], 0
    je .capture_value
    ; the closure holds the variable's address
    lea rdi, [p_]
    call tmp8
    XLOAD_B G_RAX, G_RBP, [rel self_slot], 8, 0
    XLOAD_B G_RAX, G_RAX, r15d, 8, 0
    XSTORE_B G_RBP, [p_ + VL.off], G_RAX, 8
    mov eax, [p_ + VL.off]
    LIND rsp + LOC + 32, eax, 0
    jmp .capture_set
.capture_value:
    mov eax, [rel self_slot]
    LIND rsp + LOC + 32, eax, r15d
.capture_set:
    mov rdi, r14
    lea rsi, [l_]
    call set_var
    inc r13d
    jmp .capture
.seen:
    mov rax, [rel lambdas_seen + Vec.data]
    mov ecx, [rel lambdas_seen + Vec.len]
.seen_look:
    dec ecx
    js .seen_add
    cmp [rax + rcx*8], rbx
    je .this
    jmp .seen_look
.seen_add:
    lea rdi, [rel lambdas_seen]
    mov esi, 8
    call vslot
    mov [rax], rbx
.this:
    mov rax, [rbx + Func.this_var]
    test rax, rax
    je .params
    mov rcx, [rbx + Func.owner]
    cmp dword [rcx + Type.kind], TY_CLASS
    jne .params
    cmp byte [rbx + Func.is_ctor], 0
    jne .params
    lea rdi, [l_]
    mov rsi, rax
    call var_loc
    lea rdi, [l_]
    mov rsi, [rbx + Func.owner]
    call sc_add
.params:
    xor r13d, r13d
.param:
    cmp r13d, [rbx + Func.nparams]
    jge .uniques
    mov rax, [rbx + Func.params]
    mov r14, [rax + r13*8]
    cmp byte [r14 + CVar.is_ref], 0
    jne .param_next
    lea rdi, [l_]
    mov rsi, r14
    call var_loc
    lea rdi, [l_]
    mov rsi, [r14 + CVar.type]
    call sc_add
.param_next:
    inc r13d
    jmp .param
.uniques:
    xor r13d, r13d
.unique:
    cmp r13d, [rbx + Func.nparams]
    jge .body
    mov rax, [rbx + Func.params]
    mov r14, [rax + r13*8]
    cmp byte [r14 + CVar.is_ref], 0
    je .unique_next
    cmp byte [r14 + CVar.unique], 0
    je .unique_next
    mov rax, [r14 + CVar.type]
    cmp dword [rax + Type.kind], TY_LIST
    jne .unique_next
    lea rdi, [l_]
    mov rsi, r14
    call var_loc
    lea rdi, [l_]
    mov rsi, [r14 + CVar.type]
    call list_unique
.unique_next:
    inc r13d
    jmp .unique
.body:
    BIND [rel top_label]
    mov rdi, [rbx + Func.body]
    mov esi, [rbx + Func.nbody]
    call st_list
    cmp byte [rbx + Func.is_ctor], 0
    jne .release
    mov rax, [rbx + Func.ret]
    cmp rax, [rel t_void]
    je .release
    MOVRI G_RDI, -1
    X_CALL_RT "csn_unreachable"
    jmp .pop
.release:
    mov rdi, [rel scope]
    call release_sc
.pop:
    xor edi, edi
    call pop_sc
    call epilogue
.out:
    GLEAVE

; static int forwarder_at(int l, Func *target, int mode): a function with the closure
; calling convention (self first) at label l that calls `target` (mode 0, for a named
; function used as a value), or a struct method reached through an interface box
; (mode 1: the box comes first; the method gets a pointer to the struct inside it,
; and the box is released afterwards).
;   rbx = target, r12d = mode, r13d = i / k, r14 = slots[], r15 = the InArg; the frame:
%define l__ rsp+LOC
%define saved_ rsp+LOC+8        ; Func *
%define ia_ rsp+LOC+16          ; InArgs
%define in_ rsp+LOC+32          ; InArgs
%define out_ rsp+LOC+48         ; Args
%define ng_ rsp+LOC+64
%define nx_ rsp+LOC+68
%define ns_ rsp+LOC+72
%define box_ rsp+LOC+76
%define p_ rsp+LOC+80           ; VL
%define save_ rsp+LOC+112       ; VL
%define k2_ rsp+LOC+144
forwarder_at:
    GENTER 160
    mov [l__], edi
    mov rbx, rsi
    mov r12d, edx
    mov rax, [rel fn]
    mov [saved_], rax
    mov rdi, rbx
    call begin_function
    mov qword [rel fn], 0
    mov edi, [l__]
    call prologue
    lea rdi, [ia_]
    mov rsi, rbx
    call in_args
    ; incoming: [sret] self/box, then the target's arguments (without `this` in mode 1)
    mov qword [in_], 0
    mov qword [in_ + 8], 0
    xor r13d, r13d
    mov rdi, rbx
    call ret_in_mem
    test eax, eax
    je .first
    mov rsi, [ia_ + Vec.data]
    call .push_in
    inc r13d
.first:
    lea rdi, [in_]
    mov esi, InArg_size
    call vslot
    mov dword [rax + InArg.cls], VC_INT
    mov qword [rax + InArg.v], 0
    mov dword [rax + InArg.what], IN_SELF
    cmp r12d, 1
    jne .rest
    inc r13d                          ; the target's `this` is the box's content
.rest:
    cmp r13d, [ia_ + Vec.len]
    jge .slots
    imul rsi, r13, InArg_size
    add rsi, [ia_ + Vec.data]
    call .push_in
    inc r13d
    jmp .rest
.slots:
    xor eax, eax
    mov [ng_], eax
    mov [nx_], eax
    mov [ns_], eax
    mov [box_], eax
    movsxd rdi, dword [in_ + Vec.len]
    lea rdi, [rdi*4 + 4]
    call xalloc
    mov r14, rax
    xor r13d, r13d
.slot:
    cmp r13d, [in_ + Vec.len]
    jge .args
    imul r15, r13, InArg_size
    add r15, [in_ + Vec.data]
    cmp dword [r15 + InArg.cls], VC_INT
    je .slot_int
    cmp dword [nx_], 8
    jge .slot_stack
    mov edi, 8
    mov esi, 8
    call tmp
    mov [r14 + r13*4], eax
    mov ecx, [nx_]
    inc dword [nx_]
    XMOVFMR_B G_RBP, eax, ecx, 0
    jmp .slot_next
.slot_int:
    cmp dword [ng_], 6
    jge .slot_stack
    mov edi, 8
    mov esi, 8
    call tmp
    mov [r14 + r13*4], eax
    mov ecx, [ng_]
    inc dword [ng_]
    lea rdx, [rel gpr_args]
    mov ecx, [rdx + rcx*4]
    XSTORE_B G_RBP, eax, ecx, 8
    jmp .slot_next
.slot_stack:
    mov eax, [ns_]
    inc dword [ns_]
    lea eax, [rax*8 + 16]
    mov [r14 + r13*4], eax
.slot_next:
    inc r13d
    jmp .slot
.args:
    mov qword [out_], 0
    mov qword [out_ + 8], 0
    xor r13d, r13d
.arg:
    cmp r13d, [in_ + Vec.len]
    jge .call
    imul r15, r13, InArg_size
    add r15, [in_ + Vec.data]
    mov eax, [r14 + r13*4]
    LFRAME rsp + LOC + 80, eax
    cmp dword [r15 + InArg.what], IN_SELF
    jne .arg_push
    test r12d, r12d
    je .arg_next
    mov eax, [r14 + r13*4]
    mov [box_], eax
    lea rdi, [p_]
    call tmp8
    mov eax, [r14 + r13*4]
    XLOAD_B G_RAX, G_RBP, eax, 8, 0
    XLEA_B G_RAX, G_RAX, CSN_OBJ_HDR
    XSTORE_B G_RBP, [p_ + VL.off], G_RAX, 8
.arg_push:
    lea rdi, [out_]
    mov esi, [r15 + InArg.cls]
    lea rdx, [p_]
    xor ecx, ecx
    call arg_flt                      ; { cls, src, false, NULL }
.arg_next:
    inc r13d
    jmp .arg
.call:
    mov rdi, rbx
    call func_label
    lea rdi, [out_]
    mov esi, eax
    xor edx, edx
    call do_call
    cmp r12d, 1
    jne .ret
    mov rdi, [rbx + Func.ret]
    call vc_of
    mov [k2_], eax
    VLZERO rsp + LOC + 112
    mov eax, [k2_]
    cmp eax, VC_AGG
    je .save_ptr
    cmp eax, VC_VOID
    je .release
    lea rdi, [save_]
    mov rsi, [rbx + Func.ret]
    call save_v
    jmp .release
.save_ptr:
    lea rdi, [save_]
    call tmp8
    XSTORE_B G_RBP, [save_ + VL.off], G_RAX, 8
.release:
    XLOAD_B G_RAX, G_RBP, [box_], 8, 0
    mov rdi, [rbx + Func.owner]
    call release_rax
    mov eax, [k2_]
    cmp eax, VC_AGG
    je .load_ptr
    cmp eax, VC_VOID
    je .ret
    lea rdi, [save_]
    mov rsi, [rbx + Func.ret]
    call load_v
    jmp .ret
.load_ptr:
    XLOAD_B G_RAX, G_RBP, [save_ + VL.off], 8, 0
.ret:
    BIND [rel ret_label]
    call x_leave
    call x_ret
    call finish_frame
    mov rax, [saved_]
    mov [rel fn], rax
    mov eax, [l__]
    GLEAVE
; .push_in: append the InArg at rsi to in   (on forwarder_at's frame, 8 bytes up)
.push_in:
    push rsi
    lea rdi, [rsp + 16 + LOC + 32]
    mov esi, InArg_size
    call vslot
    pop rsi
    mov ecx, [rsi + InArg.cls]
    mov [rax + InArg.cls], ecx
    mov rcx, [rsi + InArg.v]
    mov [rax + InArg.v], rcx
    mov ecx, [rsi + InArg.what]
    mov [rax + InArg.what], ecx
    ret

; int box_thunk(Func *impl): the forwarder that calls a struct's method for an
; interface box (generated now: we are between functions)
;   rbx = impl, r12 = the int holding its label
box_thunk:
    push rbx
    push r12
    sub rsp, 8
    mov rbx, rdi
    lea rdi, [rel box_thunks]
    mov rsi, rbx
    call pmap_get
    test rax, rax
    jne .have
    mov edi, 4
    call xalloc
    mov r12, rax
    NEWLABEL
    mov edi, eax
    mov rsi, rbx
    mov edx, 1
    call forwarder_at
    mov [r12], eax
    lea rdi, [rel box_thunks]
    mov rsi, rbx
    mov rdx, r12
    call pmap_put
    mov rax, r12
.have:
    mov eax, [rax]
    add rsp, 8
    pop r12
    pop rbx
    ret

; ======================================================================== the program

; static int emit_entry(void): the function the run time calls: the globals'
; initializer, then main (with the arguments as a list of strings when it takes them)
;   ebx = its label, [a_] = Args, [t_] = a slot
%define a_ rsp+LOC
%define t_ rsp+LOC+16
emit_entry:
    GENTER 48
    NEWLABEL
    mov ebx, eax
    xor edi, edi
    call begin_function
    mov qword [rel fn], 0
    mov edi, ebx
    call prologue
    mov rdi, [rel init_func]
    call func_label
    mov edi, eax
    call xcall
    mov r12, [rel main_func]
    test r12, r12
    je .no_main
    mov qword [a_], 0
    mov qword [a_ + 8], 0
    cmp dword [r12 + Func.nparams], 0
    je .call
    mov rdi, [rel t_string]
    call td_label
    lea rdi, [a_]
    mov esi, eax
    call arg_lab
    CALL_RT "csn_args", a_, 0
    lea rdi, [t_]
    call tmp8
    XSTORE_B G_RBP, [t_ + VL.off], G_RAX, 8
    mov dword [a_ + Vec.len], 0
    lea rdi, [a_]
    lea rsi, [t_]
    call arg_word
.call:
    mov rdi, r12
    call func_label
    lea rdi, [a_]
    mov esi, eax
    xor edx, edx
    call do_call
    mov rax, [r12 + Func.ret]
    cmp rax, [rel t_void]
    jne .ret
.no_main:
    MOVRI G_RAX, 0
.ret:
    BIND [rel ret_label]
    call x_leave
    call x_ret
    call finish_frame
    mov eax, ebx
    GLEAVE

; static void check_foreign(void): programs with foreign code need the C backend
;   rbx = i, r12 = the module / function, r13d = k
check_foreign:
    GENTER 0
    xor ebx, ebx
.module:
    cmp ebx, [rel modules + ModuleList.len]
    jge .funcs
    mov rax, [rel modules + ModuleList.data]
    mov r12, [rax + rbx*8]
    xor r13d, r13d
.import:
    cmp r13d, [r12 + Module.nimports]
    jge .module_next
    imul r14, r13, ImportDecl_size
    add r14, [r12 + Module.imports]
    cmp dword [r14 + ImportDecl.foreign], 0
    je .import_next
    mov rdi, [r14 + ImportDecl.loc]
    mov esi, [r14 + ImportDecl.loc + 8]
    lea rdx, [rel foreign_msg]
    xor eax, eax
    call error_at
.import_next:
    inc r13d
    jmp .import
.module_next:
    inc ebx
    jmp .module
.funcs:
    xor ebx, ebx
.func:
    cmp ebx, [rel all_funcs + Vec.len]
    jge .check
    mov rax, [rel all_funcs + Vec.data]
    mov r12, [rax + rbx*8]
    mov rax, [r12 + Func.decl]
    test rax, rax
    je .func_next
    cmp dword [rax + FuncDecl.foreign], 0
    je .func_next
    cmp dword [r12 + Func.state], 2
    jne .func_next
    mov rdi, [rax + FuncDecl.loc]
    mov esi, [rax + FuncDecl.loc + 8]
    lea rdx, [rel foreign_msg]
    xor eax, eax
    call error_at
.func_next:
    inc ebx
    jmp .func
.check:
    cmp dword [rel error_count], 0
    je .done
    mov edi, 1
    call exit
.done:
    GLEAVE

section .rodata
foreign_msg:    db "foreign code needs `--backend c`: the native code generator cannot link it", 0
map_head_fmt:   db "%llx code %llx ro %llx data", 10, 0
map_line_fmt:   db "%llx %s", 10, 0
map_env:        db "CSAFE_NATIVE_MAP", 0
map_mode:       db "w", 0
section .text

; void x64_build(const char *out): generate the whole program and write the executable
;   rbx = out, r12d = i, r13 = scratch, r14d = the entry label, r15d = the location table's
;   label; [names_] = cstr labels of the source paths
%define names_ rsp+LOC
x64_build:
    GENTER 16
    mov rbx, rdi
    call check_foreign
    xor r12d, r12d
.func:
    cmp r12d, [rel all_funcs + Vec.len]
    jge .init
    mov rax, [rel all_funcs + Vec.data]
    mov rdi, [rax + r12*8]
    cmp dword [rdi + Func.state], 2
    jne .func_next
    mov rax, [rdi + Func.decl]
    test rax, rax
    je .emit
    cmp dword [rax + FuncDecl.foreign], 0
    jne .func_next
.emit:
    call emit_func
.func_next:
    inc r12d
    jmp .func
.init:
    mov rdi, [rel init_func]
    call emit_func
    call emit_entry
    mov r14d, eax
    xor r12d, r12d
.pending:
    cmp r12d, [rel pending + Vec.len]
    jge .tables
    imul r13, r12, Pending_size
    add r13, [rel pending + Vec.data]
    cmp dword [r13 + Pending.kind], 2
    jne .forwarder
    mov edi, [r13 + Pending.label]
    mov esi, [r13 + Pending.rec]
    call rec_drop_thunk_at
    jmp .pending_next
.forwarder:
    mov edi, [r13 + Pending.label]
    mov rsi, [r13 + Pending.f]
    mov edx, [r13 + Pending.kind]
    call forwarder_at
.pending_next:
    inc r12d
    jmp .pending
.tables:
    ; per-type tables (they can bring in more code: interface boxes)
    call emit_type_tables
    ; the location table used by stops
    movsxd rdi, dword [rel locs + Vec.len]
    lea rdi, [rdi*4 + 4]
    call xalloc
    mov [names_], rax
    xor r12d, r12d
.name:
    cmp r12d, [rel locs + Vec.len]
    jge .names_done
    imul rax, r12, LocKey_size
    add rax, [rel locs + Vec.data]
    mov edi, [rax + LocKey.file]
    call src_path
    mov r13, rax
    mov rdi, rax
    call strlen
    mov rdi, r13
    mov esi, eax
    call cstr_label
    mov rcx, [names_]
    mov [rcx + r12*4], eax
    inc r12d
    jmp .name
.names_done:
    lea r13, [rel segs + SEG_RO * Bytes_size]
    mov rdi, r13
    mov esi, 16
    call bytes_align
    NEWLABEL
    mov r15d, eax
    mov edi, r15d
    mov esi, SEG_RO
    movsxd rdx, dword [r13 + Bytes.len]
    call bind_label_at
    xor r12d, r12d
.entry:
    cmp r12d, [rel locs + Vec.len]
    jge .entries_done
    mov rcx, [names_]
    mov edi, SEG_RO
    mov esi, [rcx + r12*4]
    call put_addr
    imul rax, r12, LocKey_size
    add rax, [rel locs + Vec.data]
    mov rdi, r13
    mov esi, [rax + LocKey.line]
    call put32
    imul rax, r12, LocKey_size
    add rax, [rel locs + Vec.data]
    mov rdi, r13
    mov esi, [rax + LocKey.col]
    call put32
    inc r12d
    jmp .entry
.entries_done:
    mov rdi, r13
    xor esi, esi
    call put64
    mov rdi, r13
    xor esi, esi
    call put64
    ; lay out the new segments above the image
    cmp dword [rel segs + SEG_DATA * Bytes_size + Bytes.len], 0
    jne .layout
    lea rdi, [rel segs + SEG_DATA * Bytes_size]
    xor esi, esi
    call put64
.layout:
    call rt_image_end
    add rax, 0x1fffff
    and rax, -0x200000
    add rax, 0x200000                 ; the code's base
    lea rcx, [rel seg_base]
    mov [rcx + SEG_CODE * 8], rax
    movsxd rdx, dword [rel segs + SEG_CODE * Bytes_size + Bytes.len]
    lea rax, [rax + rdx + 0xfff]
    and rax, -0x1000
    mov [rcx + SEG_RO * 8], rax
    movsxd rdx, dword [rel segs + SEG_RO * Bytes_size + Bytes.len]
    lea rax, [rax + rdx + 0xfff]
    and rax, -0x1000
    mov [rcx + SEG_DATA * 8], rax
    mov qword [rcx + SEG_ABS * 8], 0
    movsxd rdx, dword [rel segs + SEG_DATA * Bytes_size + Bytes.len]
    add rax, rdx
    mov rdx, 0x7fff0000
    cmp rax, rdx
    jbe .fits
    FATAL "the program is too big for the native code generator"
.fits:
    call apply_fixups
    mov edi, r14d
    call label_addr
    mov r14, rax
    mov edi, r15d
    call label_addr
    mov rdx, rax
    mov rdi, rbx
    mov rsi, r14
    call write_executable
    ; CSAFE_NATIVE_MAP=path: where each function went, for reading the machine code
    lea rdi, [rel map_env]
    call getenv
    test rax, rax
    je .done
    mov rdi, rax
    lea rsi, [rel map_mode]
    call fopen
    test rax, rax
    je .done
    mov r13, rax
    lea rax, [rel seg_base]
    mov rdi, r13
    lea rsi, [rel map_head_fmt]
    mov rdx, [rax + SEG_CODE * 8]
    mov rcx, [rax + SEG_RO * 8]
    mov r8, [rax + SEG_DATA * 8]
    xor eax, eax
    call fprintf
    xor r12d, r12d
.map:
    cmp r12d, [rel code_map + Vec.len]
    jge .map_done
    imul r14, r12, MapEnt_size
    add r14, [rel code_map + Vec.data]
    mov edi, [r14 + MapEnt.label]
    call label_addr
    mov rdi, r13
    lea rsi, [rel map_line_fmt]
    mov rdx, rax
    mov rcx, [r14 + MapEnt.name]
    xor eax, eax
    call fprintf
    inc r12d
    jmp .map
.map_done:
    mov rdi, r13
    call fclose
.done:
    GLEAVE

section .note.GNU-stack noexec
