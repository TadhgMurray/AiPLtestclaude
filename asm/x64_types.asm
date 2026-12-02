; x64_types.asm: the native code generator's value layouts and type tables (replaces
; src/x64_types.c; declarations in src/x64_gen.h): how values of each type are laid out
; in memory, literal data, and the per-type descriptors (csn_type, cs_class) that the
; run-time image reads.
;
; Calling convention: System V for everything exported. A Mem (20 bytes) is class
; MEMORY: it is passed by copying it to the outgoing argument area at [rsp] just before
; the call, so the functions that call the encoder reserve 32 bytes there (see MEMB).

%include "layouts.inc"
%include "x64.inc"
%include "macros.inc"

default rel
bits 64

extern xalloc, xgrow, intern
extern strlen, strcmp, memcmp
extern type_info, type_is_boxed_enum, type_opt_is_pointer, type_is_managed, type_is_number
extern t_int
extern segs
extern bytes_put, bytes_align, put8, put64
extern new_label, bind_label, bind_label_at, label_off, abs_label, fixup
extern x_mov_rr, x_mov_rr32, x_lea, x_lea_label, x_jmp
extern rt_sym
extern func_label, box_thunk

global pmap_get, pmap_put
global tl, is_agg, managed, has_cmp, td_label, cls_label
global strlit_label, cstr_label, const_label, put_addr
global record_td, rec_drop_thunk_at, enum_const_label, rt, emit_type_tables

; VEC(T) { T *data; int len; int cap; }, as the C macro in util.h lays it out.
%define Vec_data    0
%define Vec_len     8
%define Vec_cap     12

; File-local structure (private to x64_types.c): a literal and the label of its data.
;   typedef struct { const char *s; int len; int label; } StrEnt;
%define StrEnt_s     0
%define StrEnt_len   8
%define StrEnt_label 12
%define StrEnt_size  16

%define HASH_MUL    0x9E3779B97F4A7C15     ; the multiplier of the pointer hash of PMap

section .rodata
str_obj_drop:   db "csn_obj_drop", 0
str_obj_show:   db "csn_obj_show", 0
str_box_show:   db "csn_box_show", 0
str_g_retain:   db "csn_g_retain", 0
str_g_release:  db "csn_g_release", 0
str_g_eq:       db "csn_g_eq", 0
str_g_hash:     db "csn_g_hash", 0
str_g_show:     db "csn_g_show", 0
str_g_cmp:      db "csn_g_cmp", 0
str_rec_drop:   db "csn_rec_drop", 0
str_compare:    db "compare", 0

; The registers the first arguments of a call travel in, as the encoder numbers them:
;   static const int regs[] = { RDI, RSI, RDX, RCX, R8 };
thunk_regs:     dd REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8

; csn_type.kind of the types whose kind depends on nothing but the type's own kind:
; pairs (TyKind, CSN_*). Optionals and enums are decided in kind_of; anything not
; listed is CSN_I64.
kind_pairs:
    dd TY_BOOL, CSN_BOOL
    dd TY_I8, CSN_I8
    dd TY_I16, CSN_I16
    dd TY_I32, CSN_I32
    dd TY_INT, CSN_I64
    dd TY_U8, CSN_U8
    dd TY_U16, CSN_U16
    dd TY_U32, CSN_U32
    dd TY_U64, CSN_U64
    dd TY_FLOAT, CSN_F64
    dd TY_F32, CSN_F32
    dd TY_CHAR, CSN_CHAR
    dd TY_STRING, CSN_STR
    dd TY_LIST, CSN_LIST
    dd TY_MAP, CSN_MAP
    dd TY_SET, CSN_SET
    dd TY_FUNC, CSN_FUNC
    dd TY_STREAM, CSN_STREAM
    dd TY_MUTEX, CSN_MUTEX
    dd TY_ATOMIC, CSN_ATOMIC
    dd TY_WEAK, CSN_WEAK
    dd TY_RANGE, CSN_RANGE
    dd TY_TUPLE, CSN_TUPLE
    dd TY_STRUCT, CSN_STRUCT
    dd TY_CLASS, CSN_CLASS
    dd TY_INTERFACE, CSN_IFACE
kind_pairs_end:
%define NKIND_PAIRS  ((kind_pairs_end - kind_pairs) / 8)

section .bss
align 8
layouts:        resb PMap_size      ; static PMap layouts: Type * -> TL *
rt_syms:        resb PMap_size      ; static PMap syms (in sym): interned name -> int * label
strlits:        resq 2              ; static VEC(StrEnt) strlits: string values (CS_STRLIT layout)
cstrs:          resq 2              ; static VEC(StrEnt) cstrs: plain NUL-terminated bytes
td_queue:       resq 2              ; static TypeVec td_queue: types whose descriptor is to be written
cl_vals:        resq 2              ; static VEC(uint64_t) vals (in const_label)
cl_labs:        resq 2              ; static VEC(int) labs (in const_label)

; The outgoing Mem for a call into the encoder: MEMB base, disp builds {base, -1, 1, disp, -1}
; (what mb(base, disp) returns) at [rsp]. The frame of the caller keeps 32 bytes free there.
%macro MEMB 2
    mov dword [rsp+Mem.base], %1
    mov dword [rsp+Mem.index], -1
    mov dword [rsp+Mem.scale], 1
    mov dword [rsp+Mem.disp], %2
    mov dword [rsp+Mem.label], -1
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

; Local: int align_up(int n, int a)     edi = n, esi = a      (n + a - 1) / a * a   (clobbers edx)
align_up:
    lea eax, [rdi+rsi-1]
    cdq
    idiv esi
    imul eax, esi
    ret

; ---------------------------------------------------------------------------
; Pointer maps: open addressing, keys compared by address, linear probing
; ---------------------------------------------------------------------------

; void *pmap_get(PMap *m, const void *k)     rdi = m, rsi = k; NULL if absent
;   rax = slot, rcx = cap - 1 (the mask), r8 = keys, r9 = vals
pmap_get:
    movsxd rcx, dword [rdi+PMap.cap]
    test ecx, ecx
    je .none
    mov rax, rsi
    shr rax, 3
    mov rdx, HASH_MUL
    imul rax, rdx                     ; h = (k >> 3) * multiplier
    dec rcx
    and rax, rcx                      ; i = h & (cap - 1)
    mov r8, [rdi+PMap.keys]
    mov r9, [rdi+PMap.vals]
.probe:
    mov rdx, [r8+rax*8]
    test rdx, rdx
    je .none
    cmp rdx, rsi
    je .hit
    inc rax
    and rax, rcx
    jmp .probe
.hit:
    mov rax, [r9+rax*8]
    ret
.none:
    xor eax, eax
    ret

; void pmap_put(PMap *m, const void *k, void *v)     rdi = m, rsi = k, rdx = v
;   Grows (64 slots, then doubling, rehashing every entry) when more than half full.
;   rbx = m, r12 = k, r13 = v, r14d = rehash index; [rsp] = the new PMap n
pmap_put:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 32
    mov rbx, rdi
    mov r12, rsi
    mov r13, rdx
    mov eax, [rbx+PMap.len]
    inc eax
    add eax, eax
    cmp eax, [rbx+PMap.cap]           ; (len + 1) * 2 > cap ?
    jle .insert
    xor eax, eax
    mov [rsp+PMap.keys], rax          ; PMap n = { 0 }
    mov [rsp+PMap.vals], rax
    mov [rsp+PMap.len], eax
    mov eax, [rbx+PMap.cap]
    add eax, eax                      ; n.cap = m->cap ? m->cap * 2 : 64
    jne .have_cap
    mov eax, 64
.have_cap:
    mov [rsp+PMap.cap], eax
    movsxd rdi, eax
    shl rdi, 3
    call xalloc
    mov [rsp+PMap.keys], rax
    movsxd rdi, dword [rsp+PMap.cap]
    shl rdi, 3
    call xalloc
    mov [rsp+PMap.vals], rax
    xor r14d, r14d
.rehash:
    cmp r14d, [rbx+PMap.cap]
    jge .rehashed
    mov rax, [rbx+PMap.keys]
    mov rsi, [rax+r14*8]
    test rsi, rsi
    je .rehash_next
    mov rdx, [rbx+PMap.vals]
    mov rdx, [rdx+r14*8]
    mov rdi, rsp
    call pmap_put
.rehash_next:
    inc r14d
    jmp .rehash
.rehashed:
    mov rax, [rsp+PMap.keys]          ; *m = n
    mov [rbx+PMap.keys], rax
    mov rax, [rsp+PMap.vals]
    mov [rbx+PMap.vals], rax
    mov rax, [rsp+PMap.len]           ; len and cap together
    mov [rbx+PMap.len], rax
.insert:
    mov rax, r12
    shr rax, 3
    mov rdx, HASH_MUL
    imul rax, rdx
    movsxd rcx, dword [rbx+PMap.cap]
    dec rcx
    and rax, rcx                      ; i = h & (cap - 1)
.probe:
    mov rdx, [rbx+PMap.keys]
    mov rsi, [rdx+rax*8]
    test rsi, rsi
    je .empty
    cmp rsi, r12
    je .same
    inc rax
    and rax, rcx
    jmp .probe
.empty:
    mov [rdx+rax*8], r12
    mov rdx, [rbx+PMap.vals]
    mov [rdx+rax*8], r13
    inc dword [rbx+PMap.len]
    jmp .done
.same:
    mov rdx, [rbx+PMap.vals]
    mov [rdx+rax*8], r13
.done:
    add rsp, 32
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Layouts
; ---------------------------------------------------------------------------

; bool is_agg(Type *t)       rdi = t
;   Does a value of the type live in memory (tuples, structs, ranges, interface values, and
;   optionals held by value)?
is_agg:
    mov eax, [rdi+Type.kind]
    cmp eax, TY_RANGE
    je .yes
    cmp eax, TY_TUPLE
    je .yes
    cmp eax, TY_STRUCT
    je .yes
    cmp eax, TY_INTERFACE
    je .yes
    cmp eax, TY_OPT
    jne .no
    sub rsp, 8
    call type_opt_is_pointer
    add rsp, 8
    xor al, 1                         ; !type_opt_is_pointer(t)
    movzx eax, al
    ret
.yes:
    mov eax, 1
    ret
.no:
    xor eax, eax
    ret

; bool managed(Type *t)      rdi = t      t->kind != TY_ERROR && type_is_managed(t)
managed:
    cmp dword [rdi+Type.kind], TY_ERROR
    je .no
    sub rsp, 8
    call type_is_managed
    add rsp, 8
    ret
.no:
    xor eax, eax
    ret

; Local: static void lay_fields(Type **ft, int n, int start, int *off, int *size, int *align)
;   rdi = ft, esi = n, edx = start, rcx = off, r8 = size, r9 = align
;   Lays the fields out one after another, each at its natural alignment: off[i] gets each
;   offset, *align the largest alignment, *size the end rounded up to it.
;   rbx = ft, r12d = n, r13 = off, r14 = size, r15 = align;
;   [rsp] = pos, [rsp+4] = a, [rsp+8] = i, [rsp+16] = the TL of field i
lay_fields:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 32
    mov rbx, rdi
    mov r12d, esi
    mov [rsp], edx                    ; pos = start
    mov r13, rcx
    mov r14, r8
    mov r15, r9
    mov dword [rsp+4], 1              ; a = 1
    mov dword [rsp+8], 0              ; i = 0
.field:
    mov eax, [rsp+8]
    cmp eax, r12d
    jge .done
    mov rdi, [rbx+rax*8]
    call tl
    mov [rsp+16], rax
    mov edi, [rsp]
    mov esi, [rax+TL.align]
    call align_up
    mov [rsp], eax                    ; pos = al(pos, f->align)
    mov ecx, [rsp+8]
    mov [r13+rcx*4], eax              ; off[i] = pos
    mov rdx, [rsp+16]
    add eax, [rdx+TL.size]
    mov [rsp], eax                    ; pos += f->size
    mov eax, [rdx+TL.align]
    cmp eax, [rsp+4]
    jle .next
    mov [rsp+4], eax                  ; if (f->align > a) a = f->align
.next:
    inc dword [rsp+8]
    jmp .field
.done:
    mov eax, [rsp+4]
    mov [r15], eax                    ; *align = a
    mov edi, [rsp]
    mov esi, eax
    call align_up
    mov [r14], eax                    ; *size = al(pos, a)
    add rsp, 32
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; Local macro: set TL.size and TL.align of the layout in r12
%macro SET_SIZE_ALIGN 2
    mov dword [r12+TL.size], %1
    mov dword [r12+TL.align], %2
%endmacro

; TL *tl(Type *t)       rdi = t
;   The layout of a type, made on first use and kept (by address of the type).
;   rbx = t, r12 = l (the TL), r13 = ti / the element's TL, r14 = field count / case index,
;   r15 = c / ti; [rsp] = sz, [rsp+4] = a, [rsp+8] = ft
tl:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 32
    mov rbx, rdi
    lea rdi, [layouts]
    mov rsi, rbx
    call pmap_get
    test rax, rax
    jne .return
    mov edi, TL_size
    call xalloc
    mov r12, rax
    mov [r12+TL.t], rbx
    mov dword [r12+TL.td], -1
    mov dword [r12+TL.cls], -1
    lea rdi, [layouts]
    mov rsi, rbx
    mov rdx, r12
    call pmap_put
    mov dword [r12+TL.vc], VC_INT
    SET_SIZE_ALIGN 8, 8
    mov eax, [rbx+Type.kind]
    cmp eax, TY_VOID
    je .void
    cmp eax, TY_BOOL
    je .byte
    cmp eax, TY_U8
    je .byte
    cmp eax, TY_I8
    je .i8
    cmp eax, TY_I16
    je .i16
    cmp eax, TY_U16
    je .u16
    cmp eax, TY_I32
    je .i32
    cmp eax, TY_U32
    je .word32
    cmp eax, TY_CHAR
    je .word32
    cmp eax, TY_INT
    je .int
    cmp eax, TY_FLOAT
    je .float
    cmp eax, TY_F32
    je .f32
    cmp eax, TY_ENUM
    je .enum
    cmp eax, TY_RANGE
    je .range
    cmp eax, TY_INTERFACE
    je .range
    cmp eax, TY_TUPLE
    je .tuple_struct
    cmp eax, TY_STRUCT
    je .tuple_struct
    cmp eax, TY_OPT
    je .opt
    cmp eax, TY_CLASS
    je .class
    jmp .done                         ; strings, lists, maps, sets, functions, streams: a pointer
.void:
    mov dword [r12+TL.vc], VC_VOID
    SET_SIZE_ALIGN 0, 1
    jmp .done
.byte:
    SET_SIZE_ALIGN 1, 1
    jmp .done
.i8:
    SET_SIZE_ALIGN 1, 1
    mov byte [r12+TL.sign], 1
    jmp .done
.i16:
    SET_SIZE_ALIGN 2, 2
    mov byte [r12+TL.sign], 1
    jmp .done
.u16:
    SET_SIZE_ALIGN 2, 2
    jmp .done
.i32:
    SET_SIZE_ALIGN 4, 4
    mov byte [r12+TL.sign], 1
    jmp .done
.word32:
    SET_SIZE_ALIGN 4, 4
    jmp .done
.int:
    mov byte [r12+TL.sign], 1
    jmp .done
.float:
    mov dword [r12+TL.vc], VC_F64
    jmp .done
.f32:
    mov dword [r12+TL.vc], VC_F32
    SET_SIZE_ALIGN 4, 4
    jmp .done
.range:
    mov dword [r12+TL.vc], VC_AGG
    mov dword [r12+TL.size], 16
    jmp .done

.enum:                                ; a plain enum is an int32; a boxed one is a block
    mov rdi, rbx
    call type_is_boxed_enum
    test al, al
    jne .boxed_enum
    SET_SIZE_ALIGN 4, 4
    mov byte [r12+TL.sign], 1
    jmp .done
.boxed_enum:
    mov rdi, rbx
    call type_info
    mov r13, rax                      ; ti
    mov eax, [r13+TypeInfo.ncases]
    mov [r12+TL.ncase], eax
    movsxd rax, eax
    lea rdi, [rax*4+4]                ; sizeof(int) * (ncases + 1)
    call xalloc
    mov [r12+TL.cnf], rax
    movsxd rax, dword [r13+TypeInfo.ncases]
    lea rdi, [rax*8+8]                ; sizeof(int *) * (ncases + 1)
    call xalloc
    mov [r12+TL.coff], rax
    mov dword [r12+TL.objsize], CSN_BENUM_DATA
    xor r14d, r14d                    ; i
.case:
    cmp r14d, [r13+TypeInfo.ncases]
    jge .done
    movsxd rax, r14d
    imul rax, rax, Case_size
    add rax, [r13+TypeInfo.cases]
    mov r15, rax                      ; c = &ti->cases[i]
    mov eax, [r15+Case.nfields]
    mov rcx, [r12+TL.cnf]
    mov [rcx+r14*4], eax              ; l->cnf[i] = c->nfields
    movsxd rax, eax
    lea rdi, [rax*4+4]
    call xalloc
    mov rcx, [r12+TL.coff]
    mov [rcx+r14*8], rax              ; l->coff[i] = xalloc(sizeof(int) * (nfields + 1))
    movsxd rax, dword [r15+Case.nfields]
    lea rdi, [rax*8+8]
    call xalloc
    mov [rsp+8], rax                  ; ft
    xor ecx, ecx
.case_field:
    cmp ecx, [r15+Case.nfields]
    jge .case_laid
    movsxd rdx, ecx
    imul rdx, rdx, Field_size
    add rdx, [r15+Case.fields]
    mov rdx, [rdx+Field.type]
    mov rax, [rsp+8]
    mov [rax+rcx*8], rdx              ; ft[k] = c->fields[k].type
    inc ecx
    jmp .case_field
.case_laid:
    mov rdi, [rsp+8]
    mov esi, [r15+Case.nfields]
    mov edx, CSN_BENUM_DATA
    mov rax, [r12+TL.coff]
    mov rcx, [rax+r14*8]
    lea r8, [rsp]
    lea r9, [rsp+4]
    call lay_fields
    mov edi, [rsp]
    mov esi, 8
    call align_up                     ; sz = al(sz, 8)
    cmp eax, [r12+TL.objsize]
    jle .case_next
    mov [r12+TL.objsize], eax
.case_next:
    inc r14d
    jmp .case

.tuple_struct:
    mov dword [r12+TL.vc], VC_AGG
    cmp dword [rbx+Type.kind], TY_TUPLE
    jne .struct
    mov r13, [rbx+Type.args]          ; ft = t->args, n = t->nargs
    mov r14d, [rbx+Type.nargs]
    jmp .have_fields
.struct:
    mov rdi, rbx
    call type_info
    mov r15, rax                      ; ti
    mov r14d, [r15+TypeInfo.nfields]  ; n
    movsxd rax, r14d
    lea rdi, [rax*8+8]
    call xalloc
    mov r13, rax                      ; ft = xalloc(sizeof(Type *) * (n + 1))
    xor ecx, ecx
.struct_field:
    cmp ecx, r14d
    jge .have_fields
    movsxd rdx, ecx
    imul rdx, rdx, Field_size
    add rdx, [r15+TypeInfo.fields]
    mov rdx, [rdx+Field.type]
    mov [r13+rcx*8], rdx              ; ft[i] = ti->fields[i].type
    inc ecx
    jmp .struct_field
.have_fields:
    mov [r12+TL.nf], r14d
    movsxd rax, r14d
    lea rdi, [rax*4+4]
    call xalloc
    mov [r12+TL.foff], rax
    mov rdi, r13
    mov esi, r14d
    xor edx, edx
    mov rcx, rax
    lea r8, [r12+TL.size]
    lea r9, [r12+TL.align]
    call lay_fields
    cmp dword [r12+TL.size], 0
    jne .done
    mov dword [r12+TL.size], 1        ; an empty struct still takes a byte
    jmp .done

.opt:                                 ; an optional held by value: [align padding][value]
    mov rdi, rbx
    call type_opt_is_pointer
    test al, al
    jne .done
    mov rdi, [rbx+Type.elem]
    call tl
    mov r13, rax                      ; e
    mov dword [r12+TL.vc], VC_AGG
    mov eax, [r13+TL.align]
    mov [r12+TL.voff], eax
    mov [r12+TL.align], eax
    mov edi, eax
    add edi, [r13+TL.size]
    mov esi, eax
    call align_up
    mov [r12+TL.size], eax            ; al(e->align + e->size, e->align)
    jmp .done

.class:                               ; header, then the fields; the object size is a multiple of 8
    mov rdi, rbx
    call type_info
    mov r15, rax                      ; ti
    mov r14d, [r15+TypeInfo.nfields]
    movsxd rax, r14d
    lea rdi, [rax*8+8]
    call xalloc
    mov r13, rax                      ; ft
    xor ecx, ecx
.class_field:
    cmp ecx, r14d
    jge .class_laid
    movsxd rdx, ecx
    imul rdx, rdx, Field_size
    add rdx, [r15+TypeInfo.fields]
    mov rdx, [rdx+Field.type]
    mov [r13+rcx*8], rdx
    inc ecx
    jmp .class_field
.class_laid:
    mov [r12+TL.nf], r14d
    movsxd rax, r14d
    lea rdi, [rax*4+4]
    call xalloc
    mov [r12+TL.foff], rax
    mov rdi, r13
    mov esi, r14d
    mov edx, CSN_OBJ_HDR
    mov rcx, rax
    lea r8, [r12+TL.objsize]
    lea r9, [rsp+4]
    call lay_fields
    mov edi, [r12+TL.objsize]
    mov esi, 8
    call align_up
    mov [r12+TL.objsize], eax
.done:
    mov rax, r12
.return:
    add rsp, 32
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Literal data
; ---------------------------------------------------------------------------

; Local: int strent_find(VEC(StrEnt) *v, const char *s, int len)    rdi = v, rsi = s, edx = len
;   The label of the entry with these bytes, or -1.
;   rbx = v, r12 = s, r13d = len, r14d = i, r15 = the entry
strent_find:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12, rsi
    mov r13d, edx
    xor r14d, r14d
.search:
    cmp r14d, [rbx+Vec_len]
    jge .absent
    movsxd rax, r14d
    imul rax, rax, StrEnt_size
    add rax, [rbx+Vec_data]
    mov r15, rax
    cmp [r15+StrEnt_len], r13d
    jne .next
    mov rdi, [r15+StrEnt_s]
    mov rsi, r12
    movsxd rdx, r13d
    call memcmp
    test eax, eax
    jne .next
    mov eax, [r15+StrEnt_label]
    jmp .out
.next:
    inc r14d
    jmp .search
.absent:
    mov eax, -1
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; Local: void strent_add(VEC(StrEnt) *v, const char *s, int len, int label)
;   rdi = v, rsi = s, edx = len, ecx = label       vec_push(*v, { s, len, label })
strent_add:
    push rbx
    push r12
    push r13
    mov rbx, rsi
    mov r12d, edx
    mov r13d, ecx
    mov esi, StrEnt_size
    call vec_next
    mov [rax+StrEnt_s], rbx
    mov [rax+StrEnt_len], r12d
    mov [rax+StrEnt_label], r13d
    pop r13
    pop r12
    pop rbx
    ret

; int strlit_label(const char *s, int len)      rdi = s, esi = len
;   A string value with the layout of CS_STRLIT in the data segment: { rc = -1, len, hash = 0,
;   bytes, 0 }, 8-byte aligned; one per distinct text.
;   rbx = s, r12d = len, r13d = the new label, r14 = d (the data segment)
strlit_label:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
    lea rdi, [strlits]
    mov rsi, rbx
    mov edx, r12d
    call strent_find
    cmp eax, 0
    jge .out
    lea r14, [segs+SEG_DATA*Bytes_size]
    mov rdi, r14
    mov esi, 8
    call bytes_align
    call new_label
    mov r13d, eax
    mov edi, eax
    mov esi, SEG_DATA
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    mov rdi, r14
    mov rsi, -1
    call put64                        ; rc = -1
    mov rdi, r14
    movsxd rsi, r12d
    call put64                        ; len
    mov rdi, r14
    xor esi, esi
    call put64                        ; hash
    mov rdi, r14
    mov rsi, rbx
    mov edx, r12d
    call bytes_put                    ; the bytes
    mov rdi, r14
    xor esi, esi
    call put8                         ; the terminating 0
    lea rdi, [strlits]
    mov rsi, rbx
    mov edx, r12d
    mov ecx, r13d
    call strent_add
    mov eax, r13d
.out:
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; int cstr_label(const char *s, int len)        rdi = s, esi = len
;   Plain bytes followed by a 0 in the read-only segment; one per distinct text.
;   rbx = s, r12d = len, r13d = the new label, r14 = d (the read-only segment)
cstr_label:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov r12d, esi
    lea rdi, [cstrs]
    mov rsi, rbx
    mov edx, r12d
    call strent_find
    cmp eax, 0
    jge .out
    lea r14, [segs+SEG_RO*Bytes_size]
    call new_label
    mov r13d, eax
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    mov rdi, r14
    mov rsi, rbx
    mov edx, r12d
    call bytes_put
    mov rdi, r14
    xor esi, esi
    call put8
    lea rdi, [cstrs]
    mov rsi, rbx
    mov edx, r12d
    mov ecx, r13d
    call strent_add
    mov eax, r13d
.out:
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; void put_addr(int seg, int label)        edi = seg, esi = label
;   A word in a segment that holds the address of a label (0 for label < 0), by fixup.
;   rbx = d (the segment), r12d = seg, r13d = label
put_addr:
    push rbx
    push r12
    push r13
    mov r12d, edi
    mov r13d, esi
    movsxd rax, edi
    imul rax, rax, Bytes_size
    lea rbx, [segs]
    add rbx, rax
    test esi, esi
    jns .address
    mov rdi, rbx
    xor esi, esi
    call put64
    jmp .out
.address:
    mov edi, FX_ABS64
    mov esi, r12d
    mov edx, [rbx+Bytes.len]
    mov ecx, r13d
    xor r8d, r8d
    call fixup
    mov rdi, rbx
    xor esi, esi
    call put64
.out:
    pop r13
    pop r12
    pop rbx
    ret

; int const_label(uint64_t bits, int size)      rdi = bits, esi = size (8 or 16)
;   A constant (one 8-byte value, or the same value twice when size is 16) in the read-only
;   segment at a 16-byte aligned address; an existing one with the same bits is reused.
;   rbx = bits, r12d = size, r13d = i, r14 = d / the old label, r15d = the new label
const_label:
    push rbx
    push r12
    push r13
    push r14
    push r15
    mov rbx, rdi
    mov r12d, esi
    xor r13d, r13d
.search:
    cmp r13d, [cl_vals+Vec_len]
    jge .create
    mov rax, [cl_vals+Vec_data]
    cmp [rax+r13*8], rbx
    jne .next
    mov rax, [cl_labs+Vec_data]
    mov r14d, [rax+r13*4]
    mov edi, r14d
    call label_off
    test al, 15                       ; label_off(...) % 16 == 0
    jne .next
    mov eax, r14d
    jmp .out
.next:
    inc r13d
    jmp .search
.create:
    lea r14, [segs+SEG_RO*Bytes_size]
    mov rdi, r14
    mov esi, 16
    call bytes_align
    call new_label
    mov r15d, eax
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    mov rdi, r14
    mov rsi, rbx
    call put64
    xor esi, esi
    cmp r12d, 16
    jne .second
    mov rsi, rbx
.second:
    mov rdi, r14
    call put64
    lea rdi, [cl_vals]
    mov esi, 8
    call vec_next
    mov [rax], rbx
    lea rdi, [cl_labs]
    mov esi, 4
    call vec_next
    mov [rax], r15d
    mov eax, r15d
.out:
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; Per-type descriptors
; ---------------------------------------------------------------------------

; Local: Func *compare_method(Type *t)       rdi = t
;   The user `compare` method of a struct or class: one named "compare" that takes one
;   argument of the same type and gives an int; NULL if there is none.
;   rbx = t, r12 = ti, r13d = i, r14 = the Method
compare_method:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov rbx, rdi
    mov eax, [rbx+Type.kind]
    cmp eax, TY_STRUCT
    je .search
    cmp eax, TY_CLASS
    jne .none
.search:
    mov rdi, rbx
    call type_info
    mov r12, rax
    xor r13d, r13d
.method:
    cmp r13d, [r12+TypeInfo.nmethods]
    jge .none
    movsxd rax, r13d
    imul rax, rax, Method_size
    add rax, [r12+TypeInfo.methods]
    mov r14, rax
    mov rdi, [r14+Method.name]
    lea rsi, [str_compare]
    call strcmp
    test eax, eax
    jne .next
    mov rax, [r14+Method.impl]
    test rax, rax
    je .next
    cmp dword [rax+Func.nparams], 1
    jne .next
    mov rcx, [t_int]
    cmp [rax+Func.ret], rcx
    jne .next
    mov rcx, [rax+Func.params]
    mov rcx, [rcx]
    cmp [rcx+CVar.type], rbx
    jne .next
    jmp .out                          ; rax = the implementation
.next:
    inc r13d
    jmp .method
.none:
    xor eax, eax
.out:
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; bool has_cmp(Type *t)       rdi = t
;   Can values of the type be ordered by csn_g_cmp?  Characters, strings, numbers; tuples and
;   lists of such; structs and classes that have a `compare` method.
;   rbx = t, r12d = i
has_cmp:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    mov eax, [rbx+Type.kind]
    cmp eax, TY_CHAR
    je .yes
    cmp eax, TY_STRING
    je .yes
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_LIST
    je .list
    cmp eax, TY_STRUCT
    je .compare
    cmp eax, TY_CLASS
    je .compare
    mov rdi, rbx
    call type_is_number
    jmp .out
.tuple:
    xor r12d, r12d
.part:
    cmp r12d, [rbx+Type.nargs]
    jge .yes
    mov rax, [rbx+Type.args]
    mov rdi, [rax+r12*8]
    call has_cmp
    test al, al
    je .no
    inc r12d
    jmp .part
.list:
    mov rdi, [rbx+Type.elem]
    call has_cmp
    jmp .out
.compare:
    mov rdi, rbx
    call compare_method
    test rax, rax
    setne al
    jmp .out
.yes:
    mov eax, 1
    jmp .out
.no:
    xor eax, eax
.out:
    pop r13
    pop r12
    pop rbx
    ret

; int td_label(Type *t)       rdi = t
;   The label of the type's csn_type descriptor; the first request queues the type for
;   emit_type_tables.   rbx = t, r12 = its TL
td_label:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    call tl
    mov r12, rax
    cmp dword [r12+TL.td], 0
    jge .have
    call new_label
    mov [r12+TL.td], eax
    lea rdi, [td_queue]
    mov esi, 8
    call vec_next
    mov [rax], rbx                    ; vec_push(td_queue, t)
.have:
    mov eax, [r12+TL.td]
    pop r13
    pop r12
    pop rbx
    ret

; int cls_label(Type *t)      rdi = t
;   The label of the cs_class of a class (or of a struct's interface box); also queues its
;   descriptor.   rbx = t, r12 = its TL
cls_label:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    call tl
    mov r12, rax
    cmp dword [r12+TL.cls], 0
    jge .have
    call new_label
    mov [r12+TL.cls], eax
    mov rdi, rbx
    call td_label
.have:
    mov eax, [r12+TL.cls]
    pop r13
    pop r12
    pop rbx
    ret

; int rt(const char *name)    rdi = name
;   The label of a symbol of the run-time image (an absolute address), one label per name.
;   rbx = name, r12 = the interned name, r13 = the int * holding the label
rt:
    push rbx
    push r12
    push r13
    mov rbx, rdi
    call intern
    mov r12, rax
    lea rdi, [rt_syms]
    mov rsi, r12
    call pmap_get
    test rax, rax
    jne .have
    mov edi, 4
    call xalloc
    mov r13, rax
    mov rdi, rbx
    call rt_sym
    mov rdi, rax
    call abs_label
    mov [r13], eax
    lea rdi, [rt_syms]
    mov rsi, r12
    mov rdx, r13
    call pmap_put
    mov rax, r13
.have:
    mov eax, [rax]
    pop r13
    pop r12
    pop rbx
    ret

; Local: int thunk_at(int l, int td, int nargs, const char *target)
;   edi = l, esi = td, edx = nargs, rcx = target
;   A function the run time calls with (args...) that goes on to `target(td, args...)`:
;   it moves each argument one register up, loads the descriptor's address into rdi and
;   jumps to the run-time function. nargs is how many arguments it receives.
;   rbx = l, r12d = td, r13d = nargs / the register being moved, r14 = target
thunk_at:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov ebx, edi
    mov r12d, esi
    mov r13d, edx
    mov r14, rcx
    lea rdi, [segs+SEG_CODE*Bytes_size]
    mov esi, 16
    call bytes_align
    mov edi, ebx
    call bind_label
.shift:
    test r13d, r13d                   ; for (i = nargs; i > 0; i--)
    jle .moved
    cmp r13d, 3
    jne .plain
    mov edi, REG_RCX                  ; the `bool q` of show: a 32-bit move
    mov esi, REG_RDX
    call x_mov_rr32
    jmp .shift_next
.plain:
    lea rax, [thunk_regs]
    mov edi, [rax+r13*4]              ; regs[i] = regs[i - 1]
    mov esi, [rax+r13*4-4]
    call x_mov_rr
.shift_next:
    dec r13d
    jmp .shift
.moved:
    mov edi, REG_RDI
    mov esi, r12d
    call x_lea_label
    mov rdi, r14
    call rt
    mov edi, eax
    call x_jmp
    mov eax, ebx
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; Local: int thunk(int td, int nargs, const char *target)     edi = td, esi = nargs, rdx = target
;   thunk_at with a fresh label.   rbx = td, r12d = nargs, r13 = target
thunk:
    push rbx
    push r12
    push r13
    mov ebx, edi
    mov r12d, esi
    mov r13, rdx
    call new_label
    mov edi, eax
    mov esi, ebx
    mov edx, r12d
    mov rcx, r13
    call thunk_at
    pop r13
    pop r12
    pop rbx
    ret

; Local: int kind_of(Type *t)       rdi = t       the csn_type.kind (CSN_*) of a type
;   An optional is CSN_OPTP when held as a pointer, else CSN_OPTV; an enum CSN_BENUM when
;   boxed, else CSN_ENUM; the rest by the kind_pairs table (CSN_I64 for any other).
;   rbx = t
kind_of:
    push rbx
    mov rbx, rdi
    mov eax, [rbx+Type.kind]
    cmp eax, TY_OPT
    je .opt
    cmp eax, TY_ENUM
    je .enum
    lea rdx, [kind_pairs]
    xor ecx, ecx
.find:
    cmp ecx, NKIND_PAIRS
    jge .default
    cmp [rdx+rcx*8], eax
    je .found
    inc ecx
    jmp .find
.found:
    mov eax, [rdx+rcx*8+4]
    pop rbx
    ret
.default:
    mov eax, CSN_I64
    pop rbx
    ret
.opt:
    mov rdi, rbx
    call type_opt_is_pointer
    test al, al
    mov eax, CSN_OPTV
    mov edx, CSN_OPTP
    cmovne eax, edx
    pop rbx
    ret
.enum:
    mov rdi, rbx
    call type_is_boxed_enum
    test al, al
    mov eax, CSN_ENUM
    mov edx, CSN_BENUM
    cmovne eax, edx
    pop rbx
    ret

; Local: int name_label(const char *s)      rdi = s       cstr_label(s, strlen(s))
name_label:
    push rbx
    mov rbx, rdi
    call strlen
    mov rdi, rbx
    mov esi, eax
    pop rbx
    jmp cstr_label

; Local: int fields_table(int n, int *off, Type **ft, const char **names)
;   edi = n, rsi = off, rdx = ft, rcx = names (may be NULL)
;   An array of n { offset, type descriptor, name } words in the read-only segment (one
;   word zero if n is 0). A name is -1 (no name) where `names` is NULL or has none.
;   rbx = n, r12 = off, r13 = ft, r14 = names, r15 = nl (the name labels); [rsp] = i,
;   [rsp+8] = the table's label, [rsp+16] = d
fields_table:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 32
    mov ebx, edi
    mov r12, rsi
    mov r13, rdx
    mov r14, rcx
    movsxd rax, ebx
    lea rdi, [rax*4+4]
    call xalloc
    mov r15, rax                      ; nl = xalloc(sizeof(int) * (n + 1))
    mov dword [rsp], 0
.names:
    mov eax, [rsp]
    cmp eax, ebx
    jge .named
    mov rdi, [r13+rax*8]
    call td_label                     ; td_label(ft[i])
    mov eax, [rsp]
    mov ecx, -1
    test r14, r14
    je .set_name
    mov rdi, [r14+rax*8]
    test rdi, rdi
    je .set_name
    call name_label
    mov ecx, eax
    mov eax, [rsp]
.set_name:
    mov [r15+rax*4], ecx              ; nl[i] = names && names[i] ? name_label(names[i]) : -1
    inc dword [rsp]
    jmp .names
.named:
    lea rax, [segs+SEG_RO*Bytes_size]
    mov [rsp+16], rax
    mov rdi, rax
    mov esi, 8
    call bytes_align
    call new_label
    mov [rsp+8], eax
    mov edi, eax
    mov esi, SEG_RO
    mov rax, [rsp+16]
    movsxd rdx, dword [rax+Bytes.len]
    call bind_label_at
    mov dword [rsp], 0
.rows:
    mov eax, [rsp]
    cmp eax, ebx
    jge .rows_done
    mov rdi, [rsp+16]
    movsxd rsi, dword [r12+rax*4]
    call put64                        ; the offset
    mov eax, [rsp]
    mov rdi, [r13+rax*8]
    call td_label
    mov esi, eax
    mov edi, SEG_RO
    call put_addr                     ; the type descriptor
    mov eax, [rsp]
    mov esi, [r15+rax*4]
    mov edi, SEG_RO
    call put_addr                     ; the name
    inc dword [rsp]
    jmp .rows
.rows_done:
    test ebx, ebx
    jne .out
    mov rdi, [rsp+16]
    xor esi, esi
    call put64                        ; an empty table is still one word
.out:
    mov eax, [rsp+8]
    add rsp, 32
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; Local: void put_fn_addr(Func *f)         rdi = f
;   put_addr(SEG_RO, f ? func_label(f) : -1)
put_fn_addr:
    sub rsp, 8
    mov esi, -1
    test rdi, rdi
    je .put
    call func_label
    mov esi, eax
.put:
    mov edi, SEG_RO
    call put_addr
    add rsp, 8
    ret

; Local: void class_info(Type *t, int td)       rdi = t, esi = td
;   The drop and show functions, method table, interface tables and the cs_class of a class.
;   rbx = t, r12 = l (TL), r13 = ti, r14 = d (the read-only segment), r15d = i / the parent
CI_TD     equ 0                       ; [rsp+..]: td, drop, show, vt (method table), tabs, itabs, ii, k, nm
CI_DROP   equ 4
CI_SHOW   equ 8
CI_VT     equ 12
CI_TABS   equ 16
CI_II     equ 24
CI_K      equ 32
CI_ITABS  equ 36
CI_NM     equ 40
class_info:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 48
    mov rbx, rdi
    mov [rsp+CI_TD], esi
    call tl
    mov r12, rax
    mov rdi, rbx
    call type_info
    mov r13, rax
    mov edi, [rsp+CI_TD]
    mov esi, 1
    lea rdx, [str_obj_drop]
    call thunk
    mov [rsp+CI_DROP], eax
    mov edi, [rsp+CI_TD]
    mov esi, 2
    lea rdx, [str_obj_show]
    call thunk
    mov [rsp+CI_SHOW], eax
    lea r14, [segs+SEG_RO*Bytes_size]
    ; the method table: one word per virtual-table slot, then 0
    mov rdi, r14
    mov esi, 8
    call bytes_align
    call new_label
    mov [rsp+CI_VT], eax
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    xor r15d, r15d
.vtable:
    cmp r15d, [r13+TypeInfo.nvtable]
    jge .vtable_done
    mov rax, [r13+TypeInfo.vtable]
    mov rdi, [rax+r15*8]
    call put_fn_addr
    inc r15d
    jmp .vtable
.vtable_done:
    mov rdi, r14
    xor esi, esi
    call put64
    ; one interface table per interface the class implements
    movsxd rax, dword [r13+TypeInfo.nifaces]
    lea rdi, [rax*4+4]
    call xalloc
    mov [rsp+CI_TABS], rax
    xor r15d, r15d
.iface:
    cmp r15d, [r13+TypeInfo.nifaces]
    jge .iface_done
    mov rax, [r13+TypeInfo.ifaces]
    mov rdi, [rax+r15*8]
    call type_info
    mov [rsp+CI_II], rax              ; ii
    call new_label
    mov rcx, [rsp+CI_TABS]
    mov [rcx+r15*4], eax              ; tabs[i]
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    mov dword [rsp+CI_K], 0
.method:
    mov rax, [rsp+CI_II]
    mov ecx, [rsp+CI_K]
    cmp ecx, [rax+TypeInfo.nmethods]
    jge .method_done
    movsxd rcx, ecx
    imul rcx, rcx, Method_size
    add rcx, [rax+TypeInfo.methods]
    mov rdx, [rcx+Method.name]        ; ii->methods[k].name
    xor edi, edi                      ; impl = NULL
    xor esi, esi                      ; q
.find_impl:
    cmp esi, [r13+TypeInfo.nmethods]
    jge .impl_found
    movsxd rax, esi
    imul rax, rax, Method_size
    add rax, [r13+TypeInfo.methods]   ; &ti->methods[q]
    cmp [rax+Method.name], rdx        ; interned names: compared by address
    jne .find_next
    mov ecx, [rax+Method.slot]
    test ecx, ecx
    js .no_slot
    mov r8, [r13+TypeInfo.vtable]     ; slot >= 0: the virtual-table entry
    movsxd rcx, ecx
    mov rdi, [r8+rcx*8]
    jmp .find_next
.no_slot:
    mov rdi, [rax+Method.impl]
.find_next:
    inc esi
    jmp .find_impl
.impl_found:
    call put_fn_addr
    inc dword [rsp+CI_K]
    jmp .method
.method_done:
    mov rdi, r14
    xor esi, esi
    call put64
    inc r15d
    jmp .iface
.iface_done:
    ; the table of interfaces: { type id, table } for each, then two zero words
    call new_label
    mov [rsp+CI_ITABS], eax
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    xor r15d, r15d
.itab:
    cmp r15d, [r13+TypeInfo.nifaces]
    jge .itab_done
    mov rax, [r13+TypeInfo.ifaces]
    mov rax, [rax+r15*8]
    movsxd rsi, dword [rax+Type.id]
    mov rdi, r14
    call put64
    mov rax, [rsp+CI_TABS]
    mov esi, [rax+r15*4]
    mov edi, SEG_RO
    call put_addr
    inc r15d
    jmp .itab
.itab_done:
    mov rdi, r14
    xor esi, esi
    call put64
    mov rdi, r14
    xor esi, esi
    call put64
    mov r15d, -1                      ; parent = ti->parent ? cls_label(ti->parent) : -1
    mov rdi, [r13+TypeInfo.parent]
    test rdi, rdi
    je .no_parent
    call cls_label
    mov r15d, eax
.no_parent:
    mov rax, [rbx+Type.decl]
    mov rdi, [rax+TypeDecl.name]
    call name_label
    mov [rsp+CI_NM], eax
    mov rdi, r14
    mov esi, 8
    call bytes_align
    mov edi, [r12+TL.cls]
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    ; the cs_class: parent, name, drop, show, method table, interfaces, count, object size
    mov edi, SEG_RO
    mov esi, r15d
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+CI_NM]
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+CI_DROP]
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+CI_SHOW]
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+CI_VT]
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+CI_ITABS]
    call put_addr
    mov rdi, r14
    movsxd rsi, dword [r13+TypeInfo.nifaces]
    call put64
    mov rdi, r14
    movsxd rsi, dword [r12+TL.objsize]
    call put64
    add rsp, 48
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; Local: void box_info(Type *t, int td)         rdi = t, esi = td
;   A struct held in an interface value lives in a counted box { cs_obj hdr; T v; }: its drop
;   function (releases the value after the header), show, interface tables and cs_class.
;   rbx = t, r12 = l (TL), r13 = ti, r14 = d (the read-only segment), r15d = i
;   [rsp+0 .. 31] the outgoing Mem, then:
BI_TD     equ 32
BI_DROP   equ 36
BI_SHOW   equ 40
BI_TABS   equ 48
BI_FNS    equ 56
BI_II     equ 64
BI_K      equ 72
BI_ITABS  equ 76
BI_NM     equ 80
box_info:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 96
    mov rbx, rdi
    mov [rsp+BI_TD], esi
    call tl
    mov r12, rax
    mov rdi, rbx
    call type_info
    mov r13, rax
    ; drop: x_lea(RSI, mb(RDI, CSN_OBJ_HDR)); x_lea_label(RDI, td); x_jmp(rt("csn_g_release"))
    lea rdi, [segs+SEG_CODE*Bytes_size]
    mov esi, 16
    call bytes_align
    call new_label
    mov [rsp+BI_DROP], eax
    mov edi, eax
    call bind_label
    MEMB REG_RDI, CSN_OBJ_HDR
    mov edi, REG_RSI
    call x_lea
    mov edi, REG_RDI
    mov esi, [rsp+BI_TD]
    call x_lea_label
    lea rdi, [str_g_release]
    call rt
    mov edi, eax
    call x_jmp
    mov edi, [rsp+BI_TD]
    mov esi, 2
    lea rdx, [str_box_show]
    call thunk
    mov [rsp+BI_SHOW], eax
    lea r14, [segs+SEG_RO*Bytes_size]
    mov rdi, r14
    mov esi, 8
    call bytes_align
    movsxd rax, dword [r13+TypeInfo.nifaces]
    lea rdi, [rax*4+4]
    call xalloc
    mov [rsp+BI_TABS], rax
    xor r15d, r15d
.iface:
    cmp r15d, [r13+TypeInfo.nifaces]
    jge .iface_done
    mov rax, [r13+TypeInfo.ifaces]
    mov rdi, [rax+r15*8]
    call type_info
    mov [rsp+BI_II], rax              ; ii
    movsxd rcx, dword [rax+TypeInfo.nmethods]
    lea rdi, [rcx*4+4]
    call xalloc
    mov [rsp+BI_FNS], rax             ; fns
    mov dword [rsp+BI_K], 0
.thunks:                              ; the box thunk of each interface method's implementation
    mov rax, [rsp+BI_II]
    mov ecx, [rsp+BI_K]
    cmp ecx, [rax+TypeInfo.nmethods]
    jge .thunks_done
    movsxd rcx, ecx
    imul rcx, rcx, Method_size
    add rcx, [rax+TypeInfo.methods]
    mov rdx, [rcx+Method.name]
    xor edi, edi                      ; impl = NULL
    xor esi, esi
.find_impl:
    cmp esi, [r13+TypeInfo.nmethods]
    jge .impl_found
    movsxd rax, esi
    imul rax, rax, Method_size
    add rax, [r13+TypeInfo.methods]
    cmp [rax+Method.name], rdx
    jne .find_next
    mov rdi, [rax+Method.impl]
.find_next:
    inc esi
    jmp .find_impl
.impl_found:
    mov eax, -1                       ; fns[k] = impl ? box_thunk(impl) : -1
    test rdi, rdi
    je .set_fn
    call box_thunk
.set_fn:
    mov rcx, [rsp+BI_FNS]
    mov edx, [rsp+BI_K]
    mov [rcx+rdx*4], eax
    inc dword [rsp+BI_K]
    jmp .thunks
.thunks_done:
    call new_label
    mov rcx, [rsp+BI_TABS]
    mov [rcx+r15*4], eax              ; tabs[i]
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    mov dword [rsp+BI_K], 0
.table:
    mov rax, [rsp+BI_II]
    mov ecx, [rsp+BI_K]
    cmp ecx, [rax+TypeInfo.nmethods]
    jge .table_done
    mov rax, [rsp+BI_FNS]
    mov esi, [rax+rcx*4]
    mov edi, SEG_RO
    call put_addr
    inc dword [rsp+BI_K]
    jmp .table
.table_done:
    mov rdi, r14
    xor esi, esi
    call put64
    inc r15d
    jmp .iface
.iface_done:
    call new_label
    mov [rsp+BI_ITABS], eax
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    xor r15d, r15d
.itab:
    cmp r15d, [r13+TypeInfo.nifaces]
    jge .itab_done
    mov rax, [r13+TypeInfo.ifaces]
    mov rax, [rax+r15*8]
    movsxd rsi, dword [rax+Type.id]
    mov rdi, r14
    call put64
    mov rax, [rsp+BI_TABS]
    mov esi, [rax+r15*4]
    mov edi, SEG_RO
    call put_addr
    inc r15d
    jmp .itab
.itab_done:
    mov rdi, r14
    xor esi, esi
    call put64
    mov rdi, r14
    xor esi, esi
    call put64
    mov rax, [rbx+Type.decl]
    mov rdi, [rax+TypeDecl.name]
    call name_label
    mov [rsp+BI_NM], eax
    mov rdi, r14
    mov esi, 8
    call bytes_align
    mov edi, [r12+TL.cls]
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    ; the cs_class: no parent, name, drop, show, no method table, interfaces, count, box size
    mov rdi, r14
    xor esi, esi
    call put64
    mov edi, SEG_RO
    mov esi, [rsp+BI_NM]
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+BI_DROP]
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+BI_SHOW]
    call put_addr
    mov rdi, r14
    xor esi, esi
    call put64
    mov edi, SEG_RO
    mov esi, [rsp+BI_ITABS]
    call put_addr
    mov rdi, r14
    movsxd rsi, dword [r13+TypeInfo.nifaces]
    call put64
    mov esi, 8                        ; al(CSN_OBJ_HDR + l->size, l->align > 8 ? l->align : 8)
    mov eax, [r12+TL.align]
    cmp eax, 8
    cmovg esi, eax
    mov edi, [r12+TL.size]
    add edi, CSN_OBJ_HDR
    call align_up
    mov rdi, r14
    movsxd rsi, eax
    call put64
    add rsp, 96
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; Local: void emit_td(Type *t)        rdi = t
;   Writes the csn_type of a queued type (and what hangs off it: thunks, field tables, case
;   tables, and for a class or interface-holding struct its cs_class) and binds its label.
;   rbx = t, r12 = l (TL), r13 = ti, r14 = d (the read-only segment), r15d = i
;   Locals (the C variables of the same name): td, m, cmp, th_*, elem, val, name, fields,
;   cases, cmpfn, nfields, ncases, ft, nm, cf, cn, boxed
E_TD      equ 0
E_M       equ 4
E_CMPB    equ 8
E_RET     equ 12
E_REL     equ 16
E_EQ      equ 20
E_HASH    equ 24
E_SHOW    equ 28
E_CMP     equ 32
E_ELEM    equ 36
E_VAL     equ 40
E_NAME    equ 44
E_FIELDS  equ 48
E_CASES   equ 52
E_CMPFN   equ 56
E_BOXED   equ 60
E_NF      equ 64
E_NC      equ 72
E_FT      equ 80
E_NM      equ 88
E_CF      equ 96
E_CN      equ 104

; THUNK nargs, name, slot: [rsp+slot] = thunk(td, nargs, name)
%macro THUNK 3
    mov edi, [rsp+E_TD]
    mov esi, %1
    lea rdx, [%2]
    call thunk
    mov [rsp+%3], eax
%endmacro

emit_td:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 128
    mov rbx, rdi
    call tl
    mov r12, rax
    mov eax, [r12+TL.td]
    mov [rsp+E_TD], eax
    mov rdi, rbx
    call managed
    movzx eax, al
    mov [rsp+E_M], eax
    mov rdi, rbx
    call has_cmp
    movzx eax, al
    mov [rsp+E_CMPB], eax
    mov dword [rsp+E_RET], -1
    mov dword [rsp+E_REL], -1
    mov dword [rsp+E_CMP], -1
    cmp dword [rsp+E_M], 0
    je .no_managed
    THUNK 1, str_g_retain, E_RET
    THUNK 1, str_g_release, E_REL
.no_managed:
    THUNK 2, str_g_eq, E_EQ
    THUNK 1, str_g_hash, E_HASH
    THUNK 3, str_g_show, E_SHOW
    cmp dword [rsp+E_CMPB], 0
    je .no_cmp
    THUNK 2, str_g_cmp, E_CMP
.no_cmp:
    mov dword [rsp+E_ELEM], -1
    mov dword [rsp+E_VAL], -1
    mov dword [rsp+E_NAME], -1
    mov dword [rsp+E_FIELDS], -1
    mov dword [rsp+E_CASES], -1
    mov dword [rsp+E_CMPFN], -1
    mov qword [rsp+E_NF], 0
    mov qword [rsp+E_NC], 0
    mov eax, [rbx+Type.kind]
    cmp eax, TY_LIST
    je .elem_only
    cmp eax, TY_SET
    je .elem_only
    cmp eax, TY_STREAM
    je .elem_only
    cmp eax, TY_OPT
    je .elem_only
    cmp eax, TY_MAP
    je .map
    cmp eax, TY_TUPLE
    je .tuple
    cmp eax, TY_STRUCT
    je .struct_class
    cmp eax, TY_CLASS
    je .struct_class
    cmp eax, TY_ENUM
    je .enum
    jmp .write

.elem_only:
    mov rdi, [rbx+Type.elem]
    call td_label
    mov [rsp+E_ELEM], eax
    jmp .write
.map:
    mov rdi, [rbx+Type.elem]
    call td_label
    mov [rsp+E_ELEM], eax
    mov rdi, [rbx+Type.val]
    call td_label
    mov [rsp+E_VAL], eax
    jmp .write
.tuple:
    movsxd rax, dword [rbx+Type.nargs]
    mov [rsp+E_NF], rax
    mov edi, [rbx+Type.nargs]
    mov rsi, [r12+TL.foff]
    mov rdx, [rbx+Type.args]
    xor ecx, ecx
    call fields_table
    mov [rsp+E_FIELDS], eax
    jmp .write

.struct_class:
    mov rdi, rbx
    call type_info
    mov r13, rax                      ; ti
    movsxd rax, dword [r13+TypeInfo.nfields]
    lea rdi, [rax*8+8]
    call xalloc
    mov [rsp+E_FT], rax               ; ft = xalloc(sizeof(Type *) * (nfields + 1))
    movsxd rax, dword [r13+TypeInfo.nfields]
    lea rdi, [rax*8+8]
    call xalloc
    mov [rsp+E_NM], rax               ; nm = xalloc(sizeof(char *) * (nfields + 1))
    xor r15d, r15d
.sc_field:
    cmp r15d, [r13+TypeInfo.nfields]
    jge .sc_fields_done
    movsxd rdx, r15d
    imul rdx, rdx, Field_size
    add rdx, [r13+TypeInfo.fields]
    mov rax, [rdx+Field.type]
    mov rcx, [rsp+E_FT]
    mov [rcx+r15*8], rax              ; ft[i] = ti->fields[i].type
    mov rax, [rdx+Field.name]
    mov rcx, [rsp+E_NM]
    mov [rcx+r15*8], rax              ; nm[i] = ti->fields[i].name
    inc r15d
    jmp .sc_field
.sc_fields_done:
    movsxd rax, dword [r13+TypeInfo.nfields]
    mov [rsp+E_NF], rax
    mov edi, [r13+TypeInfo.nfields]
    mov rsi, [r12+TL.foff]
    mov rdx, [rsp+E_FT]
    mov rcx, [rsp+E_NM]
    call fields_table
    mov [rsp+E_FIELDS], eax
    mov rax, [rbx+Type.decl]
    mov rdi, [rax+TypeDecl.name]
    call name_label
    mov [rsp+E_NAME], eax
    cmp dword [rsp+E_CMPB], 0         ; cf = cmp ? compare_method(t) : NULL
    je .sc_tail
    mov rdi, rbx
    call compare_method
    test rax, rax
    je .sc_tail
    mov rdi, rax
    call func_label
    mov [rsp+E_CMPFN], eax
.sc_tail:
    cmp dword [rbx+Type.kind], TY_CLASS
    jne .sc_struct
    mov rdi, rbx
    call cls_label
    mov rdi, rbx
    mov esi, [rsp+E_TD]
    call class_info
    jmp .write
.sc_struct:
    cmp dword [r13+TypeInfo.nifaces], 0
    je .write
    mov rdi, rbx
    call cls_label
    mov rdi, rbx
    mov esi, [rsp+E_TD]
    call box_info
    jmp .write

.enum:
    mov rdi, rbx
    call type_info
    mov r13, rax                      ; ti
    mov rax, [rbx+Type.decl]
    mov rdi, [rax+TypeDecl.name]
    call name_label
    mov [rsp+E_NAME], eax
    movsxd rax, dword [r13+TypeInfo.ncases]
    mov [rsp+E_NC], rax
    lea rdi, [rax*4+4]
    call xalloc
    mov [rsp+E_CF], rax               ; cf = xalloc(sizeof(int) * (ncases + 1))
    mov rdi, rbx
    call type_is_boxed_enum
    movzx eax, al
    mov [rsp+E_BOXED], eax
    xor r15d, r15d
.en_case:                             ; the field table of each case (boxed enums only)
    cmp r15d, [r13+TypeInfo.ncases]
    jge .en_cases_done
    cmp dword [rsp+E_BOXED], 0
    jne .en_boxed
    mov rax, [rsp+E_CF]
    mov dword [rax+r15*4], -1
    jmp .en_next
.en_boxed:
    movsxd rax, r15d
    imul rax, rax, Case_size
    add rax, [r13+TypeInfo.cases]
    mov r14, rax                      ; c = &ti->cases[i]
    movsxd rax, dword [r14+Case.nfields]
    lea rdi, [rax*8+8]
    call xalloc
    mov [rsp+E_FT], rax               ; ft = xalloc(sizeof(Type *) * (c->nfields + 1))
    xor ecx, ecx
.en_field:
    cmp ecx, [r14+Case.nfields]
    jge .en_fields_done
    movsxd rdx, ecx
    imul rdx, rdx, Field_size
    add rdx, [r14+Case.fields]
    mov rdx, [rdx+Field.type]
    mov rax, [rsp+E_FT]
    mov [rax+rcx*8], rdx
    inc ecx
    jmp .en_field
.en_fields_done:
    mov edi, [r14+Case.nfields]
    mov rax, [r12+TL.coff]
    mov rsi, [rax+r15*8]              ; l->coff[i]
    mov rdx, [rsp+E_FT]
    xor ecx, ecx
    call fields_table
    mov rcx, [rsp+E_CF]
    mov [rcx+r15*4], eax              ; cf[i] = fields_table(...)
.en_next:
    inc r15d
    jmp .en_case
.en_cases_done:
    mov rax, [rsp+E_NC]
    lea rdi, [rax*4+4]
    call xalloc
    mov [rsp+E_CN], rax               ; cn = xalloc(sizeof(int) * (ncases + 1))
    xor r15d, r15d
.en_name:
    cmp r15d, [r13+TypeInfo.ncases]
    jge .en_names_done
    movsxd rax, r15d
    imul rax, rax, Case_size
    add rax, [r13+TypeInfo.cases]
    mov rdi, [rax+Case.name]
    call name_label
    mov rcx, [rsp+E_CN]
    mov [rcx+r15*4], eax              ; cn[i] = name_label(ti->cases[i].name)
    inc r15d
    jmp .en_name
.en_names_done:
    lea r14, [segs+SEG_RO*Bytes_size]
    mov rdi, r14
    mov esi, 8
    call bytes_align
    call new_label
    mov [rsp+E_CASES], eax
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    xor r15d, r15d
.en_row:                              ; { name, field count (boxed only), field table }
    cmp r15d, [r13+TypeInfo.ncases]
    jge .write
    mov rax, [rsp+E_CN]
    mov esi, [rax+r15*4]
    mov edi, SEG_RO
    call put_addr
    xor esi, esi
    cmp dword [rsp+E_BOXED], 0
    je .en_count
    movsxd rax, r15d
    imul rax, rax, Case_size
    add rax, [r13+TypeInfo.cases]
    movsxd rsi, dword [rax+Case.nfields]
.en_count:
    mov rdi, r14
    call put64
    mov rax, [rsp+E_CF]
    mov esi, [rax+r15*4]
    mov edi, SEG_RO
    call put_addr
    inc r15d
    jmp .en_row

.write:                               ; the csn_type itself: CSN_T_WORDS words
    lea r14, [segs+SEG_RO*Bytes_size]
    mov rdi, r14
    mov esi, 8
    call bytes_align
    mov edi, [rsp+E_TD]
    mov esi, SEG_RO
    movsxd rdx, dword [r14+Bytes.len]
    call bind_label_at
    cmp dword [rbx+Type.kind], TY_CLASS   ; CSN_T_SIZE: 8 for a class or a boxed enum, else the size
    je .size_eight
    mov rdi, rbx
    call type_is_boxed_enum
    test al, al
    jne .size_eight
    movsxd rsi, dword [r12+TL.size]
    jmp .size_put
.size_eight:
    mov esi, 8
.size_put:
    mov rdi, r14
    call put64
    mov edi, SEG_RO
    mov esi, [rsp+E_RET]              ; CSN_T_RETAIN
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+E_REL]              ; CSN_T_RELEASE
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+E_EQ]               ; CSN_T_EQ
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+E_HASH]             ; CSN_T_HASH
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+E_SHOW]             ; CSN_T_SHOW
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+E_CMP]              ; CSN_T_CMP
    call put_addr
    mov rdi, rbx
    call kind_of
    movsxd rsi, eax
    mov rdi, r14
    call put64                        ; CSN_T_KIND
    mov edi, SEG_RO
    mov esi, [rsp+E_ELEM]             ; CSN_T_ELEM
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+E_VAL]              ; CSN_T_VAL
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+E_NAME]             ; CSN_T_NAME
    call put_addr
    mov rdi, r14
    mov rsi, [rsp+E_NF]               ; CSN_T_NFIELDS
    call put64
    mov edi, SEG_RO
    mov esi, [rsp+E_FIELDS]           ; CSN_T_FIELDS
    call put_addr
    mov rdi, r14
    mov rsi, [rsp+E_NC]               ; CSN_T_NCASES
    call put64
    mov edi, SEG_RO
    mov esi, [rsp+E_CASES]            ; CSN_T_CASES
    call put_addr
    mov edi, SEG_RO
    mov esi, [rsp+E_CMPFN]            ; CSN_T_CMPFN
    call put_addr
    mov edi, SEG_RO
    mov esi, [r12+TL.cls]             ; CSN_T_CLS
    call put_addr
    mov rdi, r14
    movsxd rsi, dword [r12+TL.voff]   ; CSN_T_VOFF
    call put64
    mov rdi, r14
    movsxd rsi, dword [r12+TL.objsize] ; CSN_T_OBJSIZE
    call put64
    add rsp, 128
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; int record_td(int n, int *off, Type **ft)       edi = n, rsi = off, rdx = ft
;   A record descriptor for fields at the given offsets (closure captures): only the kind
;   (CSN_RECORD), the field count and the field table are set.
;   ebx = n, r12d = the fields table's label / the descriptor's label, r13 = d, r14d = i
record_td:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov ebx, edi
    xor ecx, ecx
    call fields_table
    mov r12d, eax
    lea r13, [segs+SEG_RO*Bytes_size]
    mov rdi, r13
    mov esi, 8
    call bytes_align
    call new_label
    mov r14d, eax                     ; l
    mov edi, eax
    mov esi, SEG_RO
    movsxd rdx, dword [r13+Bytes.len]
    call bind_label_at
    mov ecx, CSN_T_KIND / 8           ; the words before the kind
    call zero_words
    mov rdi, r13
    mov esi, CSN_RECORD
    call put64
    mov ecx, (CSN_T_NFIELDS - CSN_T_KIND) / 8 - 1    ; elem, val, name
    call zero_words
    mov rdi, r13
    movsxd rsi, ebx
    call put64                        ; nfields
    mov edi, SEG_RO
    mov esi, r12d
    call put_addr                     ; fields
    mov ecx, (CSN_T_WORDS * 8 - CSN_T_NCASES) / 8    ; ncases .. objsize
    call zero_words
    mov eax, r14d
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; Local: void zero_words(int count)   ecx = count; writes that many zero words to the
;   read-only segment.   rbx = d, r12d = count (saved here: the caller's own registers are
;   not touched)
zero_words:
    push rbx
    push r12
    sub rsp, 8
    mov r12d, ecx
    lea rbx, [segs+SEG_RO*Bytes_size]
.loop:
    test r12d, r12d
    jle .done
    mov rdi, rbx
    xor esi, esi
    call put64
    dec r12d
    jmp .loop
.done:
    add rsp, 8
    pop r12
    pop rbx
    ret

; void rec_drop_thunk_at(int label, int rec)       edi = label, esi = rec
;   The drop function of a record: thunk_at(label, rec, 1, "csn_rec_drop")
rec_drop_thunk_at:
    sub rsp, 8
    mov edx, 1
    lea rcx, [str_rec_drop]
    call thunk_at
    add rsp, 8
    ret

; int enum_const_label(Type *t, int idx)      rdi = t, esi = idx
;   The shared constant block { rc = -1, tag = idx } in the data segment of a boxed enum
;   case that carries no data (made on first use).
;   rbx = l (TL), r12d = idx, r13 = d, r14d = i
enum_const_label:
    push rbx
    push r12
    push r13
    push r14
    sub rsp, 8
    mov r12d, esi
    call tl
    mov rbx, rax
    cmp qword [rbx+TL.consts], 0
    jne .have_table
    movsxd rax, dword [rbx+TL.ncase]
    lea rdi, [rax*4+4]
    call xalloc
    mov [rbx+TL.consts], rax          ; l->consts = xalloc(sizeof(int) * (ncase + 1))
    xor r14d, r14d
.init:
    cmp r14d, [rbx+TL.ncase]
    jge .have_table
    mov rax, [rbx+TL.consts]
    mov dword [rax+r14*4], -1
    inc r14d
    jmp .init
.have_table:
    mov rax, [rbx+TL.consts]
    movsxd rcx, r12d
    cmp dword [rax+rcx*4], 0
    jge .out
    lea r13, [segs+SEG_DATA*Bytes_size]
    mov rdi, r13
    mov esi, 16
    call bytes_align
    call new_label
    mov rcx, [rbx+TL.consts]
    movsxd rdx, r12d
    mov [rcx+rdx*4], eax
    mov edi, eax
    mov esi, SEG_DATA
    movsxd rdx, dword [r13+Bytes.len]
    call bind_label_at
    mov rdi, r13
    mov rsi, -1
    call put64                        ; rc = -1
    mov rdi, r13
    movsxd rsi, r12d
    call put64                        ; the tag
.out:
    mov rax, [rbx+TL.consts]
    movsxd rcx, r12d
    mov eax, [rax+rcx*4]
    add rsp, 8
    pop r14
    pop r13
    pop r12
    pop rbx
    ret

; void emit_type_tables(void)
;   Writes the descriptor of every queued type; writing one may queue more, so the length is
;   read afresh each time round.   ebx = i
emit_type_tables:
    push rbx
    xor ebx, ebx
.loop:
    cmp ebx, [td_queue+Vec_len]
    jge .done
    mov rax, [td_queue+Vec_data]
    mov rdi, [rax+rbx*8]
    call emit_td
    inc ebx
    jmp .loop
.done:
    pop rbx
    ret

section .note.GNU-stack noexec
