// The native x86-64 code generator: shared declarations.
#ifndef CSAFE_X64_H
#define CSAFE_X64_H
#include "core.h"
#include "x64_abi.h"

// ---------------------------------------------------------------- output segments, labels, fixups (x64_enc.c)

enum { SEG_CODE, SEG_RO, SEG_DATA, SEG_ABS, NSEG };    // SEG_ABS: absolute addresses (the run-time image)
typedef struct { uint8_t *d; int len, cap; } Bytes;
extern Bytes segs[NSEG];
extern uint64_t seg_base[NSEG];
#define CODE (&segs[SEG_CODE])

void bytes_put(Bytes *b, const void *p, int n);
void bytes_zero(Bytes *b, int n);
void bytes_align(Bytes *b, int a);
void put8(Bytes *b, uint8_t v);
void put32(Bytes *b, uint32_t v);
void put64(Bytes *b, uint64_t v);

int new_label(void);
void bind_label(int l);                        // to the current code position
void bind_label_at(int l, int seg, int64_t off);
bool label_bound(int l);
uint64_t label_addr(int l);                    // after layout
int label_seg(int l);
int64_t label_off(int l);
int abs_label(uint64_t addr);                  // a label for an absolute address

enum { FX_REL32, FX_ABS32, FX_ABS64 };
void fixup(int kind, int seg, int pos, int label, int64_t addend);
void apply_fixups(void);

// ---------------------------------------------------------------- instructions

enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15 };
enum { CC_O, CC_NO, CC_B, CC_AE, CC_E, CC_NE, CC_BE, CC_A, CC_S, CC_NS, CC_P, CC_NP, CC_L, CC_GE, CC_LE, CC_G };

// a memory operand: [base + index*scale + disp], or an absolute address (base < 0) at label + disp
typedef struct { int base, index, scale; int32_t disp; int label; } Mem;
Mem mb(int base, int32_t disp);
Mem mbi(int base, int index, int scale, int32_t disp);
Mem mabs(int label, int32_t disp);

enum { ALU_ADD = 0, ALU_OR = 1, ALU_AND = 4, ALU_SUB = 5, ALU_XOR = 6, ALU_CMP = 7 };

void x_mov_rr(int d, int s);
void x_mov_rr32(int d, int s);
void x_load(int d, Mem m, int size, bool sign);   // size 1/2/4/8, extended to 64 bits
void x_store(Mem m, int s, int size);
void x_mov_ri(int d, int64_t v);
void x_mov_mi(Mem m, int32_t v, int size);
void x_lea(int d, Mem m);
void x_lea_label(int d, int label);                // d = address of label (32-bit absolute)
void x_alu_rr(int op, int d, int s);
void x_alu_rr32(int op, int d, int s);
void x_alu_rm(int op, int d, Mem m);
void x_alu_ri(int op, int d, int64_t v);           // v must fit in 32 bits (sign-extended)
void x_alu_mi(int op, Mem m, int32_t v);
void x_cmp_m32i(Mem m, int32_t v);                 // compares the 4 bytes at m
void x_test_rr(int a, int b);
void x_imul_rr(int d, int s);
void x_imul_rri(int d, int s, int32_t v);
void x_unary(int ext, int r);                       // F7 /ext: 2 not, 3 neg, 4 mul, 5 imul, 6 div, 7 idiv
void x_cqo(void);
void x_shift_cl(int ext, int r);                    // D3 /ext: 4 shl, 5 shr, 7 sar
void x_shift_ri(int ext, int r, int n);
void x_setcc(int cc, int r);                        // r = 0/1 (zero-extended)
void x_movzx8(int d, int s);
void x_ext(int r, int size, bool sign);             // sign/zero-extend the low `size` bytes of r
void x_inc_m(Mem m);
void x_dec_m(Mem m);
void x_lock(void);                                  // prefix: the next instruction changes memory atomically
void x_fs(void);                                    // prefix: the next instruction's memory operand is counted from the thread pointer
void x_push(int r);
void x_pop(int r);
void x_ret(void);
void x_leave(void);
void x_jmp(int label);
void x_jcc(int cc, int label);
void x_call(int label);
void x_call_r(int r);
void x_jmp_r(int r);
void x_ud2(void);
void x_cmov(int cc, int d, int s);

// SSE: fx 0 = double (sd), 1 = float (ss)
void x_movf_rm(int x, Mem m, int f32);
void x_movf_mr(Mem m, int x, int f32);
void x_movf_rr(int d, int s);
void x_fop(int op, int d, int s, int f32);         // op: 0x58 add, 0x59 mul, 0x5C sub, 0x5E div, 0x51 sqrt
void x_fop_m(int op, int d, Mem m, int f32);
void x_ucomi(int a, int b, int f32);
void x_cvtsi2f(int x, int r, int f32);
void x_cvttf2si(int r, int x, int f32);
void x_cvtf2f(int d, int s, int to_f32);
void x_movq_xr(int x, int r);
void x_movq_rx(int r, int x);
void x_xorp(int d, int s);
void x_andp(int d, int s);

// ---------------------------------------------------------------- the run-time image and the executable (x64_elf.c)

void rt_load_image(const char *path);
uint64_t rt_sym(const char *name);               // address of a symbol in the image; stops the compiler if missing
int64_t rt_word(const char *name);               // the 8 bytes the image's file holds at that symbol
uint64_t rt_image_end(void);
void write_executable(const char *out, uint64_t entry, uint64_t locs, uint64_t prog_flags);

// ---------------------------------------------------------------- emit_c.c helpers this generator shares
void find_unique_locals(Func *f);
bool uq_is_fresh(CExpr *e);
CExpr *concat_build(CExpr *e);                   // `a + string(n)` and the like as one text form, or NULL

// ---------------------------------------------------------------- entry
void x64_build(const char *out);
#endif
