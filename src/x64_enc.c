// The native code generator's machine-code encoder: output segments, labels,
// fixups, and the x86-64 instructions the generator uses.
#include "x64.h"

Bytes segs[NSEG];
uint64_t seg_base[NSEG];

void bytes_put(Bytes *b, const void *p, int n) {
    if (b->len + n > b->cap) {
        int nc = b->cap ? b->cap * 2 : 4096;
        while (nc < b->len + n) nc *= 2;
        b->d = xgrow(b->d, (size_t)b->cap, (size_t)nc);
        b->cap = nc;
    }
    if (p) memcpy(b->d + b->len, p, (size_t)n);
    else memset(b->d + b->len, 0, (size_t)n);
    b->len += n;
}
void bytes_zero(Bytes *b, int n) { bytes_put(b, NULL, n); }
void bytes_align(Bytes *b, int a) { while (b->len % a) put8(b, 0); }
void put8(Bytes *b, uint8_t v) { bytes_put(b, &v, 1); }
void put32(Bytes *b, uint32_t v) { bytes_put(b, &v, 4); }
void put64(Bytes *b, uint64_t v) { bytes_put(b, &v, 8); }

// ---------------------------------------------------------------- labels and fixups

static VEC(int) lab_seg;
static VEC(int64_t) lab_off;

int new_label(void) {
    vec_push(lab_seg, -1);
    vec_push(lab_off, 0);
    return lab_seg.len - 1;
}
void bind_label_at(int l, int seg, int64_t off) { lab_seg.data[l] = seg; lab_off.data[l] = off; }
void bind_label(int l) { bind_label_at(l, SEG_CODE, CODE->len); }
bool label_bound(int l) { return lab_seg.data[l] >= 0; }
int label_seg(int l) { return lab_seg.data[l]; }
int64_t label_off(int l) { return lab_off.data[l]; }
uint64_t label_addr(int l) {
    if (lab_seg.data[l] < 0) fatal("internal error: native code generator: label %d was never placed", l);
    return seg_base[lab_seg.data[l]] + (uint64_t)lab_off.data[l];
}
int abs_label(uint64_t addr) { int l = new_label(); bind_label_at(l, SEG_ABS, (int64_t)addr); return l; }

typedef struct { int kind, seg, pos, label; int64_t addend; } Fixup;
static VEC(Fixup) fixups;
void fixup(int kind, int seg, int pos, int label, int64_t addend) {
    Fixup f = { kind, seg, pos, label, addend };
    vec_push(fixups, f);
}
void apply_fixups(void) {
    for (int i = 0; i < fixups.len; i++) {
        Fixup *f = &fixups.data[i];
        uint8_t *p = segs[f->seg].d + f->pos;
        uint64_t target = label_addr(f->label) + (uint64_t)f->addend;
        if (f->kind == FX_REL32) {
            int64_t rel = (int64_t)target - (int64_t)(seg_base[f->seg] + (uint64_t)f->pos + 4);
            if (rel != (int32_t)rel) fatal("internal error: native code generator: jump out of range");
            int32_t v = (int32_t)rel;
            memcpy(p, &v, 4);
        } else if (f->kind == FX_ABS32) {
            if (target > 0x7fffffffu) fatal("internal error: native code generator: address out of range");
            uint32_t v = (uint32_t)target;
            memcpy(p, &v, 4);
        } else {
            memcpy(p, &target, 8);
        }
    }
}

// ---------------------------------------------------------------- operands

Mem mb(int base, int32_t disp) { Mem m = { base, -1, 1, disp, -1 }; return m; }
Mem mbi(int base, int index, int scale, int32_t disp) { Mem m = { base, index, scale, disp, -1 }; return m; }
Mem mabs(int label, int32_t disp) { Mem m = { -1, -1, 1, disp, label }; return m; }

static void emit_mem(int reg, Mem m) {
    Bytes *c = CODE;
    int r = (reg & 7) << 3;
    int sc = m.scale == 8 ? 3 : m.scale == 4 ? 2 : m.scale == 2 ? 1 : 0;
    if (m.base < 0) {
        put8(c, (uint8_t)(0x04 | r));
        if (m.index >= 0) put8(c, (uint8_t)((sc << 6) | ((m.index & 7) << 3) | 5));
        else put8(c, 0x25);
        if (m.label >= 0) fixup(FX_ABS32, SEG_CODE, c->len, m.label, m.disp);
        put32(c, (uint32_t)m.disp);
        return;
    }
    bool sib = m.index >= 0 || (m.base & 7) == 4;
    int mod = (m.disp == 0 && (m.base & 7) != 5) ? 0 : (m.disp >= -128 && m.disp <= 127) ? 1 : 2;
    put8(c, (uint8_t)((mod << 6) | r | (sib ? 4 : (m.base & 7))));
    if (sib) put8(c, (uint8_t)((sc << 6) | (((m.index >= 0 ? m.index : 4) & 7) << 3) | (m.base & 7)));
    if (mod == 1) put8(c, (uint8_t)(int8_t)m.disp);
    else if (mod == 2) put32(c, (uint32_t)m.disp);
}

// prefix, REX (w, and register extensions), opcode bytes, then ModRM
static void ins(int pfx, int w, const char *op, int nop, int reg, int rm, const Mem *m, bool byte_regs) {
    Bytes *c = CODE;
    if (pfx) put8(c, (uint8_t)pfx);
    int rex = (w ? 8 : 0) | ((reg & 8) ? 4 : 0);
    if (m) {
        if (m->index >= 0 && (m->index & 8)) rex |= 2;
        if (m->base >= 0 && (m->base & 8)) rex |= 1;
    } else if (rm & 8) rex |= 1;
    bool force = byte_regs && ((!m && rm >= 4 && rm < 8) || (reg >= 4 && reg < 8));
    if (rex || force) put8(c, (uint8_t)(0x40 | rex));
    for (int i = 0; i < nop; i++) put8(c, (uint8_t)op[i]);
    if (m) emit_mem(reg, *m);
    else put8(c, (uint8_t)(0xC0 | ((reg & 7) << 3) | (rm & 7)));
}
#define OP1(a) (const char[]){ (char)(a) }, 1
#define OP2(a, b) (const char[]){ (char)(a), (char)(b) }, 2

// ---------------------------------------------------------------- integer instructions

void x_mov_rr(int d, int s) { if (d != s) ins(0, 1, OP1(0x89), s, d, NULL, false); }
void x_mov_rr32(int d, int s) { ins(0, 0, OP1(0x89), s, d, NULL, false); }

void x_load(int d, Mem m, int size, bool sign) {
    switch (size) {
    case 1: ins(0, sign, OP2(0x0F, sign ? 0xBE : 0xB6), d, 0, &m, false); break;
    case 2: ins(0, sign, OP2(0x0F, sign ? 0xBF : 0xB7), d, 0, &m, false); break;
    case 4: if (sign) ins(0, 1, OP1(0x63), d, 0, &m, false); else ins(0, 0, OP1(0x8B), d, 0, &m, false); break;
    default: ins(0, 1, OP1(0x8B), d, 0, &m, false); break;
    }
}
void x_store(Mem m, int s, int size) {
    switch (size) {
    case 1: ins(0, 0, OP1(0x88), s, 0, &m, true); break;
    case 2: ins(0x66, 0, OP1(0x89), s, 0, &m, false); break;
    case 4: ins(0, 0, OP1(0x89), s, 0, &m, false); break;
    default: ins(0, 1, OP1(0x89), s, 0, &m, false); break;
    }
}
void x_mov_ri(int d, int64_t v) {
    Bytes *c = CODE;
    if (v == 0) { ins(0, 0, OP1(0x31), d, d, NULL, false); return; }
    if (v > 0 && v <= 0xffffffffLL) {
        if (d & 8) put8(c, 0x41);
        put8(c, (uint8_t)(0xB8 + (d & 7)));
        put32(c, (uint32_t)v);
        return;
    }
    if (v == (int32_t)v) { ins(0, 1, OP1(0xC7), 0, d, NULL, false); put32(c, (uint32_t)(int32_t)v); return; }
    put8(c, (uint8_t)(0x48 | ((d & 8) ? 1 : 0)));
    put8(c, (uint8_t)(0xB8 + (d & 7)));
    put64(c, (uint64_t)v);
}
void x_mov_mi(Mem m, int32_t v, int size) {
    switch (size) {
    case 1: ins(0, 0, OP1(0xC6), 0, 0, &m, false); put8(CODE, (uint8_t)v); break;
    case 2: ins(0x66, 0, OP1(0xC7), 0, 0, &m, false); put8(CODE, (uint8_t)v); put8(CODE, (uint8_t)(v >> 8)); break;
    case 4: ins(0, 0, OP1(0xC7), 0, 0, &m, false); put32(CODE, (uint32_t)v); break;
    default: ins(0, 1, OP1(0xC7), 0, 0, &m, false); put32(CODE, (uint32_t)v); break;
    }
}
void x_lea(int d, Mem m) { ins(0, 1, OP1(0x8D), d, 0, &m, false); }
void x_lea_label(int d, int label) {
    Bytes *c = CODE;
    if (d & 8) put8(c, 0x41);
    put8(c, (uint8_t)(0xB8 + (d & 7)));
    fixup(FX_ABS32, SEG_CODE, c->len, label, 0);
    put32(c, 0);
}
void x_alu_rr(int op, int d, int s) { ins(0, 1, OP1(op * 8 + 1), s, d, NULL, false); }
void x_alu_rr32(int op, int d, int s) { ins(0, 0, OP1(op * 8 + 1), s, d, NULL, false); }
void x_alu_rm(int op, int d, Mem m) { ins(0, 1, OP1(op * 8 + 3), d, 0, &m, false); }
void x_alu_ri(int op, int d, int64_t v) {
    if (v >= -128 && v <= 127) { ins(0, 1, OP1(0x83), op, d, NULL, false); put8(CODE, (uint8_t)(int8_t)v); }
    else { ins(0, 1, OP1(0x81), op, d, NULL, false); put32(CODE, (uint32_t)(int32_t)v); }
}
void x_alu_mi(int op, Mem m, int32_t v) {
    if (v >= -128 && v <= 127) { ins(0, 1, OP1(0x83), op, 0, &m, false); put8(CODE, (uint8_t)(int8_t)v); }
    else { ins(0, 1, OP1(0x81), op, 0, &m, false); put32(CODE, (uint32_t)v); }
}
void x_cmp_m32i(Mem m, int32_t v) {
    if (v >= -128 && v <= 127) { ins(0, 0, OP1(0x83), ALU_CMP, 0, &m, false); put8(CODE, (uint8_t)(int8_t)v); }
    else { ins(0, 0, OP1(0x81), ALU_CMP, 0, &m, false); put32(CODE, (uint32_t)v); }
}
void x_test_rr(int a, int b) { ins(0, 1, OP1(0x85), b, a, NULL, false); }
void x_imul_rr(int d, int s) { ins(0, 1, OP2(0x0F, 0xAF), d, s, NULL, false); }
void x_imul_rri(int d, int s, int32_t v) {
    if (v >= -128 && v <= 127) { ins(0, 1, OP1(0x6B), d, s, NULL, false); put8(CODE, (uint8_t)(int8_t)v); }
    else { ins(0, 1, OP1(0x69), d, s, NULL, false); put32(CODE, (uint32_t)v); }
}
void x_unary(int ext, int r) { ins(0, 1, OP1(0xF7), ext, r, NULL, false); }
void x_cqo(void) { put8(CODE, 0x48); put8(CODE, 0x99); }
void x_shift_cl(int ext, int r) { ins(0, 1, OP1(0xD3), ext, r, NULL, false); }
void x_shift_ri(int ext, int r, int n) { ins(0, 1, OP1(0xC1), ext, r, NULL, false); put8(CODE, (uint8_t)n); }
void x_movzx8(int d, int s) { ins(0, 0, OP2(0x0F, 0xB6), d, s, NULL, true); }
void x_setcc(int cc, int r) { ins(0, 0, OP2(0x0F, 0x90 + cc), 0, r, NULL, true); x_movzx8(r, r); }
void x_ext(int r, int size, bool sign) {
    switch (size) {
    case 1: ins(0, sign, OP2(0x0F, sign ? 0xBE : 0xB6), r, r, NULL, true); break;
    case 2: ins(0, sign, OP2(0x0F, sign ? 0xBF : 0xB7), r, r, NULL, false); break;
    case 4: if (sign) ins(0, 1, OP1(0x63), r, r, NULL, false); else x_mov_rr32(r, r); break;
    default: break;
    }
}
void x_inc_m(Mem m) { ins(0, 1, OP1(0xFF), 0, 0, &m, false); }
void x_dec_m(Mem m) { ins(0, 1, OP1(0xFF), 1, 0, &m, false); }
void x_lock(void) { put8(CODE, 0xF0); }
void x_fs(void) { put8(CODE, 0x64); }
void x_push(int r) { if (r & 8) put8(CODE, 0x41); put8(CODE, (uint8_t)(0x50 + (r & 7))); }
void x_pop(int r) { if (r & 8) put8(CODE, 0x41); put8(CODE, (uint8_t)(0x58 + (r & 7))); }
void x_ret(void) { put8(CODE, 0xC3); }
void x_leave(void) { put8(CODE, 0xC9); }
void x_jmp(int label) { put8(CODE, 0xE9); fixup(FX_REL32, SEG_CODE, CODE->len, label, 0); put32(CODE, 0); }
void x_jcc(int cc, int label) { put8(CODE, 0x0F); put8(CODE, (uint8_t)(0x80 + cc)); fixup(FX_REL32, SEG_CODE, CODE->len, label, 0); put32(CODE, 0); }
void x_call(int label) { put8(CODE, 0xE8); fixup(FX_REL32, SEG_CODE, CODE->len, label, 0); put32(CODE, 0); }
void x_call_r(int r) { ins(0, 0, OP1(0xFF), 2, r, NULL, false); }
void x_jmp_r(int r) { ins(0, 0, OP1(0xFF), 4, r, NULL, false); }
void x_ud2(void) { put8(CODE, 0x0F); put8(CODE, 0x0B); }
void x_cmov(int cc, int d, int s) { ins(0, 1, OP2(0x0F, 0x40 + cc), d, s, NULL, false); }

// ---------------------------------------------------------------- SSE

void x_movf_rm(int x, Mem m, int f32) { ins(f32 ? 0xF3 : 0xF2, 0, OP2(0x0F, 0x10), x, 0, &m, false); }
void x_movf_mr(Mem m, int x, int f32) { ins(f32 ? 0xF3 : 0xF2, 0, OP2(0x0F, 0x11), x, 0, &m, false); }
void x_movf_rr(int d, int s) { if (d != s) ins(0x66, 0, OP2(0x0F, 0x28), d, s, NULL, false); }
void x_fop(int op, int d, int s, int f32) { ins(f32 ? 0xF3 : 0xF2, 0, OP2(0x0F, op), d, s, NULL, false); }
void x_fop_m(int op, int d, Mem m, int f32) { ins(f32 ? 0xF3 : 0xF2, 0, OP2(0x0F, op), d, 0, &m, false); }
void x_ucomi(int a, int b, int f32) { ins(f32 ? 0 : 0x66, 0, OP2(0x0F, 0x2E), a, b, NULL, false); }
void x_cvtsi2f(int x, int r, int f32) { ins(f32 ? 0xF3 : 0xF2, 1, OP2(0x0F, 0x2A), x, r, NULL, false); }
void x_cvttf2si(int r, int x, int f32) { ins(f32 ? 0xF3 : 0xF2, 1, OP2(0x0F, 0x2C), r, x, NULL, false); }
void x_cvtf2f(int d, int s, int to_f32) { ins(to_f32 ? 0xF2 : 0xF3, 0, OP2(0x0F, 0x5A), d, s, NULL, false); }
void x_movq_xr(int x, int r) { ins(0x66, 1, OP2(0x0F, 0x6E), x, r, NULL, false); }
void x_movq_rx(int r, int x) { ins(0x66, 1, OP2(0x0F, 0x7E), x, r, NULL, false); }
void x_xorp(int d, int s) { ins(0x66, 0, OP2(0x0F, 0x57), d, s, NULL, false); }
void x_andp(int d, int s) { ins(0x66, 0, OP2(0x0F, 0x54), d, s, NULL, false); }
