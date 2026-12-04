// The native code generator: turns the checked program (core.h) into x86-64
// machine code, following the same rules as emit_c.c (which is the reference):
// evaluating an expression gives an owned value; a callee owns its parameters and
// releases them; run-time functions only borrow.
//
// Code shape: every variable and temporary lives in a slot of the stack frame
// (rbp-relative); scalar results travel in rax / xmm0; values bigger than a word
// (tuples, structs, ranges, interface values, optionals held by value) live in
// memory and are passed by pointer. Calls follow the System V convention for
// scalars; a result bigger than a word is written through a hidden first pointer.
#include "x64_gen.h"

extern Func *init_func;

static bool chk(CExpr *e) { return e->checked && !(e->proved && !opt_checked); }
// In a parallel task: the index must stay in the pass's own stripe, unless that was proved.
static bool par_chk(CExpr *e) { return e->par_check && !(e->par_proved && !opt_checked); }
static int al(int n, int a) { return (n + a - 1) / a * a; }

// ---------------------------------------------------------------- locations of values

typedef enum { L_NONE, L_IMM, L_ADDR, L_FRAME, L_IND, L_ABS, L_REG, L_XREG, L_RMEM } LK;
// L_IMM: the value itself; L_ADDR: the value is the address label+disp;
// L_FRAME: memory at [rbp+off]; L_IND: memory at [[rbp+off]+disp]; L_ABS: memory at label+disp;
// L_REG / L_XREG: a variable kept in a register (whole numbers and floats only);
// L_RMEM: memory at [reg+disp], for a pointer held in a scratch register for a short while
typedef struct { LK k; int64_t imm; int off; int32_t disp; int label; int reg; } VL;

static VL limm(int64_t v) { VL l = { L_IMM, v, 0, 0, -1 }; return l; }
static VL laddr(int label) { VL l = { L_ADDR, 0, 0, 0, label }; return l; }
static VL lframe(int off) { VL l = { L_FRAME, 0, off, 0, -1 }; return l; }
static VL lind(int off, int32_t disp) { VL l = { L_IND, 0, off, disp, -1 }; return l; }
static VL labs_(int label, int32_t disp) { VL l = { L_ABS, 0, 0, disp, label }; return l; }
static bool is_mem(VL l) { return l.k == L_FRAME || l.k == L_IND || l.k == L_ABS || l.k == L_RMEM; }
static bool simple_loc(CExpr *e, VL *out);
static VL lreg(int r) { VL l = { L_REG, 0, 0, 0, -1, r }; return l; }
static VL lxreg(int x) { VL l = { L_XREG, 0, 0, 0, -1, x }; return l; }

static VL lplus(VL l, int d) {
    switch (l.k) {
    case L_FRAME: l.off += d; break;
    case L_IND: case L_ABS: case L_RMEM: l.disp += d; break;
    default: fatal("internal error: native code generator: offset into a value that is not in memory");
    }
    return l;
}

static Mem lmem(VL l, int scratch) {
    switch (l.k) {
    case L_FRAME: return mb(RBP, l.off);
    case L_IND: x_load(scratch, mb(RBP, l.off), 8, false); return mb(scratch, l.disp);
    case L_ABS: return mabs(l.label, l.disp);
    case L_RMEM: return mb(l.reg, l.disp);
    default: fatal("internal error: native code generator: not a memory location");
    }
}

static void lea_loc(int r, VL l) {
    switch (l.k) {
    case L_FRAME: x_lea(r, mb(RBP, l.off)); break;
    case L_IND: x_load(r, mb(RBP, l.off), 8, false); if (l.disp) x_lea(r, mb(r, l.disp)); break;
    case L_ABS: x_lea(r, mabs(l.label, l.disp)); break;
    case L_ADDR: x_lea(r, mabs(l.label, l.disp)); break;
    case L_RMEM: x_lea(r, mb(l.reg, l.disp)); break;
    default: fatal("internal error: native code generator: address of a value that is not in memory");
    }
}

// ---------------------------------------------------------------- the current function

static Func *fn;
static int fdepth, fmax, out_max;
static bool frame_overflow;         // the variables of this function would take more than a gigabyte
static int ret_label, top_label;
static int sret_slot = 0, self_slot = 0;
static PMap var_locs;

static int tmp(int size, int align) {
    if (size < 1) size = 1;
    if (align < 1) align = 1;
    if ((int64_t)fdepth + size + align > (1 << 30)) { frame_overflow = true; return -fdepth; }
    fdepth = al(fdepth + size, align);
    if (fdepth > fmax) fmax = fdepth;
    return -fdepth;
}
static VL tmp_for(Type *t) {
    TL *l = tl(t);
    return lframe(tmp(l->size < 8 ? 8 : l->size, 8));
}
static VL tmp8(void) { return lframe(tmp(8, 8)); }

static void set_var(CVar *v, VL l) {
    VL *p = xalloc(sizeof *p);
    *p = l;
    pmap_put(&var_locs, v, p);
}
static VL var_loc(CVar *v) {
    VL *p = pmap_get(&var_locs, v);
    if (p) return *p;
    if (v->is_global) {
        // globals live in the data segment, zero until the initializer runs
        Bytes *d = &segs[SEG_DATA];
        TL *l = tl(v->type);
        bytes_align(d, l->align < 8 ? 8 : l->align);
        int lab = new_label();
        bind_label_at(lab, SEG_DATA, d->len);
        bytes_zero(d, l->size < 8 ? 8 : l->size);
        set_var(v, labs_(lab, 0));
        return labs_(lab, 0);
    }
    fatal("internal error: native code generator: variable `%s` has no storage", v->name);
}

// ---------------------------------------------------------------- source locations for stops

typedef struct { int file, line, col; const char *fn; } LocKey;     // fn: the function the place is in, as a stop names it
static VEC(LocKey) locs;
static int locid(Loc l) {
    for (int i = locs.len - 1; i >= 0 && i >= locs.len - 64; i--)
        if (locs.data[i].file == l.file && locs.data[i].line == l.line && locs.data[i].col == l.col) return i;
    LocKey k = { l.file, l.line, l.col, func_shown(fn) };
    vec_push(locs, k);
    return locs.len - 1;
}

// ---------------------------------------------------------------- stops: cold code at the end of each function

enum { ST_ARITH, ST_MULU, ST_SHIFT, ST_INDEX, ST_INDEX_END, ST_FIT, ST_INDEX_ARR,
       ST_RC_INC, ST_RC_DEC };      // not stops: a count changed while tasks run (see retain_rax, release_rax)
typedef struct { int label, kind, loc, a; int64_t b; int areg; VL bv; Type *bt; } Stub;
static VEC(Stub) stubs;

static int stub(int kind, int loc, int a, int64_t b) {
    Stub s = { new_label(), kind, loc, a, b, -1, { 0 }, NULL };
    vec_push(stubs, s);
    return s.label;
}

// Arithmetic that does not fit, or divides by zero. `code` is for cs_stop_arith (core.h); the
// left operand, or with AR_RESULT the result the machine worked out, is in register `areg`
// (-1: none), and the right operand at `bv`, of type `bt` (NULL: none). The stub reads them
// where they are when the jump to it is made, so the code that passes keeps nothing extra.
static int arith_stub(int loc, int code, int areg, VL bv, Type *bt) {
    Stub s = { new_label(), ST_ARITH, loc, code, 0, areg, bv, bt };
    vec_push(stubs, s);
    return s.label;
}

// The same when the left operand is a number written in the source.
static int arith_stub_lit(int loc, int code, int64_t a, VL bv, Type *bt) {
    Stub s = { new_label(), ST_ARITH, loc, code, a, -2, bv, bt };
    vec_push(stubs, s);
    return s.label;
}

static void load_int(int r, VL l, Type *t);

static void emit_stubs(void) {
    for (int i = 0; i < stubs.len; i++) {
        Stub *s = &stubs.data[i];
        bind_label(s->label);
        // the count of the block in rax, changed atomically; a = where to go on, b = where the block is freed
        if (s->kind == ST_RC_INC) { x_lock(); x_inc_m(mb(RAX, 0)); x_jmp(s->a); continue; }
        if (s->kind == ST_RC_DEC) { x_lock(); x_dec_m(mb(RAX, 0)); x_jcc(CC_NE, s->a); x_jmp((int)s->b); continue; }
        switch (s->kind) {
        case ST_ARITH:       // (r10 is free here: the right operand is never in it)
            if (s->areg >= 0 && s->areg != R10) x_mov_rr(R10, s->areg);
            if (s->bt) load_int(RSI, s->bv, s->bt); else x_mov_ri(RSI, 0);
            if (s->areg >= 0) x_mov_rr(RDI, R10); else x_mov_ri(RDI, s->areg == -2 ? s->b : 0);
            x_mov_ri(RDX, s->loc); x_mov_ri(RCX, s->a);
            x_call(rt("csn_stop_arith"));
            break;
        case ST_MULU:        // rdx:rax the whole product, rcx the right operand
            x_mov_rr(RDI, RAX); x_mov_rr(RSI, RDX); x_mov_rr(RDX, RCX); x_mov_ri(RCX, s->loc); x_mov_ri(R8, s->a);
            x_call(rt("csn_stop_mulu"));
            break;
        case ST_SHIFT: x_mov_rr(RDI, RCX); x_mov_ri(RSI, s->loc); x_call(rt("csn_stop_shift")); break;
        case ST_INDEX:       // index in rcx, the list or string in rax
            x_mov_rr(RDI, RCX); x_load(RSI, mb(RAX, 8), 8, false); x_mov_ri(RDX, s->loc); x_mov_ri(RCX, s->a);
            x_call(rt("csn_stop_index"));
            break;
        case ST_INDEX_ARR:   // index in rcx; b = the array's length
            x_mov_rr(RDI, RCX); x_mov_ri(RSI, s->b); x_mov_ri(RDX, s->loc); x_mov_ri(RCX, 2);
            x_call(rt("csn_stop_index"));
            break;
        case ST_INDEX_END:
            x_mov_rr(RDI, RCX); x_load(RSI, mb(RAX, 8), 8, false); x_mov_ri(RDX, s->loc);
            x_call(rt("csn_stop_index_end"));
            break;
        case ST_FIT:         // the value in rax; a = unsigned source, b = type name label
            x_mov_rr(RDI, RAX); x_mov_ri(RSI, s->a); x_lea_label(RDX, (int)s->b); x_mov_ri(RCX, s->loc);
            x_call(rt("csn_stop_fit"));
            break;
        }
        x_ud2();
    }
    stubs.len = 0;
}

// ---------------------------------------------------------------- variables kept in registers

// Whole-number variables go in the callee-saved rbx, r12-r15; floats in xmm8-15,
// which every call clobbers, so they are saved to a home slot around each call.
static const int var_gprs[5] = { RBX, R12, R13, R14, R15 };
static PMap reg_of;                 // CVar -> int* (a register; xmm n is 100 + n)
static int n_saved;                 // how many of var_gprs this function uses
static int gpr_slot[5];
static int n_fregs;                 // float registers in use: xmm8 ..
static int freg_home[8];

static bool var_reg(CVar *v, VL *out);
static void restore_regs(void);

static void xcall(int label) {
    for (int i = 0; i < n_fregs; i++) x_movf_mr(mb(RBP, freg_home[i]), 8 + i, 0);
    x_call(label);
    for (int i = 0; i < n_fregs; i++) x_movf_rm(8 + i, mb(RBP, freg_home[i]), 0);
}
static void xcall_r(int r) {
    for (int i = 0; i < n_fregs; i++) x_movf_mr(mb(RBP, freg_home[i]), 8 + i, 0);
    x_call_r(r);
    for (int i = 0; i < n_fregs; i++) x_movf_rm(8 + i, mb(RBP, freg_home[i]), 0);
}

// ---------------------------------------------------------------- loading and storing values

static TL *L(Type *t) { return tl(t); }
static int vc(Type *t) { return tl(t)->vc; }

static void load_int(int r, VL l, Type *t) {
    TL *tt = L(t);
    switch (l.k) {
    case L_IMM: x_mov_ri(r, l.imm); return;
    case L_ADDR: x_lea(r, mabs(l.label, l.disp)); return;
    case L_REG: x_mov_rr(r, l.reg); return;
    default: x_load(r, lmem(l, R11), tt->size, tt->sign); return;
    }
}
static void load_flt(int x, VL l, Type *t) {
    if (l.k == L_XREG) { x_movf_rr(x, l.reg); return; }
    x_movf_rm(x, lmem(l, R11), vc(t) == VC_F32);
}
static void store_int(VL l, Type *t, int r) {
    if (l.k == L_REG) { x_mov_rr(l.reg, r); return; }
    x_store(lmem(l, R10), r, L(t)->size);
}
static void store_flt(VL l, Type *t, int x) {
    if (l.k == L_XREG) { x_movf_rr(l.reg, x); return; }
    x_movf_mr(lmem(l, R10), x, vc(t) == VC_F32);
}

// More than this many bytes are moved by a loop, not by a row of instructions.
#define BIG_BYTES 256

static void copy_bytes(VL dst, VL src, int size) {
    if (size > BIG_BYTES) {
        // r11 and r10 walk the two blocks eight bytes at a time; what is left over is done after
        int top = new_label();
        lea_loc(R11, src);
        lea_loc(R10, dst);
        x_mov_ri(RAX, size / 8);
        bind_label(top);
        x_movf_rm(0, mb(R11, 0), 0);
        x_movf_mr(mb(R10, 0), 0, 0);
        x_alu_ri(ALU_ADD, R11, 8);
        x_alu_ri(ALU_ADD, R10, 8);
        x_alu_ri(ALU_SUB, RAX, 1);
        x_jcc(CC_NE, top);
        int i = 0, rest = size % 8;
        for (; i + 4 <= rest; i += 4) { x_load(RAX, mb(R11, i), 4, false); x_store(mb(R10, i), RAX, 4); }
        for (; i < rest; i++) { x_load(RAX, mb(R11, i), 1, false); x_store(mb(R10, i), RAX, 1); }
        return;
    }
    Mem s = lmem(src, R11), d = lmem(dst, R10);
    int i = 0;
    for (; i + 8 <= size; i += 8) { Mem a = s, b = d; a.disp += i; b.disp += i; x_load(RAX, a, 8, false); x_store(b, RAX, 8); }
    for (; i + 4 <= size; i += 4) { Mem a = s, b = d; a.disp += i; b.disp += i; x_load(RAX, a, 4, false); x_store(b, RAX, 4); }
    for (; i < size; i++) { Mem a = s, b = d; a.disp += i; b.disp += i; x_load(RAX, a, 1, false); x_store(b, RAX, 1); }
}
static void zero_bytes(VL dst, int size) {
    if (size > BIG_BYTES) {
        int top = new_label();
        lea_loc(R10, dst);
        x_mov_ri(R11, size / 8);
        x_mov_ri(RAX, 0);
        bind_label(top);
        x_store(mb(R10, 0), RAX, 8);
        x_alu_ri(ALU_ADD, R10, 8);
        x_alu_ri(ALU_SUB, R11, 1);
        x_jcc(CC_NE, top);
        for (int i = 0; i < size % 8; i++) x_store(mb(R10, i), RAX, 1);
        return;
    }
    Mem d = lmem(dst, R10);
    x_mov_ri(RAX, 0);
    int i = 0;
    for (; i + 8 <= size; i += 8) { Mem b = d; b.disp += i; x_store(b, RAX, 8); }
    for (; i < size; i++) { Mem b = d; b.disp += i; x_store(b, RAX, 1); }
}

// the value at l into rax / xmm0
static void load_v(VL l, Type *t) {
    switch (vc(t)) {
    case VC_INT: load_int(RAX, l, t); break;
    case VC_F64: case VC_F32: load_flt(0, l, t); break;
    default: break;
    }
}
static void store_v(VL l, Type *t) {
    switch (vc(t)) {
    case VC_INT: store_int(l, t, RAX); break;
    case VC_F64: case VC_F32: store_flt(l, t, 0); break;
    default: break;
    }
}
// copy a value (no change to reference counts); clobbers rax, xmm0
static void copy_loc(VL dst, VL src, Type *t) {
    if (vc(t) == VC_AGG) { copy_bytes(dst, src, L(t)->size); return; }
    if (vc(t) == VC_VOID) return;
    load_v(src, t);
    store_v(dst, t);
}

// whole number in r back to the width of its type
static void norm(int r, Type *t) {
    TL *tt = L(t);
    if (tt->size < 8 && vc(t) == VC_INT) x_ext(r, tt->size, tt->sign);
}

// ---------------------------------------------------------------- retain and release

static void retain_at(VL l, Type *t);
static void release_at(VL l, Type *t);

// Counts of users, as CS_RC_INC and CS_RC_DEC0 in the run-time header: while parallel
// tasks run (cs_par_active is not zero) a count is changed with `lock`, in cold code at
// the end of the function; the rest of the time it is changed plainly. A program with
// no parallel code, no Mutex and no Atomic never runs tasks, and has no test at all.
static void rc_while_tasks(int kind, int go_on, int freed) {
    if (!program_uses_threads) return;
    x_cmp_m32i(mabs(rt("cs_par_active"), 0), 0);
    x_jcc(CC_NE, stub(kind, 0, go_on, freed));
}

// a counted block whose pointer is in rax: count it once more (rax is kept)
static void retain_rax(void) {
    int skip = new_label();
    x_test_rr(RAX, RAX);
    x_jcc(CC_E, skip);
    x_alu_mi(ALU_CMP, mb(RAX, 0), 0);
    x_jcc(CC_L, skip);
    rc_while_tasks(ST_RC_INC, skip, 0);
    x_inc_m(mb(RAX, 0));
    bind_label(skip);
}

// release the value of pointer-like type t held in rax (clobbers everything)
static void release_rax(Type *t) {
    if (t->kind == TY_OPT) t = t->elem;
    if (t->kind == TY_ENUM) {     // boxed enum: the run time knows the cases
        x_mov_rr(RSI, RAX);
        x_lea_label(RDI, td_label(t));
        xcall(rt("csn_benum_release"));
        return;
    }
    int done = new_label(), freed = new_label();
    x_test_rr(RAX, RAX);
    x_jcc(CC_E, done);
    x_load(RCX, mb(RAX, 0), 8, false);
    x_test_rr(RCX, RCX);
    x_jcc(CC_LE, done);
    rc_while_tasks(ST_RC_DEC, done, freed);
    x_alu_ri(ALU_SUB, RCX, 1);
    x_store(mb(RAX, 0), RCX, 8);
    x_jcc(CC_NE, done);
    bind_label(freed);
    x_mov_rr(RDI, RAX);
    switch (t->kind) {
    case TY_STRING: xcall(rt("csn_str_free")); break;
    case TY_LIST: x_lea_label(RSI, td_label(t->elem)); xcall(rt("csn_list_free")); break;
    case TY_MAP: x_lea_label(RSI, td_label(t->elem)); x_lea_label(RDX, td_label(t->val)); xcall(rt("csn_map_free")); break;
    case TY_SET: x_lea_label(RSI, td_label(t->elem)); x_mov_ri(RDX, 0); xcall(rt("csn_map_free")); break;
    case TY_FUNC: xcall(rt("csn_clo_free")); break;
    case TY_STREAM: xcall(rt("csn_gen_free")); break;
    case TY_MUTEX: xcall(rt("csn_mutex_free")); break;
    case TY_ATOMIC: xcall(rt("csn_atomic_free")); break;
    case TY_TASK: xcall(rt("csn_task_free")); break;
    case TY_CHANNEL: xcall(rt("csn_chan_free")); break;
    case TY_WEAK: xcall(rt("csn_weak_free")); break;
    default: xcall(rt("csn_obj_free")); break;     // classes, interface objects
    }
    bind_label(done);
}

static void retain_at(VL l, Type *t) {
    if (!managed(t)) return;
    switch (t->kind) {
    case TY_INTERFACE: load_int(RAX, l, t_int); retain_rax(); return;
    case TY_ARRAY:
        if (t->alen <= 4) {
            for (int i = 0; i < (int)t->alen; i++) retain_at(lplus(l, i * L(t->elem)->size), t->elem);
            return;
        }
        lea_loc(RSI, l);
        x_lea_label(RDI, td_label(t));
        xcall(rt("csn_g_retain"));
        return;
    case TY_TUPLE: case TY_STRUCT: {
        TL *tt = L(t);
        for (int i = 0; i < tt->nf; i++) {
            Type *ft = t->kind == TY_TUPLE ? t->args[i] : type_info(t)->fields[i].type;
            if (managed(ft)) retain_at(lplus(l, tt->foff[i]), ft);
        }
        return;
    }
    case TY_OPT:
        if (!type_opt_is_pointer(t)) {
            int skip = new_label();
            x_load(RAX, lmem(l, R11), 1, false);
            x_test_rr(RAX, RAX);
            x_jcc(CC_E, skip);
            retain_at(lplus(l, L(t)->voff), t->elem);
            bind_label(skip);
            return;
        }
        // fall through
    default:
        load_int(RAX, l, t);
        retain_rax();
    }
}

static void release_at(VL l, Type *t) {
    if (!managed(t)) return;
    switch (t->kind) {
    case TY_INTERFACE: load_int(RAX, l, t_int); release_rax(t); return;
    case TY_ARRAY:
        if (t->alen <= 2) {
            for (int i = 0; i < (int)t->alen; i++) release_at(lplus(l, i * L(t->elem)->size), t->elem);
            return;
        }
        lea_loc(RSI, l);
        x_lea_label(RDI, td_label(t));
        xcall(rt("csn_g_release"));
        return;
    case TY_TUPLE: case TY_STRUCT: {
        TL *tt = L(t);
        int nm = 0;
        for (int i = 0; i < tt->nf; i++) {
            Type *ft = t->kind == TY_TUPLE ? t->args[i] : type_info(t)->fields[i].type;
            if (managed(ft)) nm++;
        }
        if (nm > 3) {
            lea_loc(RSI, l);
            x_lea_label(RDI, td_label(t));
            xcall(rt("csn_g_release"));
            return;
        }
        for (int i = 0; i < tt->nf; i++) {
            Type *ft = t->kind == TY_TUPLE ? t->args[i] : type_info(t)->fields[i].type;
            if (managed(ft)) release_at(lplus(l, tt->foff[i]), ft);
        }
        return;
    }
    case TY_OPT:
        if (!type_opt_is_pointer(t)) {
            int skip = new_label();
            x_load(RAX, lmem(l, R11), 1, false);
            x_test_rr(RAX, RAX);
            x_jcc(CC_E, skip);
            release_at(lplus(l, L(t)->voff), t->elem);
            bind_label(skip);
            return;
        }
        // fall through
    default:
        load_int(RAX, l, t);
        release_rax(t);
    }
}

// ---------------------------------------------------------------- scopes: what to release, and when

typedef struct { VL loc; Type *t; bool unlock; } RV;     // unlock: a Mutex that `lock` holds, given back before it is released
typedef struct Sc {
    struct Sc *parent;
    VEC(RV) vars;
    int kind;            // 0 block, 1 loop body, 2 function
    int brk, cont;
} Sc;
static Sc *scope;

static void push_sc(int kind) {
    Sc *s = xalloc(sizeof *s);
    s->parent = scope;
    s->kind = kind;
    scope = s;
}
static void sc_add(VL l, Type *t) {
    if (!managed(t)) return;
    RV v = { l, t };
    vec_push(scope->vars, v);
}
static void release_sc(Sc *s) {
    for (int i = s->vars.len - 1; i >= 0; i--) {
        RV *v = &s->vars.data[i];
        if (v->unlock) { load_int(RDI, v->loc, t_int); xcall(rt("csn_mutex_unlock")); }
        release_at(v->loc, v->t);
    }
}
static void pop_sc(bool emit) {
    if (emit) release_sc(scope);
    scope = scope->parent;
}
static void release_to_function(void) {
    for (Sc *s = scope; s; s = s->parent) {
        release_sc(s);
        if (s->kind == 2) break;
    }
}
static bool releases_to_function(void) {
    for (Sc *s = scope; s; s = s->parent) {
        if (s->vars.len) return true;
        if (s->kind == 2) break;
    }
    return false;
}
static void release_locals_only(void) {
    for (Sc *s = scope; s && s->kind != 2; s = s->parent) release_sc(s);
}
static Sc *release_to_loop(void) {
    for (Sc *s = scope; s; s = s->parent) {
        release_sc(s);
        if (s->kind == 1) return s;
        if (s->kind == 2) break;
    }
    return NULL;
}

// releases to run after a value has been used
typedef VEC(RV) Post;
static void post_add(Post *p, VL l, Type *t) {
    if (!managed(t)) return;
    RV v = { l, t };
    vec_push(*p, v);
}
static void run_post(Post *p, Type *rt_) {
    if (!p->len) return;
    int k = rt_ ? vc(rt_) : VC_VOID;
    VL save = { 0 };
    if (k == VC_INT || k == VC_F64 || k == VC_F32) { save = tmp8(); if (k == VC_INT) x_store(mb(RBP, save.off), RAX, 8); else x_movf_mr(mb(RBP, save.off), 0, 0); }
    for (int i = 0; i < p->len; i++) release_at(p->data[i].loc, p->data[i].t);
    if (k == VC_INT) x_load(RAX, mb(RBP, save.off), 8, false);
    else if (k == VC_F64 || k == VC_F32) x_movf_rm(0, mb(RBP, save.off), 0);
}

// the owned values of q from `from` on are released if what follows leaves early (`try`)
static void sc_add_post(Post *q, int from) {
    for (int i = from; i < q->len; i++) sc_add(q->data[i].loc, q->data[i].t);
}

// ---------------------------------------------------------------- analysis of expressions (as in emit_c.c)

static bool is_lit(CExpr *e) {
    return e->kind == CE_INT || e->kind == CE_FLOAT || e->kind == CE_BOOL || e->kind == CE_NONE || e->kind == CE_STR;
}
static bool is_path(CExpr *e) {
    switch (e->kind) {
    case CE_INT: case CE_FLOAT: case CE_BOOL: case CE_NONE: case CE_STR: case CE_VAR: return true;
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET: case CE_ENUM_GET: case CE_UPCAST: case CE_DOWNCAST:
        return is_path(e->a);
    case CE_INDEX:
        return is_path(e->a) && is_path(e->b);
    default:
        return false;
    }
}
static bool has_effects(CExpr *e) {
    if (!e) return false;
    switch (e->kind) {
    case CE_CALL: case CE_CALL_VIRT: case CE_CALL_IFACE: case CE_CALL_CLOSURE: case CE_BLOCK:
        return true;
    case CE_MAP_GET:
        if (e->empty) return true;      // may add the key
        break;
    case CE_INTR:
        switch ((Intr)e->op) {
        case I_LEN: case I_LIST_CONCAT: case I_LIST_REPEAT: case I_LIST_CONTAINS: case I_STR_CONCAT: case I_STR_CONTAINS:
        case I_STR_DECODE: case I_STR_CHARLEN: case I_STR_FROM_BYTES: case I_STR_BYTES: case I_STR_FROM_CHAR:
        case I_MAP_HAS: case I_MAP_GETOPT: case I_MAP_CAP: case I_MAP_LIVE: case I_MAP_KEY_AT: case I_MAP_VAL_AT:
        case I_RANGE_HAS: case I_PARSE_INT: case I_PARSE_FLOAT: case I_ABS: case I_CMATH:
            break;
        default:
            return true;
        }
        break;
    default: break;
    }
    if (has_effects(e->a) || has_effects(e->b) || has_effects(e->c)) return true;
    for (int i = 0; i < e->nargs; i++) if (has_effects(e->args[i])) return true;
    return false;
}
// can working out e leave early (it holds a block: `try`)?
static bool has_block(CExpr *e) {
    if (!e) return false;
    if (e->kind == CE_BLOCK) return true;
    if (has_block(e->a) || has_block(e->b) || has_block(e->c)) return true;
    for (int i = 0; i < e->nargs; i++) if (has_block(e->args[i])) return true;
    return false;
}
static bool is_quiet_path(CExpr *e) {
    switch (e->kind) {
    case CE_VAR: return true;
    case CE_FIELD: case CE_TUPLE_GET: case CE_OPT_GET: case CE_ENUM_GET: case CE_UPCAST: case CE_DOWNCAST:
        return is_quiet_path(e->a);
    case CE_INDEX:
        return !chk(e) && !par_chk(e) && is_quiet_path(e->a) && (is_lit(e->b) || is_quiet_path(e->b));
    default: return false;
    }
}
static bool through_object(CExpr *p) {
    for (;;) {
        switch (p->kind) {
        case CE_VAR: return p->var->is_global;
        case CE_FIELD:
            if (p->a->type->kind == TY_CLASS) return true;
            p = p->a;
            break;
        case CE_INDEX: case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET:
            p = p->a;
            break;
        default: return true;
        }
    }
}
static bool is_place(CExpr *p) {
    switch (p->kind) {
    case CE_VAR: return true;
    case CE_FIELD:
        if (p->a->type->kind == TY_CLASS) return true;
        return is_place(p->a);
    case CE_INDEX: return (p->a->type->kind == TY_LIST || p->a->type->kind == TY_ARRAY) && is_place(p->a);
    case CE_MAP_GET: case CE_TUPLE_GET: case CE_OPT_GET: return is_place(p->a);
    default: return false;
    }
}
static bool sig_compatible(Func *a, Func *b) {
    if (a->nparams != b->nparams || a->ret != b->ret || a->is_method != b->is_method || a->is_lambda != b->is_lambda) return false;
    for (int i = 0; i < a->nparams; i++) if (a->params[i]->type != b->params[i]->type || a->params[i]->is_ref != b->params[i]->is_ref) return false;
    return true;
}

// ---------------------------------------------------------------- calls

// one argument of a call: its class (which register file), where its value is,
// and whether the address of that place is passed instead of the value
typedef struct { int cls; VL src; bool addr; Type *t; } Arg;
typedef VEC(Arg) Args;

static void arg_val(Args *a, Type *t, VL src) {
    Arg x = { VC_INT, src, false, t };
    if (vc(t) == VC_AGG) x.addr = true;
    else if (vc(t) == VC_F64 || vc(t) == VC_F32) x.cls = vc(t);
    vec_push(*a, x);
}
static void arg_ptr(Args *a, VL src) { Arg x = { VC_INT, src, true, NULL }; vec_push(*a, x); }
static void arg_word(Args *a, VL src) { Arg x = { VC_INT, src, false, NULL }; vec_push(*a, x); }
static void arg_imm(Args *a, int64_t v) { arg_word(a, limm(v)); }
static void arg_lab(Args *a, int label) { arg_word(a, laddr(label)); }
static void arg_f64(Args *a, VL src) { Arg x = { VC_F64, src, false, t_float }; vec_push(*a, x); }

static const int gpr_args[6] = { RDI, RSI, RDX, RCX, R8, R9 };

static void put_arg(Arg *a, int reg, bool is_x) {
    if (is_x) {
        if (a->src.k == L_XREG) x_movf_rr(reg, a->src.reg);
        else x_movf_rm(reg, lmem(a->src, R11), a->cls == VC_F32);
        return;
    }
    if (a->addr) { lea_loc(reg, a->src); return; }
    switch (a->src.k) {
    case L_REG: x_mov_rr(reg, a->src.reg); break;
    case L_IMM: x_mov_ri(reg, a->src.imm); break;
    case L_ADDR: x_lea(reg, mabs(a->src.label, a->src.disp)); break;
    default:
        if (a->t && vc(a->t) == VC_INT) load_int(reg, a->src, a->t);
        else x_load(reg, lmem(a->src, R11), 8, false);
        break;
    }
}

// load the arguments into registers and the outgoing stack area, then call
// `label`, or the address in `ind` (a frame slot) when label < 0
// With `--trace`, the next call that do_call writes notes this place while it runs (-1: no note).
// Set just before a call to a function of the program; calls into the run-time library have none.
static int trace_at = -1;
static int32_t trace_tpoff(void) {
    static int64_t off = 1;
    if (off == 1) {
        off = rt_word("csn_tr_tpoff");
        if (off >= 0 || off < INT32_MIN / 2) fatal("internal error: native code generator: the run-time image keeps `cs_tr` at %lld from the thread pointer", (long long)off);
    }
    return (int32_t)off;
}
// A call that may fail its callee's `requires` puts its place in cs_tr.req, with or without `--trace` (req_noted).
static int req_at = -1;
static VL from_slot;            // in a function that req_tested: where it keeps the place it took
static void trace_call(CExpr *e) {
    if (opt_trace && !(fn && fn == test_runner)) trace_at = locid(e->loc);      // a test is where the calls start
    if (req_noted(e)) req_at = locid(e->loc);
}
// cs_tr.req = v (a place plus one, or 0), at its fixed distance from the thread pointer
static void put_req(int v) { x_fs(); x_mov_mi(mabs(-1, trace_tpoff() + CSN_TRACE_REQ), v, 4); }

static void do_call(Args *a, int label, VL ind) {
    int ng = 0, nx = 0, ns = 0;
    int *where = xalloc(sizeof(int) * (size_t)(a->len + 1));
    for (int i = 0; i < a->len; i++) {
        bool x = a->data[i].cls != VC_INT;
        if (x ? nx < 8 : ng < 6) where[i] = x ? nx++ : ng++;
        else where[i] = -1 - ns++;
    }
    if (ns * 8 > out_max) out_max = ns * 8;
    for (int i = 0; i < a->len; i++) {
        if (where[i] >= 0) continue;
        Arg *g = &a->data[i];
        Mem m = mb(RSP, 8 * (-1 - where[i]));
        if (g->cls != VC_INT) { put_arg(g, 0, true); x_movf_mr(m, 0, g->cls == VC_F32); }
        else { put_arg(g, RAX, false); x_store(m, RAX, 8); }
    }
    for (int pass = 0; pass < 2; pass++)
        for (int i = 0; i < a->len; i++) {
            if (where[i] < 0) continue;
            Arg *g = &a->data[i];
            bool first = (g->src.k == L_REG && g->src.reg == RAX) || (g->src.k == L_XREG && g->src.reg == 0);
            if (first != (pass == 0)) continue;
            if (g->cls != VC_INT) put_arg(g, where[i], true);
            else put_arg(g, gpr_args[where[i]], false);
        }
    int at = trace_at;
    trace_at = -1;
    if (at >= 0) {
        // --trace: note the place the call is made from (CS_TRACE_IN in the run-time header).
        // The arguments are in their registers by now, so only r10 and r11 are used.
        // Each thread has its own notes (cs_tr), at a fixed distance from the thread pointer.
        // The arguments are in their registers by now, so only r11 is used.
        int32_t tr = trace_tpoff();
        x_fs(); x_load(R11, mabs(-1, tr), 8, false);
        x_fs(); x_inc_m(mabs(-1, tr));
        x_alu_ri(ALU_AND, R11, CSN_TRACE_KEPT - 1);
        x_fs(); x_mov_mi(mbi(-1, R11, 4, tr + 8), at, 4);
    }
    if (req_at >= 0) put_req(req_at + 1);
    req_at = -1;
    if (label >= 0) xcall(label);
    else { x_load(R11, lmem(ind, R11), 8, false); xcall_r(R11); }
    if (at >= 0) {
        // and drop the note (CS_TRACE_OUT): the result is in rax or xmm0, which this leaves alone
        x_fs(); x_dec_m(mabs(-1, trace_tpoff()));
    }
}

// call a run-time function; the result (if any) is normalized to type `ret`
static void call_rt(const char *name, Args *a, Type *ret) {
    do_call(a, rt(name), (VL){ 0 });
    if (!ret) return;
    if (ret == t_bool) x_movzx8(RAX, RAX);
    else if (vc(ret) == VC_INT && L(ret)->size == 4) x_ext(RAX, 4, L(ret)->sign);
    else if (vc(ret) == VC_INT && L(ret)->size < 4) x_ext(RAX, L(ret)->size, L(ret)->sign);
}

// ---------------------------------------------------------------- expressions

static void gen(CExpr *e, VL *dst);
static void st_list(CStmt **ss, int n);
static VL peek(CExpr *e);

static void ev(CExpr *e) { gen(e, NULL); }
static void ev_to(CExpr *e, VL dst) {
    if (vc(e->type) == VC_AGG) gen(e, &dst);
    else { gen(e, NULL); store_v(dst, e->type); }
}
static VL ev_tmp(CExpr *e) {
    VL t = tmp_for(e->type);
    ev_to(e, t);
    return t;
}
// a value in rax / xmm0 into a fresh temporary
static VL save_v(Type *t) {
    VL s = tmp_for(t);
    store_v(s, t);
    return s;
}

static int func_lab_map_dummy;
static PMap func_labels;
int func_label(Func *f) {
    int *p = pmap_get(&func_labels, f);
    if (p) return *p;
    p = xalloc(sizeof(int));
    *p = new_label();
    pmap_put(&func_labels, f, p);
    return *p;
}

// a location that holds a pointer, turned into the memory it points at (+disp)
static VL deref(VL p, int disp) {
    if (p.k == L_FRAME) return lind(p.off, disp);
    if (p.k == L_ADDR) return labs_(p.label, p.disp + disp);
    VL t = tmp8();
    load_int(RAX, p, t_int);
    x_store(mb(RBP, t.off), RAX, 8);
    return lind(t.off, disp);
}

static VL lit_loc(CExpr *e) {
    Type *t = e->type;
    switch (e->kind) {
    case CE_INT: {
        int64_t v = e->ival;
        TL *tt = L(t);
        if (tt->size == 1) v = tt->sign ? (int64_t)(int8_t)v : (int64_t)(uint8_t)v;
        else if (tt->size == 2) v = tt->sign ? (int64_t)(int16_t)v : (int64_t)(uint16_t)v;
        else if (tt->size == 4) v = tt->sign ? (int64_t)(int32_t)v : (int64_t)(uint32_t)v;
        return limm(v);
    }
    case CE_BOOL: return limm(e->ival ? 1 : 0);
    case CE_FLOAT: {
        uint64_t bits;
        if (t == t_f32) { float f = (float)e->fval; uint32_t b; memcpy(&b, &f, 4); bits = b; }
        else memcpy(&bits, &e->fval, 8);
        return labs_(const_label(bits, 8), 0);
    }
    case CE_STR:
        if (e->slen == 0) return laddr(strlit_label("", 0));
        return laddr(strlit_label(e->sval, e->slen));
    case CE_NONE:
        if (type_opt_is_pointer(t) || vc(t) != VC_AGG) return limm(0);
        else { VL z = tmp_for(t); zero_bytes(z, L(t)->size); return z; }
    default: return limm(0);
    }
}

// the address of element rcx of the list (or byte of the string) whose pointer is in rax,
// after the bounds test; the element's address ends up in rax
static bool has_par_chk(CExpr *e) {
    if (!e) return false;
    if (e->kind == CE_INDEX && par_chk(e)) return true;
    if (has_par_chk(e->a) || has_par_chk(e->b) || has_par_chk(e->c)) return true;
    for (int i = 0; i < e->nargs; i++) if (has_par_chk(e->args[i])) return true;
    return false;
}
static bool no_stripe_once;     // a write: the stripe was tested before the bounds, as emit_c does
// cs_stripe(index at idx, the pass's variable, the width) for e
static void stripe_test(CExpr *e, VL idx) {
    VL w = tmp8();
    ev(e->c);
    x_store(mb(RBP, w.off), RAX, 8);
    Args a = { 0 };
    arg_word(&a, idx);
    arg_val(&a, t_int, var_loc(e->var));
    arg_word(&a, w);
    arg_imm(&a, locid(e->loc));
    call_rt("csn_stripe", &a, NULL);
}

static Mem index_mem(CExpr *e, Type *elem, bool is_str) {
    int loc = locid(e->loc);
    if (e->index2) {
        if (chk(e)) { x_alu_rm(ALU_CMP, RCX, mb(RAX, 8)); x_jcc(CC_G, stub(ST_INDEX_END, loc, 0, 0)); }
        x_load(RDX, mb(RAX, 8), 8, false);
        x_alu_rr(ALU_SUB, RDX, RCX);
        x_mov_rr(RCX, RDX);
    } else if (chk(e)) {
        x_alu_rm(ALU_CMP, RCX, mb(RAX, 8));
        x_jcc(CC_AE, stub(ST_INDEX, loc, is_str, 0));
    }
    if (par_chk(e) && !no_stripe_once) {
        VL sa = tmp8(), sc = tmp8();
        x_store(mb(RBP, sa.off), RAX, 8);
        x_store(mb(RBP, sc.off), RCX, 8);
        stripe_test(e, sc);
        x_load(RAX, mb(RBP, sa.off), 8, false);
        x_load(RCX, mb(RBP, sc.off), 8, false);
    }
    no_stripe_once = false;
    if (is_str) return mbi(RAX, RCX, 1, 24);
    int sz = L(elem)->size;
    x_load(RAX, mb(RAX, 24), 8, false);
    if (sz == 1 || sz == 2 || sz == 4 || sz == 8) return mbi(RAX, RCX, sz, 0);
    x_imul_rri(RCX, RCX, sz);
    x_alu_rr(ALU_ADD, RAX, RCX);
    return mb(RAX, 0);
}
static void index_addr(CExpr *e, Type *elem, bool is_str) {
    Mem m = index_mem(e, elem, is_str);
    if (m.index >= 0 || m.disp) x_lea(RAX, m);
}


// Element `i` of the array that lies at `l`. An index known when compiling costs nothing:
// the element is a place the compiler can name. Otherwise the index is tested against the
// length, which is a number, and the element's address is worked out.
static VL elem_at(CExpr *e, VL l, VL i, bool stripe_first) {
    Type *at = e->a->type;
    int es = L(at->elem)->size;
    bool pc = par_chk(e);
    if (i.k == L_IMM && !chk(e) && !pc) return lplus(l, (int)(i.imm * es));
    if (pc && stripe_first) {
        if (!is_mem(i)) { VL s = tmp8(); load_int(RAX, i, t_int); x_store(mb(RBP, s.off), RAX, 8); i = s; }
        stripe_test(e, i);
    }
    load_int(RCX, i, t_int);
    if (chk(e)) {
        x_alu_ri(ALU_CMP, RCX, at->alen);
        x_jcc(CC_AE, stub(ST_INDEX_ARR, locid(e->loc), 0, at->alen));
    }
    if (pc && !stripe_first) {
        VL sc = tmp8();
        x_store(mb(RBP, sc.off), RCX, 8);
        stripe_test(e, sc);
        x_load(RCX, mb(RBP, sc.off), 8, false);
    }
    lea_loc(RAX, l);
    if (es == 1 || es == 2 || es == 4 || es == 8) x_lea(RAX, mbi(RAX, RCX, es, 0));
    else { x_imul_rri(RCX, RCX, es); x_alu_rr(ALU_ADD, RAX, RCX); }
    VL t = tmp8();
    x_store(mb(RBP, t.off), RAX, 8);
    return lind(t.off, 0);
}

// An element of a list or string, or a field of a struct element, as a memory operand
// (in rax / rcx). False for other paths; then nothing was emitted.
static bool path_mem(CExpr *e, Mem *m) {
    if (e->kind == CE_INDEX && is_path(e) && (e->a->type->kind == TY_LIST || e->a->type == t_string)) {
        VL l = peek(e->a);
        VL i = peek(e->b);
        load_int(RCX, i, e->b->type);
        load_int(RAX, l, e->a->type);
        *m = index_mem(e, e->type, e->a->type == t_string);
        return true;
    }
    if ((e->kind == CE_FIELD || e->kind == CE_TUPLE_GET) && (e->a->type->kind == TY_STRUCT || e->a->type->kind == TY_TUPLE) &&
        e->a->kind == CE_INDEX && is_path(e)) {
        if (!path_mem(e->a, m)) return false;
        m->disp += L(e->a->type)->foff[e->index];
        return true;
    }
    return false;
}

// A borrowed look at a path: no reference is taken. May emit code (bounds tests,
// loading the object a field belongs to); the location stays valid while nothing changes.
static VL peek(CExpr *e) {
    switch (e->kind) {
    case CE_INT: case CE_FLOAT: case CE_BOOL: case CE_NONE: case CE_STR: return lit_loc(e);
    case CE_VAR: return var_loc(e->var);
    case CE_FIELD:
        if (e->a->type->kind == TY_CLASS) return deref(peek(e->a), L(e->a->type)->foff[e->index]);
        return lplus(peek(e->a), L(e->a->type)->foff[e->index]);
    case CE_TUPLE_GET:
        if (e->a->type->kind == TY_RANGE) return lplus(peek(e->a), e->index * 8);
        return lplus(peek(e->a), L(e->a->type)->foff[e->index]);
    case CE_OPT_GET:
        if (type_opt_is_pointer(e->a->type)) return peek(e->a);
        return lplus(peek(e->a), L(e->a->type)->voff);
    case CE_ENUM_GET:
        return deref(peek(e->a), L(e->a->type)->coff[e->index][e->index2]);
    case CE_UPCAST: case CE_DOWNCAST:
        return peek(e->a);
    case CE_INDEX: {
        VL l = peek(e->a);
        VL i = peek(e->b);
        if (e->a->type->kind == TY_ARRAY) return elem_at(e, l, i, false);
        bool is_str = e->a->type == t_string;
        load_int(RCX, i, e->b->type);
        load_int(RAX, l, e->a->type);
        index_addr(e, e->type, is_str);
        VL t = tmp8();
        x_store(mb(RBP, t.off), RAX, 8);
        return lind(t.off, 0);
    }
    default:
        fatal("internal error: native code generator: peek at a non-path");
    }
}

// Work out operands left to right for a use that only looks at them.
static void borrow_all(CExpr **es, int n, VL *out, Post *q) {
    int last = -1, last_eff = -1;
    for (int i = 0; i < n; i++) {
        if (!is_path(es[i])) last = i;
        if (has_effects(es[i])) last_eff = i;
    }
    bool *defer = xalloc((size_t)n + 1);
    push_sc(0);
    for (int i = 0; i < n; i++) {
        CExpr *e = es[i];
        if (is_lit(e)) { out[i] = lit_loc(e); continue; }
        if (i > last) { defer[i] = true; continue; }
        if (i > last_eff && managed(e->type) && is_quiet_path(e)) { defer[i] = true; continue; }
        VL t = ev_tmp(e);
        post_add(q, t, e->type);
        sc_add(t, e->type);
        out[i] = t;
    }
    pop_sc(false);
    for (int i = 0; i < n; i++) if (defer[i]) out[i] = peek(es[i]);
}
static VL borrow1(CExpr *e, Post *q) { VL l; borrow_all(&e, 1, &l, q); return l; }

// a memory location holding the value at l (for run-time functions that take pointers)
static VL in_mem(VL l, Type *t) {
    if (is_mem(l)) return l;
    VL s = tmp_for(t);
    if (l.k == L_XREG) { x_movf_mr(mb(RBP, s.off), l.reg, 0); return s; }
    load_int(RAX, l, t);
    store_int(s, t, RAX);
    return s;
}

// An addressable copy of a borrowed operand: emit_c's addr_of
static VL addr_of(CExpr *e, Post *q) {
    VL t = tmp_for(e->type);
    if (is_path(e)) copy_loc(t, peek(e), e->type);
    else {
        ev_to(e, t);
        post_add(q, t, e->type);
    }
    return t;
}

// A value looked at where it lies, without copying it out: the way to one element of an array
// that may be big (emit_c's look). Nothing on the way has an effect.
static VL look(CExpr *e, Post *q) {
    if (is_path(e) && is_quiet_path(e)) return peek(e);
    Type *bt = e->a ? e->a->type : NULL;
    if (e->kind == CE_INDEX && (bt->kind == TY_ARRAY || bt->kind == TY_LIST) && !e->index2) {
        VL l, i;
        if (has_effects(e->b)) {
            // the index might change the array: the array is read first, as a value
            l = ev_tmp(e->a);
            post_add(q, l, bt);
            push_sc(0);
            sc_add(l, bt);
            ev(e->b);
            pop_sc(false);
            i = tmp8();
            x_store(mb(RBP, i.off), RAX, 8);
        } else {
            l = bt->kind == TY_ARRAY ? look(e->a, q) : borrow1(e->a, q);
            if (!simple_loc(e->b, &i)) { ev(e->b); i = tmp8(); x_store(mb(RBP, i.off), RAX, 8); }
        }
        if (bt->kind == TY_ARRAY) return elem_at(e, l, i, false);
        load_int(RCX, i, e->b->type);
        load_int(RAX, l, bt);
        index_addr(e, e->type, false);
        VL t = tmp8();
        x_store(mb(RBP, t.off), RAX, 8);
        return lind(t.off, 0);
    }
    if ((e->kind == CE_FIELD && bt->kind == TY_STRUCT) || (e->kind == CE_TUPLE_GET && bt->kind == TY_TUPLE))
        return lplus(look(e->a, q), L(bt)->foff[e->index]);
    if (e->kind == CE_FIELD && bt->kind == TY_CLASS) return deref(borrow1(e->a, q), L(bt)->foff[e->index]);
    VL t = ev_tmp(e);
    post_add(q, t, e->type);
    return t;
}
// Is e a part of an array element, to be looked at in place?
static bool in_array(CExpr *e) {
    if (e->kind == CE_INDEX) return e->a->type->kind == TY_ARRAY;
    if ((e->kind == CE_FIELD && e->a->type->kind == TY_STRUCT) || (e->kind == CE_TUPLE_GET && e->a->type->kind == TY_TUPLE)) return in_array(e->a);
    return false;
}

static VL lv(CExpr *p, Post *q);

static void list_unique(VL l, Type *lt) {
    Args a = { 0 };
    arg_ptr(&a, l);
    arg_lab(&a, td_label(lt->elem));
    call_rt("csn_list_unique", &a, NULL);
}
static void map_tds(Args *a, Type *mt) {
    arg_lab(a, td_label(mt->elem));
    if (mt->kind == TY_SET) arg_imm(a, 0); else arg_lab(a, td_label(mt->val));
}

// The place for a target that is about to be changed: storage shared with other
// values is made private first.
static VL lv(CExpr *p, Post *q) {
    switch (p->kind) {
    case CE_VAR: return var_loc(p->var);
    case CE_FIELD:
        if (p->a->type->kind == TY_CLASS) return deref(borrow1(p->a, q), L(p->a->type)->foff[p->index]);
        return lplus(lv(p->a, q), L(p->a->type)->foff[p->index]);
    case CE_TUPLE_GET:
        if (p->a->type->kind == TY_RANGE) return lplus(lv(p->a, q), p->index * 8);
        return lplus(lv(p->a, q), L(p->a->type)->foff[p->index]);
    case CE_OPT_GET:
        if (type_opt_is_pointer(p->a->type)) return lv(p->a, q);
        return lplus(lv(p->a, q), L(p->a->type)->voff);
    case CE_INDEX: {
        int qm = q->len;
        VL l = lv(p->a, q);
        if (p->a->type->kind == TY_ARRAY) {
            // the elements are right there: nothing to make private
            VL i;
            if (!simple_loc(p->b, &i)) {
                push_sc(0);
                sc_add_post(q, qm);
                ev(p->b);
                pop_sc(false);
                i = tmp8();
                x_store(mb(RBP, i.off), RAX, 8);
            }
            return elem_at(p, l, i, true);
        }
        bool uniq = (p->a->kind == CE_VAR && p->a->var->unique) || p->no_cow;
        bool pc = par_chk(p);
        VL i;
        if (!simple_loc(p->b, &i) || pc) {
            push_sc(0);
            sc_add_post(q, qm);
            ev(p->b);
            pop_sc(false);
            if (uniq && !pc) { x_mov_rr(RCX, RAX); i = lreg(RCX); }
            else { i = tmp8(); x_store(mb(RBP, i.off), RAX, 8); }
        }
        if (!uniq) list_unique(l, p->a->type);
        if (pc) { stripe_test(p, i); no_stripe_once = true; }
        if (!(i.k == L_REG && i.reg == RCX)) load_int(RCX, i, t_int);
        load_int(RAX, l, p->a->type);
        index_addr(p, p->type, false);
        VL t = tmp8();
        x_store(mb(RBP, t.off), RAX, 8);
        return lind(t.off, 0);
    }
    case CE_MAP_GET: {
        int qm = q->len;
        VL m = lv(p->a, q);
        Type *mt = p->a->type;
        push_sc(0);
        sc_add_post(q, qm);
        VL k = ev_tmp(p->b);
        pop_sc(false);
        Args a = { 0 };
        arg_ptr(&a, m);
        map_tds(&a, mt);
        call_rt("csn_map_unique", &a, NULL);
        a.len = 0;
        arg_word(&a, m);
        arg_ptr(&a, k);
        map_tds(&a, mt);
        if (p->empty) {
            // a missing key gets the empty value first (SPEC 4.5); it calls nothing, so the
            // place of the map found above stays where it is while it is made
            call_rt("csn_map_find", &a, NULL);
            VL t = tmp8();
            x_store(mb(RBP, t.off), RAX, 8);
            int found = new_label();
            x_test_rr(RAX, RAX);
            x_jcc(CC_NE, found);
            VL z = ev_tmp(p->empty);
            a.len = 0;
            arg_ptr(&a, m);
            arg_ptr(&a, k);
            map_tds(&a, mt);
            call_rt("csn_map_add", &a, NULL);
            x_store(mb(RBP, t.off), RAX, 8);
            copy_loc(lind(t.off, 0), z, mt->val);
            bind_label(found);
            release_at(k, mt->elem);
            return lind(t.off, 0);
        }
        arg_imm(&a, locid(p->loc));
        call_rt("csn_map_get", &a, NULL);
        VL t = tmp8();
        x_store(mb(RBP, t.off), RAX, 8);
        release_at(k, mt->elem);
        return lind(t.off, 0);
    }
    default:
        fatal("internal error: native code generator: not a place");
    }
}

// ---- calls to CSafe functions

static bool ret_in_mem(Func *f) { return !f->is_ctor && vc(f->ret) == VC_AGG; }

// What happens after a call: write back a copied argument, release, or make private.
typedef struct { int kind; CExpr *arg; VL t; Type *type; } After;
typedef VEC(After) Afters;
enum { AF_WRITEBACK, AF_RELEASE, AF_UNIQUE };


static void run_after(Afters *af) {
    for (int i = 0; i < af->len; i++) {
        After *a = &af->data[i];
        switch (a->kind) {
        case AF_WRITEBACK: {
            int m = fdepth;
            Post wq = { 0 };
            VL l = lv(a->arg, &wq);
            release_at(l, a->type);
            copy_loc(l, a->t, a->type);
            run_post(&wq, NULL);
            fdepth = m;
            break;
        }
        case AF_RELEASE: release_at(a->t, a->type); break;
        case AF_UNIQUE: list_unique(a->t, a->type); break;
        }
    }
}

// does any argument after i do anything (so that reading argument i later would differ)?
static bool later_effects(CExpr *e, int i) {
    for (int k = i + 1; k < e->nargs; k++)
        if (has_effects(e->args[k]) || (e->refs && e->refs[k])) return true;
    return false;
}

static void intr_x(CExpr *e, VL *dst);
static bool inline_wrapper(CExpr *e) {
    Func *f = e->fn;
    if (f->is_method || f->is_lambda || f->nbody != 1 || f->body[0]->kind != CS_RETURN || !f->body[0]->e) return false;
    CExpr *r = f->body[0]->e;
    if (r->kind != CE_INTR || r->op != I_CMATH || r->nargs != e->nargs || r->nargs != f->nparams) return false;
    for (int i = 0; i < r->nargs; i++)
        if (r->args[i]->kind != CE_VAR || r->args[i]->var != f->params[i] || f->params[i]->is_ref || f->params[i]->type != t_float) return false;
    CExpr c = *r;
    c.args = e->args;
    c.loc = e->loc;
    intr_x(&c, NULL);
    return true;
}

static void call_x(CExpr *e, VL *dst) {
    Func *f = e->fn;
    if (e->kind == CE_CALL && inline_wrapper(e)) return;
    int n = e->nargs;
    bool is_new = f->is_ctor && n == f->nparams;
    bool has_recv = f->is_method && !is_new;
    Post q = { 0 };
    Afters after = { 0 };
    // the last argument may stay in rax / xmm0 when every argument after it is a plain value read in place
    int direct = -1;
    if (!is_new && !(e->kind == CE_CALL_VIRT && f->has_overrides) && n <= 5) {
        int nx = 0;
        for (int i = 0; i < n; i++) if (type_is_float(e->args[i]->type)) nx++;
        for (int i = n - 1; i >= 0 && nx <= 8; i--) {
            CExpr *arg = e->args[i];
            VL sl;
            if ((e->refs && e->refs[i]) || (i == 0 && has_recv)) break;
            if (!managed(arg->type) && vc(arg->type) != VC_AGG && simple_loc(arg, &sl)) continue;
            if (vc(arg->type) != VC_AGG) direct = i;
            break;
        }
    }
    VL *a = xalloc(sizeof(VL) * (size_t)(n + 2));
    bool *aval = xalloc((size_t)n + 2);       // a[i] holds the value (true) or is the place passed by address (false)
    VL ob = { 0 };
    if (is_new) {
        Type *ct = f->owner;
        Args aa = { 0 };
        arg_imm(&aa, L(ct)->objsize);
        call_rt("csn_alloc0", &aa, NULL);
        x_mov_mi(mb(RAX, 0), 1, 8);
        x_lea_label(RCX, cls_label(ct));
        x_store(mb(RAX, 8), RCX, 8);
        ob = tmp8();
        x_store(mb(RBP, ob.off), RAX, 8);
    }
    push_sc(0);
    if (is_new) sc_add(ob, f->owner);           // released if an argument leaves early
    for (int i = 0; i < n; i++) {
        CExpr *arg = e->args[i];
        bool is_ref = e->refs && e->refs[i];
        aval[i] = true;
        if (i == 0 && has_recv) {
            if (f->is_ctor) { a[0] = in_mem(peek(arg), arg->type); continue; }    // super(...): the object under construction
            if (f->owner->kind == TY_STRUCT) {
                if (is_place(arg) && !through_object(arg)) {
                    int qm = q.len;
                    VL l = lv(arg, &q);
                    sc_add_post(&q, qm);
                    a[0] = l;
                    aval[0] = false;
                } else {
                    VL t = ev_tmp(arg);
                    sc_add(t, arg->type);        // released if a later argument leaves early
                    a[0] = t;
                    aval[0] = false;
                    After af = { (e->by_copy && is_place(arg)) ? AF_WRITEBACK : AF_RELEASE, arg, t, arg->type };
                    vec_push(after, af);
                }
                continue;
            }
        }
        if (is_ref) {
            aval[i] = false;
            if (!through_object(arg)) {
                int qm = q.len;
                VL l = lv(arg, &q);
                sc_add_post(&q, qm);
                a[i] = l;
                if (arg->kind == CE_VAR && arg->var->unique && arg->type->kind == TY_LIST) {
                    After af = { AF_UNIQUE, arg, l, arg->type };
                    vec_push(after, af);
                }
            } else {
                VL t = ev_tmp(arg);
                sc_add(t, arg->type);
                a[i] = t;
                After af = { AF_WRITEBACK, arg, t, arg->type };
                vec_push(after, af);
            }
            continue;
        }
        VL sl;
        if (!managed(arg->type) && vc(arg->type) != VC_AGG && simple_loc(arg, &sl) && !later_effects(e, i)) { a[i] = sl; continue; }
        if (i == direct && (vc(arg->type) == VC_INT || vc(arg->type) == VC_F64 || vc(arg->type) == VC_F32)) {
            ev(arg);
            a[i] = vc(arg->type) == VC_INT ? lreg(RAX) : lxreg(0);
            continue;
        }
        VL t = ev_tmp(arg);
        sc_add(t, arg->type);
        a[i] = t;
    }
    pop_sc(false);
    // the hidden result pointer, then the receiver and arguments
    Args args = { 0 };
    VL res = { 0 };
    bool mem_ret = ret_in_mem(f);
    if (mem_ret) { res = dst ? *dst : tmp_for(f->ret); arg_ptr(&args, res); }
    if (is_new) arg_word(&args, ob);
    for (int i = 0; i < n; i++) {
        if (!aval[i]) arg_ptr(&args, a[i]);
        else arg_val(&args, e->args[i]->type, a[i]);
    }
    if (e->kind == CE_CALL_VIRT && f->has_overrides) {
        // find the method in the receiver's class
        VL fp = tmp8();
        load_int(RAX, a[0], e->args[0]->type);
        x_load(RAX, mb(RAX, 8), 8, false);
        x_load(RAX, mb(RAX, 32), 8, false);
        x_load(RAX, mb(RAX, 8 * f->slot), 8, false);
        x_store(mb(RBP, fp.off), RAX, 8);
        trace_call(e);
        do_call(&args, -1, fp);
    } else { trace_call(e); do_call(&args, func_label(f), (VL){ 0 }); }
    if (is_new) { load_int(RAX, ob, t_int); return; }
    if (q.len || after.len) {
        Type *rt_ = f->is_ctor ? t_void : f->ret;
        int k = vc(rt_);
        VL save = { 0 };
        if (k == VC_INT || k == VC_F64 || k == VC_F32) save = save_v(rt_);
        run_post(&q, NULL);
        run_after(&after);
        if (k == VC_INT || k == VC_F64 || k == VC_F32) load_v(save, rt_);
    }
    if (mem_ret && !dst) fatal("internal error: native code generator: a call's result has nowhere to go");
}

// ---- intrinsics

// The intrinsics that are a plain call: every argument is borrowed and passed by
// value (by pointer when it is bigger than a word), then come the extra arguments
// the flags ask for; the result is owned. Adding one is a line here.
enum { XF_LOC = 1, XF_TD_ELEM0 = 2, XF_TD_RET_ELEM = 4, XF_TD_BYTE = 8, XF_TD_STRING = 16, XF_ONE = 32, XF_ZERO = 64, XF_MAP0 = 128, XF_TD_INT = 256 };
static const struct { Intr op; const char *fn; int flags; } simple_intrs[] = {
    { I_STR_CONCAT, "csn_str_concat", 0 },
    { I_STR_CONTAINS, "csn_str_contains", 0 },
    { I_STR_DECODE, "csn_str_decode", 0 },
    { I_STR_CHARLEN, "csn_str_charlen", 0 },
    { I_STR_FROM_BYTES, "csn_str_from_list", 0 },
    { I_STR_BYTES, "csn_str_bytes", XF_TD_BYTE },
    { I_STR_FROM_CHAR, "csn_str_from_char", 0 },
    { I_LIST_CONCAT, "csn_list_concat", XF_TD_RET_ELEM },
    { I_LIST_REPEAT, "csn_list_repeat", XF_TD_RET_ELEM | XF_LOC },
    { I_PRINT, "csn_print", XF_ONE },
    { I_WRITE, "csn_print", XF_ZERO },
    { I_READ_LINE, "csn_read_line", 0 },
    { I_EPRINT, "csn_eprint", 0 },
    { I_READ_ALL, "csn_read_all", 0 },
    { I_EXIT, "csn_exit", 0 },
    { I_ARGS, "csn_args", XF_TD_STRING },
    { I_CLOCK, "csn_clock", 0 },
    { I_RANDOM, "csn_random", 0 },
    { I_ENV, "csn_env", 0 },
    { I_READ_FILE, "csn_read_file", 0 },
    { I_WRITE_FILE, "csn_write_file", 0 },
    { I_MAP_LIVE, "csn_map_live", XF_MAP0 },
    { I_PAR_FOR, "csn_parallel_for", 0 },
    { I_PAR_RUN, "csn_parallel_run", 0 },
    { I_PAR_CHUNKS, "csn_par_chunks", 0 },
    { I_ATOMIC_NEW, "csn_atomic_new", 0 },
    { I_ATOMIC_ADD, "csn_atomic_add", 0 },
    { I_ATOMIC_GET, "csn_atomic_get", 0 },
    { I_ATOMIC_SET, "csn_atomic_set", 0 },
    { I_SPAWN, "csn_spawn", XF_LOC },
    { I_CHAN_CLOSE, "csn_chan_close", XF_LOC },
    { I_SLEEP, "csn_sleep", 0 },
    { I_NOW, "csn_now", 0 },
    { I_SEED, "csn_seed", 0 },
    { I_LIST_DIR, "csn_list_dir", XF_TD_STRING },
    { I_APPEND_FILE, "csn_append_file", 0 },
    { I_FILE_EXISTS, "csn_file_exists", 0 },
    { I_REMOVE_FILE, "csn_remove_file", 0 },
    { I_FD_OPEN, "csn_fd_open", 0 },
    { I_FD_READ, "csn_fd_read", XF_TD_BYTE },
    { I_FD_WRITE, "csn_fd_write", 0 },
    { I_FD_WRITE_TEXT, "csn_fd_write_text", 0 },
    { I_FD_SEEK, "csn_fd_seek", 0 },
    { I_FD_TELL, "csn_fd_tell", 0 },
    { I_FD_SYNC, "csn_fd_sync", 0 },
    { I_FD_CLOSE, "csn_fd_close", 0 },
    { I_OS_ERROR, "csn_os_error", 0 },
    { I_MAKE_DIR, "csn_make_dir", 0 },
    { I_PROC_RUN, "csn_proc_run", XF_TD_STRING },
    { I_PROC_START, "csn_proc_start", XF_TD_INT },
    { I_PROC_WAIT, "csn_proc_wait", 0 },
    { I_WEAK_NEW, "csn_weak_of", 0 },
    { I_WEAK_GET, "csn_weak_get", 0 },
};

static void simple_intr(CExpr *e, const char *name, int flags, VL *dst) {
    Post q = { 0 };
    VL *c = xalloc(sizeof(VL) * (size_t)(e->nargs + 1));
    borrow_all(e->args, e->nargs, c, &q);
    Args a = { 0 };
    for (int i = 0; i < e->nargs; i++) {
        Type *t = e->args[i]->type;
        if (vc(t) == VC_AGG) arg_ptr(&a, c[i]);
        else if (vc(t) == VC_F64 || vc(t) == VC_F32) {
            Arg x = { vc(t), c[i].k == L_IMM ? in_mem(c[i], t) : c[i], false, t };
            vec_push(a, x);
        } else arg_val(&a, t, c[i]);
    }
    if (flags & XF_TD_ELEM0) arg_lab(&a, td_label(e->args[0]->type->elem));
    if (flags & XF_MAP0) map_tds(&a, e->args[0]->type);
    if (flags & XF_TD_RET_ELEM) arg_lab(&a, td_label(e->type->elem));
    if (flags & XF_TD_BYTE) arg_lab(&a, td_label(t_byte));
    if (flags & XF_TD_STRING) arg_lab(&a, td_label(t_string));
    if (flags & XF_TD_INT) arg_lab(&a, td_label(t_int));
    if (flags & XF_LOC) arg_imm(&a, locid(e->loc));
    if (flags & XF_ONE) arg_imm(&a, 1);
    if (flags & XF_ZERO) arg_imm(&a, 0);
    if (vc(e->type) == VC_AGG) fatal("internal error: native code generator: intrinsic result in memory");
    call_rt(name, &a, e->type == t_void ? NULL : e->type);
    run_post(&q, e->type);
    (void)dst;
}

static void map_put_x(VL m, Type *mt, CExpr *key, VL *val) {
    // m: the place of the map; val: where the owned value is (NULL for a set)
    VL k = ev_tmp(key);
    VL ex_ = tmp8();
    Args a = { 0 };
    arg_ptr(&a, m);
    arg_ptr(&a, k);
    map_tds(&a, mt);
    arg_ptr(&a, ex_);
    call_rt("csn_map_put", &a, NULL);
    VL slot = tmp8();
    x_store(mb(RBP, slot.off), RAX, 8);
    int skip = new_label();
    x_load(RAX, mb(RBP, ex_.off), 1, false);
    x_test_rr(RAX, RAX);
    x_jcc(CC_E, skip);
    release_at(k, mt->elem);
    if (val) release_at(lind(slot.off, 0), mt->val);
    bind_label(skip);
    if (val) copy_loc(lind(slot.off, 0), *val, mt->val);
}

static void strbuild_x(CExpr *e);
static void intr_x(CExpr *e, VL *dst) {
    if (e->op == I_STR_CONCAT) {
        CExpr *b = concat_build(e);
        if (b) { strbuild_x(b); return; }
    }
    for (size_t i = 0; i < sizeof simple_intrs / sizeof simple_intrs[0]; i++)
        if (simple_intrs[i].op == (Intr)e->op) {
            // tasks run on threads, and only a program generated with the tests of cs_par_active may run them
            if ((e->op == I_PAR_FOR || e->op == I_PAR_RUN || e->op == I_SPAWN) && !program_uses_threads) fatal("internal error: native code generator: parallel code in a program that was not noted as having any");
            simple_intr(e, simple_intrs[i].fn, simple_intrs[i].flags, dst);
            return;
        }
    Post q = { 0 };
    VL c[4];
    int loc = locid(e->loc);
    CExpr **a = e->args;
    Args A = { 0 };
    switch ((Intr)e->op) {
    case I_LEN:
        borrow_all(a, 1, c, &q);
        if (a[0]->type->kind == TY_RANGE) {
            VL r = c[0];
            load_int(RAX, lplus(r, 8), t_int);
            load_int(RCX, r, t_int);
            x_mov_ri(RDX, 0);
            x_alu_rr(ALU_SUB, RAX, RCX);
            x_cmov(CC_LE, RAX, RDX);
        } else {
            load_int(RAX, c[0], a[0]->type);
            x_load(RAX, mb(RAX, 8), 8, false);     // len of a string or list, count of a map or set
        }
        run_post(&q, t_int);
        return;
    case I_LIST_PUSH: {
        Type *et = a[0]->type->elem;
        VL l = lv(a[0], &q);
        push_sc(0);
        sc_add_post(&q, 0);
        VL v = ev_tmp(a[1]);
        pop_sc(false);
        arg_ptr(&A, l);
        arg_lab(&A, td_label(et));
        call_rt("csn_list_push_slot", &A, NULL);
        VL s = tmp8();
        x_store(mb(RBP, s.off), RAX, 8);
        copy_loc(lind(s.off, 0), v, et);
        run_post(&q, NULL);
        return;
    }
    case I_LIST_POP: {
        Type *et = a[0]->type->elem;
        VL l = lv(a[0], &q);
        VL r = dst ? *dst : tmp_for(et);
        arg_ptr(&A, l);
        arg_lab(&A, td_label(et));
        arg_ptr(&A, r);
        arg_imm(&A, loc);
        call_rt("csn_list_pop", &A, NULL);
        if (vc(et) != VC_AGG) load_v(r, et);
        run_post(&q, et);
        return;
    }
    case I_LIST_INSERT: {
        Type *et = a[0]->type->elem;
        VL l = lv(a[0], &q);
        push_sc(0);
        sc_add_post(&q, 0);
        VL i = ev_tmp(a[1]);
        VL v = ev_tmp(a[2]);
        pop_sc(false);
        arg_ptr(&A, l);
        arg_lab(&A, td_label(et));
        arg_word(&A, i);
        arg_imm(&A, loc);
        call_rt("csn_list_insert_slot", &A, NULL);
        VL s = tmp8();
        x_store(mb(RBP, s.off), RAX, 8);
        copy_loc(lind(s.off, 0), v, et);
        run_post(&q, NULL);
        return;
    }
    case I_LIST_REMOVE_AT: {
        Type *et = a[0]->type->elem;
        VL l = lv(a[0], &q);
        push_sc(0);
        sc_add_post(&q, 0);
        VL i = ev_tmp(a[1]);
        pop_sc(false);
        VL r = dst ? *dst : tmp_for(et);
        arg_ptr(&A, l);
        arg_lab(&A, td_label(et));
        arg_word(&A, i);
        arg_ptr(&A, r);
        arg_imm(&A, loc);
        call_rt("csn_list_remove_at", &A, NULL);
        if (vc(et) != VC_AGG) load_v(r, et);
        run_post(&q, et);
        return;
    }
    case I_LIST_UNIQUE: {
        VL l = lv(a[0], &q);
        list_unique(l, a[0]->type);
        run_post(&q, NULL);
        return;
    }
    case I_LIST_EXTEND: {
        VL other = ev_tmp(a[1]);
        post_add(&q, other, a[1]->type);
        push_sc(0);
        sc_add_post(&q, 0);
        VL l = lv(a[0], &q);
        pop_sc(false);
        arg_ptr(&A, l);
        arg_word(&A, other);
        arg_lab(&A, td_label(a[0]->type->elem));
        call_rt("csn_list_extend", &A, NULL);
        run_post(&q, NULL);
        return;
    }
    case I_MUTEX_NEW: {
        VL v = ev_tmp(a[0]);
        arg_lab(&A, td_label(a[0]->type));
        arg_ptr(&A, v);
        call_rt("csn_mutex_new", &A, NULL);
        return;
    }
    case I_TASK_NEW:
        if (e->type->elem == t_void) arg_imm(&A, 0); else arg_lab(&A, td_label(e->type->elem));
        call_rt("csn_task_new", &A, NULL);
        return;
    case I_TASK_PUT: {
        // the task is the spawned function's own copy, which nothing changes; the result moves into it
        borrow_all(a, 1, c, &q);
        if (e->nargs == 1) {
            arg_val(&A, a[0]->type, c[0]);
            arg_imm(&A, 0);
        } else {
            VL v = ev_tmp(a[1]);
            arg_val(&A, a[0]->type, c[0]);
            arg_ptr(&A, v);
        }
        call_rt("csn_task_put", &A, NULL);
        run_post(&q, NULL);
        return;
    }
    case I_TASK_JOIN: {
        Type *et = e->type;
        borrow_all(a, 1, c, &q);
        arg_val(&A, a[0]->type, c[0]);
        if (et == t_void) {
            arg_imm(&A, 0);
            arg_imm(&A, loc);
            call_rt("csn_task_join", &A, NULL);
            run_post(&q, NULL);
            return;
        }
        VL r = dst ? *dst : tmp_for(et);
        arg_ptr(&A, r);
        arg_imm(&A, loc);
        call_rt("csn_task_join", &A, NULL);
        if (vc(et) != VC_AGG) load_v(r, et);
        run_post(&q, et);
        return;
    }
    case I_CHAN_NEW:
        borrow_all(a, 1, c, &q);
        arg_val(&A, t_int, c[0]);
        arg_lab(&A, td_label(e->type->elem));
        arg_imm(&A, loc);
        call_rt("csn_chan_new", &A, NULL);
        run_post(&q, e->type);
        return;
    case I_CHAN_SEND: {
        // the channel takes a holding of its own on the value
        Type *et = a[1]->type;
        borrow_all(a, 2, c, &q);
        VL v = tmp_for(et);
        copy_loc(v, in_mem(c[1], et), et);
        retain_at(v, et);
        arg_val(&A, a[0]->type, c[0]);
        arg_ptr(&A, v);
        arg_imm(&A, loc);
        call_rt("csn_chan_send", &A, NULL);
        run_post(&q, NULL);
        return;
    }
    case I_CHAN_RECEIVE: case I_CHAN_TRY: {
        Type *ot = e->type;
        borrow_all(a, 1, c, &q);
        if (type_opt_is_pointer(ot)) {
            VL r = tmp8();
            x_mov_mi(mb(RBP, r.off), 0, 8);
            arg_val(&A, a[0]->type, c[0]);
            arg_ptr(&A, r);
            arg_imm(&A, e->op == I_CHAN_RECEIVE);
            arg_imm(&A, loc);
            call_rt("csn_chan_receive", &A, t_bool);
            load_int(RAX, r, t_int);
        } else {
            VL d = *dst;
            zero_bytes(d, L(ot)->size);
            arg_val(&A, a[0]->type, c[0]);
            arg_ptr(&A, lplus(d, L(ot)->voff));
            arg_imm(&A, e->op == I_CHAN_RECEIVE);
            arg_imm(&A, loc);
            call_rt("csn_chan_receive", &A, t_bool);
            x_store(lmem(d, R10), RAX, 1);
        }
        run_post(&q, ot);
        return;
    }
    case I_LIST_CLEAR: {
        VL l = lv(a[0], &q);
        arg_ptr(&A, l);
        arg_lab(&A, td_label(a[0]->type->elem));
        call_rt("csn_list_clear", &A, NULL);
        run_post(&q, NULL);
        return;
    }
    case I_LIST_CONTAINS: {
        VL l = borrow1(a[0], &q);
        push_sc(0);
        sc_add_post(&q, 0);
        VL v = addr_of(a[1], &q);
        pop_sc(false);
        arg_word(&A, l);
        arg_ptr(&A, v);
        arg_lab(&A, td_label(a[0]->type->elem));
        call_rt("csn_list_contains", &A, t_bool);
        run_post(&q, t_bool);
        return;
    }
    case I_MAP_HAS: {
        VL m = borrow1(a[0], &q);
        push_sc(0);
        sc_add_post(&q, 0);
        VL k = addr_of(a[1], &q);
        pop_sc(false);
        arg_word(&A, m);
        arg_ptr(&A, k);
        map_tds(&A, a[0]->type);
        call_rt("csn_map_has", &A, t_bool);
        run_post(&q, t_bool);
        return;
    }
    case I_MAP_GETOPT: {
        Type *mt = a[0]->type, *vt = mt->val;
        VL m = borrow1(a[0], &q);
        push_sc(0);
        sc_add_post(&q, 0);
        VL k = addr_of(a[1], &q);
        pop_sc(false);
        arg_word(&A, m);
        arg_ptr(&A, k);
        map_tds(&A, mt);
        call_rt("csn_map_find", &A, NULL);
        VL p = tmp8();
        x_store(mb(RBP, p.off), RAX, 8);
        int none = new_label(), done = new_label();
        if (type_opt_is_pointer(e->type)) {
            x_test_rr(RAX, RAX);
            x_jcc(CC_E, done);
            x_load(RAX, mb(RAX, 0), 8, false);
            retain_rax();
            bind_label(done);
        } else {
            VL d = *dst;
            zero_bytes(d, L(e->type)->size);
            x_load(RAX, mb(RBP, p.off), 8, false);
            x_test_rr(RAX, RAX);
            x_jcc(CC_E, none);
            x_mov_mi(lmem(d, R10), 1, 1);
            VL vd = lplus(d, L(e->type)->voff);
            copy_loc(vd, lind(p.off, 0), vt);
            retain_at(vd, vt);
            bind_label(none);
            (void)done;
        }
        run_post(&q, e->type);
        return;
    }
    case I_MAP_SET: {
        Type *mt = a[0]->type;
        VL m = lv(a[0], &q);
        // the key is worked out before the value, as written
        push_sc(0);
        sc_add_post(&q, 0);
        VL k = ev_tmp(a[1]);
        sc_add(k, mt->elem);
        VL v = ev_tmp(a[2]);
        pop_sc(false);
        VL ex_ = tmp8();
        arg_ptr(&A, m);
        arg_ptr(&A, k);
        map_tds(&A, mt);
        arg_ptr(&A, ex_);
        call_rt("csn_map_put", &A, NULL);
        VL slot = tmp8();
        x_store(mb(RBP, slot.off), RAX, 8);
        int skip = new_label();
        x_load(RAX, mb(RBP, ex_.off), 1, false);
        x_test_rr(RAX, RAX);
        x_jcc(CC_E, skip);
        release_at(k, mt->elem);
        release_at(lind(slot.off, 0), mt->val);
        bind_label(skip);
        copy_loc(lind(slot.off, 0), v, mt->val);
        run_post(&q, NULL);
        return;
    }
    case I_MAP_REMOVE: {
        VL m = lv(a[0], &q);
        push_sc(0);
        sc_add_post(&q, 0);
        VL k = addr_of(a[1], &q);
        pop_sc(false);
        arg_ptr(&A, m);
        arg_ptr(&A, k);
        map_tds(&A, a[0]->type);
        call_rt("csn_map_remove", &A, NULL);
        run_post(&q, NULL);
        return;
    }
    case I_MAP_CLEAR: {
        VL m = lv(a[0], &q);
        arg_ptr(&A, m);
        map_tds(&A, a[0]->type);
        call_rt("csn_map_clear", &A, NULL);
        run_post(&q, NULL);
        return;
    }
    case I_MAP_CAP:
        borrow_all(a, 1, c, &q);
        load_int(RAX, c[0], a[0]->type);
        x_load(RAX, mb(RAX, 16), 8, false);
        run_post(&q, t_int);
        return;
    case I_MAP_KEY_AT: case I_MAP_VAL_AT: {
        borrow_all(a, 2, c, &q);
        Type *mt = a[0]->type;
        bool key = e->op == I_MAP_KEY_AT;
        Type *rt_ = key ? mt->elem : mt->val;
        arg_word(&A, c[0]);
        arg_val(&A, t_int, c[1]);
        map_tds(&A, mt);
        call_rt(key ? "csn_map_key_at" : "csn_map_val_at", &A, NULL);
        VL p = tmp8();
        x_store(mb(RBP, p.off), RAX, 8);
        if (vc(rt_) == VC_AGG) { copy_loc(*dst, lind(p.off, 0), rt_); retain_at(*dst, rt_); }
        else { load_v(lind(p.off, 0), rt_); if (managed(rt_)) retain_rax(); }
        run_post(&q, rt_);
        return;
    }
    case I_SET_ADD: {
        VL m = lv(a[0], &q);
        push_sc(0);
        sc_add_post(&q, 0);
        map_put_x(m, a[0]->type, a[1], NULL);
        pop_sc(false);
        run_post(&q, NULL);
        return;
    }
    case I_RANGE_HAS: {
        borrow_all(a, 2, c, &q);
        int no = new_label(), done = new_label();
        load_int(RCX, c[1], t_int);
        load_int(RAX, c[0], t_int);
        x_alu_rr(ALU_CMP, RCX, RAX);
        x_jcc(CC_L, no);
        load_int(RAX, lplus(c[0], 8), t_int);
        x_alu_rr(ALU_CMP, RCX, RAX);
        x_jcc(CC_GE, no);
        x_mov_ri(RAX, 1);
        x_jmp(done);
        bind_label(no);
        x_mov_ri(RAX, 0);
        bind_label(done);
        run_post(&q, t_bool);
        return;
    }
    case I_PARSE_INT: case I_PARSE_FLOAT: {
        borrow_all(a, 1, c, &q);
        VL d = *dst;
        zero_bytes(d, L(e->type)->size);
        VL v = lplus(d, L(e->type)->voff);
        arg_word(&A, c[0]);
        arg_ptr(&A, v);
        call_rt(e->op == I_PARSE_INT ? "csn_parse_int" : "csn_parse_float", &A, t_bool);
        x_store(lmem(d, R10), RAX, 1);
        run_post(&q, NULL);
        return;
    }
    case I_ABS: {
        borrow_all(a, 1, c, &q);
        Type *t = e->type;
        if (type_is_float(t)) {
            load_flt(0, c[0].k == L_IMM ? in_mem(c[0], t) : c[0], t);
            x_movf_rm(1, mabs(const_label(t == t_f32 ? 0x7fffffffull : 0x7fffffffffffffffull, 16), 0), 0);
            x_andp(0, 1);
        } else {
            load_int(RAX, c[0], t);
            if (type_is_signed(t)) {
                int done = new_label();
                x_test_rr(RAX, RAX);
                x_jcc(CC_NS, done);
                if (L(t)->size == 8) { x_unary(3, RAX); x_jcc(CC_O, arith_stub(loc, arith_code(t, AR_ABS), -1, limm(0), NULL)); }
                else {
                    x_alu_ri(ALU_CMP, RAX, -(1LL << (L(t)->size * 8 - 1)));
                    x_jcc(CC_E, arith_stub(loc, arith_code(t, AR_ABS), -1, limm(0), NULL));
                    x_unary(3, RAX);
                }
                bind_label(done);
            }
        }
        run_post(&q, t);
        return;
    }
    case I_CMATH: {
        if (e->nargs == 1 && (strcmp(e->sval, "sqrt") == 0 || strcmp(e->sval, "fabs") == 0)) {
            ev(a[0]);
            if (e->sval[0] == 's') x_fop(0x51, 0, 0, 0);
            else { x_movf_rm(1, mabs(const_label(0x7fffffffffffffffull, 16), 0), 0); x_andp(0, 1); }
            return;
        }
        borrow_all(a, e->nargs, c, &q);
        for (int i = 0; i < e->nargs; i++) arg_f64(&A, c[i].k == L_IMM ? in_mem(c[i], t_float) : c[i]);
        call_rt(xfmt("csn_m_%s", e->sval), &A, NULL);
        run_post(&q, t_float);
        return;
    }
    case I_STREAM_NEXT: {
        // the stream is held for the length of the call: the generator's body is free to drop other holders
        Type *ot = e->type;
        VL g = tmp8();
        ev(a[0]);
        x_store(mb(RBP, g.off), RAX, 8);
        if (type_opt_is_pointer(ot)) {
            VL r = tmp8();
            x_mov_mi(mb(RBP, r.off), 0, 8);
            arg_word(&A, g);
            arg_ptr(&A, r);
            arg_imm(&A, loc);
            call_rt("csn_gen_next", &A, t_bool);
            int ok = new_label();
            x_test_rr(RAX, RAX);
            x_jcc(CC_NE, ok);
            x_mov_mi(mb(RBP, r.off), 0, 8);
            bind_label(ok);
            load_int(RAX, g, t_int);
            release_rax(a[0]->type);
            load_int(RAX, r, t_int);
        } else {
            VL d = *dst;
            zero_bytes(d, L(ot)->size);
            arg_word(&A, g);
            arg_ptr(&A, lplus(d, L(ot)->voff));
            arg_imm(&A, loc);
            call_rt("csn_gen_next", &A, t_bool);
            x_store(lmem(d, R10), RAX, 1);
            load_int(RAX, g, t_int);
            release_rax(a[0]->type);
        }
        return;
    }
    default:
        fatal("internal error: native code generator: intrinsic %d is not supported", e->op);
    }
}

// ---- conversions

static void conv_x(CExpr *e) {
    Type *from = e->a->type, *to = e->type;
    int loc = locid(e->loc);
    ev(e->a);
    if (type_is_float(to)) {
        int f32 = to == t_f32;
        if (type_is_float(from)) { if (from != to) x_cvtf2f(0, 0, f32); return; }
        if (from->kind == TY_U64) {
            // a whole number past 2^63 does not fit the signed conversion: halve it, keeping the low bit
            int big = new_label(), done = new_label();
            x_test_rr(RAX, RAX);
            x_jcc(CC_S, big);
            x_cvtsi2f(0, RAX, f32);
            x_jmp(done);
            bind_label(big);
            x_mov_rr(RCX, RAX);
            x_shift_ri(5, RCX, 1);
            x_alu_ri(ALU_AND, RAX, 1);
            x_alu_rr(ALU_OR, RCX, RAX);
            x_cvtsi2f(0, RCX, f32);
            x_fop(0x58, 0, 0, f32);
            bind_label(done);
            return;
        }
        x_cvtsi2f(0, RAX, f32);
        return;
    }
    if (type_is_float(from)) {
        double lo, hi;
        switch (to->kind) {
        case TY_I8: lo = -128.0; hi = 127.0; break;
        case TY_I16: lo = -32768.0; hi = 32767.0; break;
        case TY_I32: lo = -2147483648.0; hi = 2147483647.0; break;
        case TY_U8: lo = 0.0; hi = 255.0; break;
        case TY_U16: lo = 0.0; hi = 65535.0; break;
        case TY_U32: lo = 0.0; hi = 4294967295.0; break;
        case TY_U64: lo = 0.0; hi = 18446744073709549568.0; break;
        default: lo = -9223372036854775808.0; hi = 9223372036854774784.0; break;
        }
        if (from == t_f32) x_cvtf2f(0, 0, 0);
        uint64_t blo, bhi;
        memcpy(&blo, &lo, 8);
        memcpy(&bhi, &hi, 8);
        x_movf_rm(1, mabs(const_label(blo, 8), 0), 0);
        x_movf_rm(2, mabs(const_label(bhi, 8), 0), 0);
        const char *ty = type_str(to);
        x_lea_label(RDI, cstr_label(ty, (int)strlen(ty)));
        x_mov_ri(RSI, loc);
        xcall(rt("csn_f2i_check"));
        if (to->kind == TY_U64) {
            // past 2^63: subtract it first, then put the top bit back
            int big = new_label(), done = new_label();
            uint64_t two63;
            double d63 = 9223372036854775808.0;
            memcpy(&two63, &d63, 8);
            x_movf_rm(1, mabs(const_label(two63, 8), 0), 0);
            x_ucomi(0, 1, 0);
            x_jcc(CC_AE, big);
            x_cvttf2si(RAX, 0, 0);
            x_jmp(done);
            bind_label(big);
            x_fop(0x5C, 0, 1, 0);
            x_cvttf2si(RAX, 0, 0);
            x_mov_ri(RCX, (int64_t)0x8000000000000000ull);
            x_alu_rr(ALU_XOR, RAX, RCX);
            bind_label(done);
        } else {
            x_cvttf2si(RAX, 0, 0);
            norm(RAX, to);
        }
        return;
    }
    if (!chk(e)) { norm(RAX, to); return; }
    // the value must fit: compare it, read with its own signedness, against the target's range
    bool src_unsigned = !type_is_signed(from);
    int64_t lo, hi;
    bool hi_max = false;    // the target holds every non-negative value of the source
    switch (to->kind) {
    case TY_I8: lo = INT8_MIN; hi = INT8_MAX; break;
    case TY_I16: lo = INT16_MIN; hi = INT16_MAX; break;
    case TY_I32: lo = INT32_MIN; hi = INT32_MAX; break;
    case TY_U8: lo = 0; hi = UINT8_MAX; break;
    case TY_U16: lo = 0; hi = UINT16_MAX; break;
    case TY_U32: lo = 0; hi = UINT32_MAX; break;
    case TY_U64: lo = 0; hi = 0; hi_max = true; break;
    case TY_CHAR: lo = 0; hi = 0x10FFFF; break;
    default: lo = INT64_MIN; hi = INT64_MAX; hi_max = !src_unsigned; break;
    }
    const char *ty = type_str(to);
    int bad = stub(ST_FIT, loc, src_unsigned, cstr_label(ty, (int)strlen(ty)));
    if (src_unsigned) {
        // 0 <= v; only the top can be passed
        if (to->kind == TY_INT) { x_test_rr(RAX, RAX); x_jcc(CC_S, bad); }
        else if (!hi_max) { x_mov_ri(RCX, hi); x_alu_rr(ALU_CMP, RAX, RCX); x_jcc(CC_A, bad); }
    } else {
        if (lo != INT64_MIN) { x_mov_ri(RCX, lo); x_alu_rr(ALU_CMP, RAX, RCX); x_jcc(CC_L, bad); }
        if (!hi_max && hi != INT64_MAX) { x_mov_ri(RCX, hi); x_alu_rr(ALU_CMP, RAX, RCX); x_jcc(CC_G, bad); }
    }
    norm(RAX, to);
}

// ---- text building

static void strbuild_x(CExpr *e) {
    VL b = lframe(tmp(CSN_BUF_SIZE, 8));
    Mem bm = mb(RBP, b.off);
    x_mov_ri(RAX, 0);
    x_store(bm, RAX, 8);
    bm.disp += 8; x_store(bm, RAX, 8);
    bm.disp += 8; x_store(bm, RAX, 8);
    VL *pre = NULL;
    if (has_block(e)) {
        pre = xalloc(sizeof(VL) * (size_t)(e->nargs + 1));
        push_sc(0);
        for (int i = 0; i < e->nargs; i++) {
            if (is_lit(e->args[i])) continue;
            pre[i] = ev_tmp(e->args[i]);
            sc_add(pre[i], e->args[i]->type);
        }
        pop_sc(false);
    }
    for (int i = 0; i < e->nargs; i++) {
        CExpr *p = e->args[i];
        const char *fmt = e->fmts ? e->fmts[i] : NULL;
        int m = fdepth;
        if (p->kind == CE_STR && !fmt) {
            if (p->slen) {
                Args a = { 0 };
                arg_ptr(&a, b);
                arg_lab(&a, cstr_label(p->sval, p->slen));
                arg_imm(&a, p->slen);
                call_rt("csn_buf_put", &a, NULL);
            }
            continue;
        }
        Post q = { 0 };
        VL v;
        if (pre && !is_lit(p)) { v = pre[i]; post_add(&q, v, p->type); }
        else v = borrow1(p, &q);
        Type *t = p->type;
        Args a = { 0 };
        if (fmt) {
            int width = 0, prec = -1;
            bool hex = false;
            const char *f = fmt;
            while (*f >= '0' && *f <= '9') width = width * 10 + (*f++ - '0');
            if (*f == '.') { f++; prec = 0; while (*f >= '0' && *f <= '9') prec = prec * 10 + (*f++ - '0'); }
            if (*f == 'x') hex = true;
            VL st = tmp8();
            x_load(RAX, mb(RBP, b.off + 8), 8, false);
            x_store(mb(RBP, st.off), RAX, 8);
            if (hex) {
                arg_ptr(&a, b);
                arg_val(&a, t, v);
                call_rt("csn_show_hex", &a, NULL);
            } else if (prec >= 0) {
                // the value as a double
                if (type_is_float(t)) {
                    load_flt(0, v.k == L_IMM ? in_mem(v, t) : v, t);
                    if (t == t_f32) x_cvtf2f(0, 0, 0);
                } else {
                    load_int(RAX, v, t);
                    if (t->kind == TY_U64) {
                        CExpr fake = { 0 };
                        (void)fake;
                        int big = new_label(), done = new_label();
                        x_test_rr(RAX, RAX);
                        x_jcc(CC_S, big);
                        x_cvtsi2f(0, RAX, 0);
                        x_jmp(done);
                        bind_label(big);
                        x_mov_rr(RCX, RAX);
                        x_shift_ri(5, RCX, 1);
                        x_alu_ri(ALU_AND, RAX, 1);
                        x_alu_rr(ALU_OR, RCX, RAX);
                        x_cvtsi2f(0, RCX, 0);
                        x_fop(0x58, 0, 0, 0);
                        bind_label(done);
                    } else x_cvtsi2f(0, RAX, 0);
                }
                lea_loc(RDI, b);
                x_mov_ri(RSI, prec);
                xcall(rt("csn_show_fixed"));
            } else {
                arg_lab(&a, td_label(t));
                arg_ptr(&a, b);
                arg_ptr(&a, in_mem(v, t));
                arg_imm(&a, 0);
                call_rt("csn_g_show", &a, NULL);
            }
            if (width) {
                Args w = { 0 };
                arg_ptr(&w, b);
                arg_word(&w, st);
                arg_imm(&w, width);
                arg_imm(&w, type_is_number(t) ? 0 : 1);
                call_rt("csn_pad", &w, NULL);
            }
        } else if (t == t_int || t == t_string) {
            // the commonest parts, without the general function that first looks at the type
            arg_ptr(&a, b);
            arg_val(&a, t, v);
            call_rt(t == t_int ? "csn_show_int" : "csn_show_text", &a, NULL);
        } else {
            arg_lab(&a, td_label(t));
            arg_ptr(&a, b);
            arg_ptr(&a, in_mem(v, t));
            arg_imm(&a, 0);
            call_rt("csn_g_show", &a, NULL);
        }
        run_post(&q, NULL);
        fdepth = m;
    }
    Args a = { 0 };
    arg_ptr(&a, b);
    call_rt("csn_buf_take", &a, NULL);
}

// ---- blocks

static void block_x(CExpr *e, VL *dst) {
    push_sc(0);
    st_list(e->stmts, e->nstmts);
    VL r = { 0 };
    bool saved = false;
    if (e->a && e->type != t_void) {
        if (vc(e->type) == VC_AGG) ev_to(e->a, *dst);
        else { ev(e->a); r = save_v(e->type); saved = true; }
    } else if (e->a) {
        ev(e->a);
    }
    pop_sc(true);
    if (saved) load_v(r, e->type);
}

// ---- comparison

static int cc_for(int op, bool sign) {
    switch (op) {
    case OP_EQ: return CC_E;
    case OP_NE: return CC_NE;
    case OP_LT: return sign ? CC_L : CC_B;
    case OP_LE: return sign ? CC_LE : CC_BE;
    case OP_GT: return sign ? CC_G : CC_A;
    default: return sign ? CC_GE : CC_AE;
    }
}
static bool is_scalar(Type *t) {
    return type_is_number(t) || t->kind == TY_BOOL || t->kind == TY_CHAR || (t->kind == TY_ENUM && !type_is_boxed_enum(t));
}

// ---- operands that need no code

// A whole number or float that can be read where it is, with no code and no test
// that could stop: a literal, a variable, a field of a struct variable.
static bool simple_loc(CExpr *e, VL *out) {
    switch (e->kind) {
    case CE_INT: case CE_BOOL: case CE_FLOAT: *out = lit_loc(e); return true;
    case CE_VAR: {
        VL *p = pmap_get(&var_locs, e->var);
        if (!p) return false;
        *out = *p;
        return true;
    }
    case CE_INDEX: {
        // an element of an array at a place known when compiling
        VL b;
        if (e->a->type->kind != TY_ARRAY || e->b->kind != CE_INT || chk(e) || par_chk(e)) return false;
        if (!simple_loc(e->a, &b) || !is_mem(b)) return false;
        *out = lplus(b, (int)(e->b->ival * L(e->type)->size));
        return true;
    }
    case CE_FIELD: case CE_TUPLE_GET: {
        if (e->a->type->kind == TY_CLASS) return false;
        VL b;
        if (!simple_loc(e->a, &b) || !is_mem(b)) return false;
        if (e->kind == CE_TUPLE_GET && e->a->type->kind == TY_RANGE) *out = lplus(b, e->index * 8);
        else *out = lplus(b, L(e->a->type)->foff[e->index]);
        return true;
    }
    default: return false;
    }
}
static bool fits32(int64_t v) { return v == (int32_t)v; }

// rax = rax <op> b, for the ALU operations
static void alu_with(int op, VL b, Type *bt) {
    if (b.k == L_IMM && fits32(b.imm)) { x_alu_ri(op, RAX, b.imm); return; }
    if (b.k == L_REG) { x_alu_rr(op, RAX, b.reg); return; }
    if (is_mem(b) && L(bt)->size == 8) { x_alu_rm(op, RAX, lmem(b, R11)); return; }
    load_int(RCX, b, bt);
    x_alu_rr(op, RAX, RCX);
}

// Work out two whole-number or float operands for an operation that only looks at
// them: the first ends up in rax / xmm0, the second is described by *b (a simple
// location, or rcx / xmm1). Same order of work as borrow_all.
static bool is_scalar(Type *t);
// Can e be worked out without calling anything (so caller-saved registers survive)?
static bool no_calls(CExpr *e) {
    if (!e) return true;
    if (managed(e->type) || vc(e->type) == VC_AGG) return false;
    if (is_path(e)) return !has_par_chk(e);
    switch (e->kind) {
    case CE_BINOP: return !(type_is_float(e->type) && e->op == OP_MOD) && no_calls(e->a) && no_calls(e->b);
    case CE_UNOP: case CE_NOT: return no_calls(e->a);
    case CE_CMP: return is_scalar(e->a->type) && no_calls(e->a) && no_calls(e->b);
    case CE_AND: case CE_OR: return no_calls(e->a) && no_calls(e->b);
    case CE_COND: return no_calls(e->a) && no_calls(e->b) && no_calls(e->c);
    case CE_CONV: return !(type_is_float(e->a->type) && !type_is_float(e->type)) && no_calls(e->a);
    case CE_INTR:
        if (e->op == I_CMATH && e->nargs == 1 && (strcmp(e->sval, "sqrt") == 0 || strcmp(e->sval, "fabs") == 0)) return no_calls(e->args[0]);
        return false;
    default: return false;
    }
}
// registers that hold a first operand while the second is worked out, when that needs no call
static const int int_scratch[4] = { RSI, RDI, R8, R9 };
static int int_depth, flt_depth;

static bool operands_swapped;      // the last two_operands_c put the second operand in rax and described the first
static void two_operands_c(CExpr *ea, CExpr *eb, VL *b, bool commutes) {
    VL a;
    bool fl = type_is_float(ea->type);
    operands_swapped = false;
    if (commutes && !has_effects(eb) && !simple_loc(eb, b) && simple_loc(ea, &a) && (!fl || a.k != L_IMM)) {
        ev(eb);
        *b = a;
        operands_swapped = true;
        return;
    }
    if (simple_loc(eb, b)) {
        ev(ea);
        if (fl && b->k == L_IMM) *b = in_mem(*b, eb->type);
        return;
    }
    // (a plain value read before b in borrow_all; reading it after is the same when b changes nothing)
    if (!has_effects(eb) && simple_loc(ea, &a)) {
        ev(eb);
        if (fl) { x_movf_rr(1, 0); load_flt(0, a.k == L_IMM ? in_mem(a, ea->type) : a, ea->type); *b = lxreg(1); }
        else { x_mov_rr(RCX, RAX); load_int(RAX, a, ea->type); *b = lreg(RCX); }
        return;
    }
    if (fl && is_path(eb) && !managed(eb->type) && !has_par_chk(eb)) {
        Mem m;
        ev(ea);
        if (path_mem(eb, &m)) { x_movf_rm(1, m, eb->type == t_f32); *b = lxreg(1); return; }
        load_flt(1, peek(eb), eb->type);
        *b = lxreg(1);
        return;
    }
    ev(ea);
    if (no_calls(eb) && (fl ? flt_depth < 6 : int_depth < 4)) {
        if (fl) {
            int r = 2 + flt_depth++;
            x_movf_rr(r, 0);
            ev(eb);
            flt_depth--;
            x_movf_rr(1, 0);
            x_movf_rr(0, r);
            *b = lxreg(1);
        } else {
            int r = int_scratch[int_depth++];
            x_mov_rr(r, RAX);
            ev(eb);
            int_depth--;
            x_mov_rr(RCX, RAX);
            x_mov_rr(RAX, r);
            *b = lreg(RCX);
        }
        return;
    }
    VL t = save_v(ea->type);
    ev(eb);
    if (fl) { x_movf_rr(1, 0); load_flt(0, t, ea->type); *b = lxreg(1); }
    else { x_mov_rr(RCX, RAX); load_int(RAX, t, ea->type); *b = lreg(RCX); }
}
static void two_operands(CExpr *ea, CExpr *eb, VL *b) { two_operands_c(ea, eb, b, false); }


// ---- comparison

static void fop_with(int op, VL b, Type *t) {
    int f32 = t == t_f32;
    if (b.k == L_XREG) x_fop(op, 0, b.reg, f32);
    else x_fop_m(op, 0, lmem(b, R11), f32);
}
static void ucomi_with(VL b, Type *t, bool swap) {
    int f32 = t == t_f32;
    if (!swap) {
        if (b.k == L_XREG) x_ucomi(0, b.reg, f32);
        else { load_flt(1, b, t); x_ucomi(0, 1, f32); }
    } else {
        load_flt(1, b, t);
        x_ucomi(1, 0, f32);
    }
}

// Compare two scalars: the flags are set, and the condition that means "true" is
// returned. For floats, == and != also need the parity flag (see the callers).
static int scalar_cmp_flags(CExpr *e) {
    VL b, a;
    Type *ot = e->a->type;
    if (!type_is_float(ot) && simple_loc(e->a, &a) && a.k == L_REG && simple_loc(e->b, &b) && L(ot)->size == 8 && L(e->b->type)->size == 8) {
        if (b.k == L_IMM && fits32(b.imm)) x_alu_ri(ALU_CMP, a.reg, b.imm);
        else if (b.k == L_REG) x_alu_rr(ALU_CMP, a.reg, b.reg);
        else if (is_mem(b)) x_alu_rm(ALU_CMP, a.reg, lmem(b, R11));
        else { load_int(RCX, b, e->b->type); x_alu_rr(ALU_CMP, a.reg, RCX); }
        return cc_for(e->op, type_is_signed(ot) || ot->kind == TY_ENUM);
    }
    two_operands(e->a, e->b, &b);
    if (type_is_float(ot)) {
        switch (e->op) {
        case OP_LT: ucomi_with(b, ot, true); return CC_A;
        case OP_LE: ucomi_with(b, ot, true); return CC_AE;
        case OP_GT: ucomi_with(b, ot, false); return CC_A;
        case OP_GE: ucomi_with(b, ot, false); return CC_AE;
        default: ucomi_with(b, ot, false); return e->op == OP_EQ ? CC_E : CC_NE;
        }
    }
    alu_with(ALU_CMP, b, e->b->type);
    return cc_for(e->op, type_is_signed(ot) || ot->kind == TY_ENUM);
}

static void cmp_x(CExpr *e) {
    Type *ot = e->a->type;
    if (is_scalar(ot)) {
        int cc = scalar_cmp_flags(e);
        if (type_is_float(ot) && (e->op == OP_EQ || e->op == OP_NE)) {
            // equal only when ordered
            x_setcc(cc, RAX);
            x_setcc(e->op == OP_EQ ? CC_NP : CC_P, RCX);
            if (e->op == OP_EQ) x_alu_rr(ALU_AND, RAX, RCX); else x_alu_rr(ALU_OR, RAX, RCX);
        } else x_setcc(cc, RAX);
        return;
    }
    Post q = { 0 };
    VL c[2];
    CExpr *ops[2] = { e->a, e->b };
    borrow_all(ops, 2, c, &q);
    Args a = { 0 };
    if (ot == t_string && (e->op == OP_EQ || e->op == OP_NE)) {
        arg_word(&a, c[0]);
        arg_word(&a, c[1]);
        call_rt("csn_str_eq", &a, t_bool);
        if (e->op == OP_NE) x_alu_ri(ALU_XOR, RAX, 1);
        run_post(&q, t_bool);
        return;
    }
    arg_lab(&a, td_label(ot));
    arg_ptr(&a, in_mem(c[0], ot));
    arg_ptr(&a, in_mem(c[1], ot));
    if (e->op == OP_EQ || e->op == OP_NE) {
        call_rt("csn_g_eq", &a, t_bool);
        if (e->op == OP_NE) x_alu_ri(ALU_XOR, RAX, 1);
    } else {
        call_rt("csn_g_cmp", &a, t_i32);
        x_alu_ri(ALU_CMP, RAX, 0);
        x_setcc(cc_for(e->op, true), RAX);
    }
    run_post(&q, t_bool);
}

static int cc_not(int cc) { return cc ^ 1; }
static int log2_exact(int64_t v);

// Jump to `label` when e is `when`; fall through otherwise.
static void cond_jump(CExpr *e, bool when, int label) {
    switch (e->kind) {
    case CE_BOOL:
        if ((e->ival != 0) == when) x_jmp(label);
        return;
    case CE_NOT:
        cond_jump(e->a, !when, label);
        return;
    case CE_AND: case CE_OR: {
        bool is_and = e->kind == CE_AND;
        if (is_and != when) {
            // and/false, or/true: either side decides
            cond_jump(e->a, when, label);
            cond_jump(e->b, when, label);
        } else {
            int skip = new_label();
            cond_jump(e->a, !when, skip);
            cond_jump(e->b, when, label);
            bind_label(skip);
        }
        return;
    }
    case CE_CMP:
        if ((e->op == OP_EQ || e->op == OP_NE) && e->b->kind == CE_INT && e->b->ival == 0 && e->a->kind == CE_BINOP &&
            e->a->op == OP_MOD && e->a->b->kind == CE_INT && log2_exact(e->a->b->ival) > 0 && type_is_int(e->a->type)) {
            ev(e->a->a);
            int64_t mask = e->a->b->ival - 1;
            if (fits32(mask)) x_alu_ri(ALU_AND, RAX, mask);
            else { x_mov_ri(RCX, mask); x_alu_rr(ALU_AND, RAX, RCX); }
            bool jump_if_zero = (e->op == OP_EQ) == when;
            x_jcc(jump_if_zero ? CC_E : CC_NE, label);
            return;
        }
        if (is_scalar(e->a->type)) {
            int mark = fdepth;
            int cc = scalar_cmp_flags(e);
            fdepth = mark;
            if (type_is_float(e->a->type) && (e->op == OP_EQ || e->op == OP_NE)) {
                bool jump_if_equal = (e->op == OP_EQ) == when;
                if (jump_if_equal) { int skip = new_label(); x_jcc(CC_P, skip); x_jcc(CC_E, label); bind_label(skip); }
                else { x_jcc(CC_P, label); x_jcc(CC_NE, label); }
                return;
            }
            x_jcc(when ? cc : cc_not(cc), label);
            return;
        }
        break;
    default: break;
    }
    ev(e);
    x_test_rr(RAX, RAX);
    x_jcc(when ? CC_NE : CC_E, label);
}

// ---- arithmetic

static int log2_exact(int64_t v) {
    if (v <= 1 || (v & (v - 1))) return -1;
    int k = 0;
    while ((1LL << k) != v) k++;
    return k;
}

// The multiplier and shift that divide a signed 64-bit number by d (d >= 2), from
// Hacker's Delight (magic numbers for signed division).
static void magic_signed(int64_t d, int64_t *M, int *sh) {
    const uint64_t two63 = 0x8000000000000000ull;
    uint64_t ad = (uint64_t)d;
    uint64_t t = two63 + ((uint64_t)d >> 63);
    uint64_t anc = t - 1 - t % ad;
    int p = 63;
    uint64_t q1 = two63 / anc, r1 = two63 - q1 * anc;
    uint64_t q2 = two63 / ad, r2 = two63 - q2 * ad;
    uint64_t delta;
    do {
        p++;
        q1 *= 2; r1 *= 2;
        if (r1 >= anc) { q1++; r1 -= anc; }
        q2 *= 2; r2 *= 2;
        if (r2 >= ad) { q2++; r2 -= ad; }
        delta = ad - r2;
    } while (q1 < delta || (q1 == delta && r1 == 0));
    *M = (int64_t)(q2 + 1);
    *sh = p - 64;
}

static void binop_x(CExpr *e) {
    Type *t = e->type;
    int loc = locid(e->loc);
    VL b;
    bool commutes = e->op == OP_ADD || e->op == OP_MUL || e->op == OP_BAND || e->op == OP_BOR || e->op == OP_BXOR;
    two_operands_c(e->a, e->b, &b, commutes);
    if (type_is_float(t)) {
        int f32 = t == t_f32;
        switch (e->op) {
        case OP_ADD: fop_with(0x58, b, t); break;
        case OP_SUB: fop_with(0x5C, b, t); break;
        case OP_MUL: fop_with(0x59, b, t); break;
        case OP_DIV: fop_with(0x5E, b, t); break;
        default:
            load_flt(1, b, t);
            if (f32) { x_cvtf2f(0, 0, 0); x_cvtf2f(1, 1, 0); }
            xcall(rt("csn_m_fmod"));
            if (f32) x_cvtf2f(0, 0, 1);
            break;
        }
        return;
    }
    TL *tt = L(t);
    bool sg = type_is_signed(t);
    bool wide = tt->size == 8;
    Type *bt = e->b->type;
    bool cb = b.k == L_IMM;
    switch (e->op) {
    case OP_ADD: case OP_SUB: case OP_MUL: {
        bool c_ = chk(e) && !e->wrapping, a_lit = false, keep_a = false;
        int swap = operands_swapped ? AR_SWAP : 0;
        if (e->op == OP_MUL) {
            if (c_ && wide && !sg) { load_int(RCX, b, bt); x_unary(4, RCX); x_jcc(CC_O, stub(ST_MULU, loc, swap, 0)); break; }
            // a 64-bit product that does not fit gives back its left operand only when the right one is odd
            // (cs_stop_arith undoes it), and a left operand written as a number is known: otherwise r10
            // keeps the left operand for the stop
            a_lit = !operands_swapped && e->a->kind == CE_INT;
            keep_a = c_ && wide && !a_lit && !(cb && (b.imm & 1));
            if (keep_a) x_mov_rr(R10, RAX);
            int k2 = cb ? log2_exact(b.imm) : -1;
            if (!c_ && k2 > 0) x_shift_ri(4, RAX, k2);
            else if (!c_ && cb && (b.imm == 3 || b.imm == 5 || b.imm == 9)) x_lea(RAX, mbi(RAX, RAX, (int)b.imm - 1, 0));
            else if (cb && fits32(b.imm)) x_imul_rri(RAX, RAX, (int32_t)b.imm);
            else if (b.k == L_REG) x_imul_rr(RAX, b.reg);
            else { load_int(RCX, b, bt); x_imul_rr(RAX, RCX); }
        } else alu_with(e->op == OP_ADD ? ALU_ADD : ALU_SUB, b, bt);
        if (c_) {
            int op = e->op == OP_ADD ? AR_ADD : e->op == OP_SUB ? AR_SUB : AR_MUL;
            if (wide && op == AR_MUL && a_lit) x_jcc(CC_O, arith_stub_lit(loc, arith_code(t, op), e->a->ival, b, bt));
            else if (keep_a) x_jcc(CC_O, arith_stub(loc, arith_code(t, op) | swap, R10, b, bt));
            else if (wide) x_jcc(sg ? CC_O : CC_B, arith_stub(loc, arith_code(t, op) | AR_RESULT | swap, RAX, b, bt));
            else {
                // rax holds the whole result: the operands were widened to 64 bits
                x_mov_rr(RDX, RAX);
                x_ext(RDX, tt->size, sg);
                x_alu_rr(ALU_CMP, RDX, RAX);
                x_jcc(CC_NE, arith_stub(loc, arith_code(t, op) | AR_RESULT | swap, RAX, b, bt));
            }
        } else norm(RAX, t);
        break;
    }
    case OP_DIV: case OP_MOD: {
        int k = cb ? log2_exact(b.imm) : -1;
        if (cb && b.imm == 1) { if (e->op == OP_MOD) x_mov_ri(RAX, 0); break; }
        if (k > 0 && (wide || !sg)) {
            // by a power of two: shifts and masks (rounding toward zero for signed numbers)
            if (!sg) {
                if (e->op == OP_DIV) x_shift_ri(5, RAX, k);
                else if (k < 32) x_alu_ri(ALU_AND, RAX, (1LL << k) - 1);
                else { x_mov_ri(RCX, (1LL << k) - 1); x_alu_rr(ALU_AND, RAX, RCX); }
                break;
            }
            x_mov_rr(RDX, RAX);
            x_shift_ri(7, RDX, 63);
            x_shift_ri(5, RDX, 64 - k);
            x_alu_rr(ALU_ADD, RAX, RDX);
            if (e->op == OP_DIV) x_shift_ri(7, RAX, k);
            else {
                if (k < 32) x_alu_ri(ALU_AND, RAX, (1LL << k) - 1);
                else { x_mov_ri(RCX, (1LL << k) - 1); x_alu_rr(ALU_AND, RAX, RCX); }
                x_alu_rr(ALU_SUB, RAX, RDX);
            }
            break;
        }
        if (cb && b.imm >= 3 && (sg || tt->size <= 4)) {
            // by another constant: multiply by its reciprocal (the value is a signed 64-bit number here)
            int64_t M;
            int sh;
            magic_signed(b.imm, &M, &sh);
            x_mov_rr(RCX, RAX);
            x_mov_ri(RDX, M);
            x_unary(5, RDX);                      // rdx:rax = n * M
            if (M < 0) x_alu_rr(ALU_ADD, RDX, RCX);
            if (sh) x_shift_ri(7, RDX, sh);
            x_mov_rr(RAX, RDX);
            x_shift_ri(5, RAX, 63);
            x_alu_rr(ALU_ADD, RDX, RAX);          // the quotient, rounded toward zero
            if (e->op == OP_DIV) x_mov_rr(RAX, RDX);
            else {
                if (fits32(b.imm)) x_imul_rri(RDX, RDX, (int32_t)b.imm);
                else { x_mov_ri(RAX, b.imm); x_imul_rr(RDX, RAX); }
                x_mov_rr(RAX, RCX);
                x_alu_rr(ALU_SUB, RAX, RDX);
            }
            norm(RAX, t);
            break;
        }
        bool c_ = chk(e);
        int done = new_label();
        load_int(RCX, b, bt);
        if (c_ && !(cb && b.imm != 0)) {
            x_test_rr(RCX, RCX);
            x_jcc(CC_E, arith_stub(loc, arith_code(t, e->op == OP_DIV ? AR_DIV0 : AR_MOD0), RAX, limm(0), NULL));
        }
        if (c_ && sg && !(cb && b.imm != -1)) {
            int ok = new_label();
            x_alu_ri(ALU_CMP, RCX, -1);
            x_jcc(CC_NE, ok);
            if (e->op == OP_MOD) { x_mov_ri(RAX, 0); x_jmp(done); }
            else {
                int64_t mn = wide ? INT64_MIN : -(1LL << (tt->size * 8 - 1));
                x_mov_ri(RDX, mn);
                x_alu_rr(ALU_CMP, RAX, RDX);
                x_jcc(CC_E, arith_stub(loc, arith_code(t, AR_DIV), RAX, limm(-1), t));
            }
            bind_label(ok);
        }
        if (sg) { x_cqo(); x_unary(7, RCX); }
        else { x_mov_ri(RDX, 0); x_unary(6, RCX); }
        if (e->op == OP_MOD) x_mov_rr(RAX, RDX);
        norm(RAX, t);
        bind_label(done);
        break;
    }
    case OP_SHL: case OP_SHR:
        if (cb && b.imm >= 0 && b.imm < tt->size * 8) {
            if (b.imm) x_shift_ri(e->op == OP_SHL ? 4 : sg ? 7 : 5, RAX, (int)b.imm);
            norm(RAX, t);
            break;
        }
        load_int(RCX, b, bt);
        if (chk(e)) {
            x_alu_ri(ALU_CMP, RCX, tt->size * 8);
            x_jcc(CC_AE, stub(ST_SHIFT, loc, 0, 0));
        }
        x_shift_cl(e->op == OP_SHL ? 4 : sg ? 7 : 5, RAX);
        norm(RAX, t);
        break;
    case OP_BAND: alu_with(ALU_AND, b, bt); break;
    case OP_BOR: alu_with(ALU_OR, b, bt); break;
    default: alu_with(ALU_XOR, b, bt); break;
    }
}

static void unop_x(CExpr *e) {
    Type *t = e->type;
    ev(e->a);
    if (type_is_float(t)) {
        x_movf_rm(1, mabs(const_label(t == t_f32 ? 0x80000000ull : 0x8000000000000000ull, 16), 0), 0);
        x_xorp(0, 1);
        return;
    }
    if (e->op == OP_BITNOT) { x_unary(2, RAX); norm(RAX, t); return; }
    if (chk(e) && type_is_int(t)) {
        int loc = locid(e->loc);
        if (L(t)->size == 8) { x_unary(3, RAX); x_jcc(CC_O, arith_stub(loc, arith_code(t, AR_NEG), -1, limm(0), NULL)); return; }
        x_alu_ri(ALU_CMP, RAX, -(1LL << (L(t)->size * 8 - 1)));
        x_jcc(CC_E, arith_stub(loc, arith_code(t, AR_NEG), -1, limm(0), NULL));
    }
    x_unary(3, RAX);
    norm(RAX, t);
}

// ---- making values

// A part of a value being built: one kept in memory that can leave early is built in
// a temporary of its own, then moved in, so that it is not released twice (by its own
// scope and by the value being built).
static void ev_field(CExpr *e, VL dst) {
    if (vc(e->type) == VC_AGG && has_block(e)) { VL t = ev_tmp(e); copy_loc(dst, t, e->type); }
    else ev_to(e, dst);
}

static void tuple_x(CExpr *e, VL *dst) {
    Type *t = e->type;
    VL d = *dst;
    zero_bytes(d, L(t)->size);
    push_sc(0);
    sc_add(d, t);
    for (int i = 0; i < e->nargs; i++) {
        int m = fdepth;
        ev_field(e->args[i], lplus(d, L(t)->foff[i]));
        fdepth = m;
    }
    pop_sc(false);
}

// An array filled with nothing but zeros.
static bool all_zero(CExpr *e) {
    if (e->kind == CE_INT || e->kind == CE_BOOL) return e->ival == 0 && vc(e->type) == VC_INT && !managed(e->type);
    if (e->kind == CE_FLOAT) return e->fval == 0 && !__builtin_signbit(e->fval);
    if (e->kind != CE_ARRAY) return false;
    for (int i = 0; i < e->nargs; i++) if (!all_zero(e->args[i])) return false;
    return true;
}

static bool const_array(CExpr *e) {
    if (e->kind != CE_ARRAY) return false;
    for (int i = 0; i < e->nargs; i++) {
        CExpr *a = e->args[i];
        if (!(a->kind == CE_INT || a->kind == CE_FLOAT || a->kind == CE_BOOL) && !const_array(a)) return false;
    }
    return true;
}

static void array_x(CExpr *e, VL *dst) {
    Type *t = e->type, *et = t->elem;
    VL d = *dst;
    int es = L(et)->size, size = L(t)->size;
    if (all_zero(e)) { zero_bytes(d, size); return; }
    if (!e->index) {
        // every element is written out
        if (managed(t)) zero_bytes(d, size);
        push_sc(0);
        sc_add(d, t);
        for (int i = 0; i < e->nargs; i++) {
            int m = fdepth;
            ev_field(e->args[i], lplus(d, i * es));
            fdepth = m;
        }
        pop_sc(false);
        return;
    }
    // the same few values over and over: they are worked out once, and the part that is filled
    // is then copied after itself, twice as much each time
    int k = e->nargs;
    VL *pv = xalloc(sizeof(VL) * (size_t)(k + 1));
    if (managed(et)) {
        push_sc(0);
        for (int i = 0; i < k; i++) { pv[i] = ev_tmp(e->args[i]); sc_add(pv[i], et); }
        pop_sc(false);
        for (int i = 0; i < k; i++) copy_loc(lplus(d, i * es), pv[i], et);
    } else {
        for (int i = 0; i < k; i++) {
            int m = fdepth;
            ev_field(e->args[i], lplus(d, i * es));
            fdepth = m;
        }
    }
    for (int have = k * es; have < size; ) {
        int n = have < size - have ? have : size - have;
        copy_bytes(lplus(d, have), d, n);
        have += n;
    }
    if (managed(et)) {
        retain_at(d, t);
        for (int i = 0; i < k; i++) release_at(pv[i], et);
    }
}

static void list_x(CExpr *e) {
    Type *t = e->type, *et = t->elem;
    Args a = { 0 };
    arg_lab(&a, td_label(et));
    arg_imm(&a, e->nargs);
    call_rt("csn_list_new", &a, NULL);
    VL l = tmp8();
    x_store(mb(RBP, l.off), RAX, 8);
    push_sc(0);
    sc_add(l, t);
    int sz = L(et)->size;
    for (int i = 0; i < e->nargs; i++) {
        int m = fdepth;
        if (vc(et) == VC_AGG) {
            VL v = ev_tmp(e->args[i]);
            x_load(RAX, mb(RBP, l.off), 8, false);
            x_load(RAX, mb(RAX, 24), 8, false);
            VL el = tmp8();
            x_lea(RAX, mb(RAX, i * sz));
            x_store(mb(RBP, el.off), RAX, 8);
            copy_loc(lind(el.off, 0), v, et);
        } else {
            ev(e->args[i]);
            x_load(R10, mb(RBP, l.off), 8, false);
            x_load(R10, mb(R10, 24), 8, false);
            if (vc(et) == VC_INT) x_store(mb(R10, i * sz), RAX, sz);
            else x_movf_mr(mb(R10, i * sz), 0, vc(et) == VC_F32);
        }
        x_load(RAX, mb(RBP, l.off), 8, false);
        x_mov_mi(mb(RAX, 8), i + 1, 8);
        fdepth = m;
    }
    pop_sc(false);
    x_load(RAX, mb(RBP, l.off), 8, false);
}

static void map_x(CExpr *e) {
    Type *t = e->type;
    Args a = { 0 };
    call_rt("csn_map_new", &a, NULL);
    VL m = tmp8();
    x_store(mb(RBP, m.off), RAX, 8);
    push_sc(0);
    sc_add(m, t);
    if (e->kind == CE_SET) {
        for (int i = 0; i < e->nargs; i++) { int mk = fdepth; map_put_x(m, t, e->args[i], NULL); fdepth = mk; }
    } else {
        for (int i = 0; i + 1 < e->nargs; i += 2) {
            int mk = fdepth;
            VL k = ev_tmp(e->args[i]);
            push_sc(0);
            sc_add(k, t->elem);          // the key is released if the value leaves early
            VL v = ev_tmp(e->args[i + 1]);
            pop_sc(false);
            VL ex_ = tmp8();
            Args b = { 0 };
            arg_ptr(&b, m);
            arg_ptr(&b, k);
            map_tds(&b, t);
            arg_ptr(&b, ex_);
            call_rt("csn_map_put", &b, NULL);
            VL slot = tmp8();
            x_store(mb(RBP, slot.off), RAX, 8);
            int skip = new_label();
            x_load(RAX, mb(RBP, ex_.off), 1, false);
            x_test_rr(RAX, RAX);
            x_jcc(CC_E, skip);
            release_at(k, t->elem);
            release_at(lind(slot.off, 0), t->val);
            bind_label(skip);
            copy_loc(lind(slot.off, 0), v, t->val);
            fdepth = mk;
        }
    }
    pop_sc(false);
    x_load(RAX, mb(RBP, m.off), 8, false);
}

// a new block: alloc0(size); rc = 1; then fields
static VL new_block(int size) {
    Args a = { 0 };
    arg_imm(&a, size);
    call_rt("csn_alloc0", &a, NULL);
    x_mov_mi(mb(RAX, 0), 1, 8);
    VL r = tmp8();
    x_store(mb(RBP, r.off), RAX, 8);
    return r;
}

static void enum_x(CExpr *e) {
    Type *t = e->type;
    if (!type_is_boxed_enum(t)) { x_mov_ri(RAX, e->index); return; }
    if (e->nargs == 0) { x_lea_label(RAX, enum_const_label(t, e->index)); return; }
    TL *tt = L(t);
    VL r = new_block(tt->objsize);
    x_mov_mi(mb(RAX, CSN_BENUM_TAG), e->index, 4);
    push_sc(0);
    sc_add(r, t);
    for (int i = 0; i < e->nargs; i++) { int m = fdepth; ev_field(e->args[i], lind(r.off, tt->coff[e->index][i])); fdepth = m; }
    pop_sc(false);
    x_load(RAX, mb(RBP, r.off), 8, false);
}

static void new_x(CExpr *e) {
    Type *t = e->type;
    TL *tt = L(t);
    VL r = new_block(tt->objsize);
    x_lea_label(RCX, cls_label(t));
    x_store(mb(RAX, 8), RCX, 8);
    push_sc(0);
    sc_add(r, t);
    for (int i = 0; i < e->nargs; i++) { int m = fdepth; ev_field(e->args[i], lind(r.off, tt->foff[i])); fdepth = m; }
    pop_sc(false);
    x_load(RAX, mb(RBP, r.off), 8, false);
}

// code made between functions: forwarders (kind 0, 1) and closure drop functions (kind 2)
typedef struct { int kind; Func *f; int label; int rec; } Pending;
static VEC(Pending) pending;

// lambdas: the layout of their captured values
typedef struct { int size; int *off; int clo; int rec; int drop; } CloInfo;
static PMap clo_infos;
static CloInfo *clo_info(Func *f) {
    CloInfo *ci = pmap_get(&clo_infos, f);
    if (ci) return ci;
    ci = xalloc(sizeof *ci);
    ci->clo = ci->rec = ci->drop = -1;
    ci->off = xalloc(sizeof(int) * (size_t)(f->ncaptures + 1));
    int pos = CSN_CLO_HDR;
    for (int i = 0; i < f->ncaptures; i++) {
        TL *c = tl(f->captures[i]->type);
        int sz = f->captures[i]->is_ref ? 8 : c->size, a = f->captures[i]->is_ref ? 8 : c->align;
        pos = al(pos, a);
        ci->off[i] = pos;
        pos += sz;
    }
    ci->size = al(pos, 8);
    pmap_put(&clo_infos, f, ci);
    return ci;
}
// a closure that never goes away: { rc = -1, fn, drop = NULL, size = 0 }
static int static_closure(int fn_label) {
    Bytes *d = &segs[SEG_DATA];
    bytes_align(d, 16);
    int l = new_label();
    bind_label_at(l, SEG_DATA, d->len);
    put64(d, (uint64_t)-1);
    put_addr(SEG_DATA, fn_label);
    put64(d, 0);
    put64(d, 0);
    return l;
}

static VEC(Func *) lambdas_seen;

static void closure_x(CExpr *e) {
    Func *f = e->fn;
    CloInfo *ci = clo_info(f);
    if (f->ncaptures == 0) {
        if (ci->clo < 0) ci->clo = static_closure(func_label(f));
        x_lea_label(RAX, ci->clo);
        return;
    }
    if (ci->drop < 0) {
        Type **ft = xalloc(sizeof(Type *) * (size_t)f->ncaptures);
        for (int i = 0; i < f->ncaptures; i++) ft[i] = f->captures[i]->is_ref ? t_int : f->captures[i]->type;
        ci->rec = record_td(f->ncaptures, ci->off, ft);
        ci->drop = new_label();
        Pending pd = { 2, NULL, ci->drop, ci->rec };
        vec_push(pending, pd);
    }
    VL r = new_block(ci->size);
    x_lea_label(RCX, func_label(f));
    x_store(mb(RAX, 8), RCX, 8);
    x_lea_label(RCX, ci->drop);
    x_store(mb(RAX, 16), RCX, 8);
    x_mov_mi(mb(RAX, 24), ci->size, 8);
    for (int i = 0; i < f->ncaptures; i++) {
        int m = fdepth;
        if (e->refs && e->refs[i]) {
            lea_loc(RAX, var_loc(e->args[i]->var));
            x_store(lmem(lind(r.off, ci->off[i]), R10), RAX, 8);
        } else ev_to(e->args[i], lind(r.off, ci->off[i]));
        fdepth = m;
    }
    x_load(RAX, mb(RBP, r.off), 8, false);
}

static PMap funcref_clos;
static void funcref_x(CExpr *e) {
    int *p = pmap_get(&funcref_clos, e->fn);
    if (!p) {
        p = xalloc(sizeof(int));
        Pending pd = { 0, e->fn, new_label(), 0 };
        vec_push(pending, pd);
        *p = static_closure(pd.label);
        pmap_put(&funcref_clos, e->fn, p);
    }
    x_lea_label(RAX, *p);
}

static void to_iface_x(CExpr *e, VL *dst) {
    Type *t = e->type;
    VL d = *dst;
    if (e->a->type->kind == TY_STRUCT || e->a->type->kind == TY_ENUM) {
        Type *st = e->a->type;
        TL *s = L(st);
        bool pre = has_block(e->a);     // can leave early: worked out before the box exists
        VL sv = { 0 };
        if (pre) sv = ev_tmp(e->a);
        Args a = { 0 };
        arg_imm(&a, al(CSN_OBJ_HDR + s->size, 8));
        call_rt("csn_alloc0", &a, NULL);
        x_mov_mi(mb(RAX, 0), 1, 8);
        x_lea_label(RCX, cls_label(st));
        x_store(mb(RAX, 8), RCX, 8);
        VL v = tmp8();
        x_store(mb(RBP, v.off), RAX, 8);
        if (pre) copy_loc(lind(v.off, CSN_OBJ_HDR), sv, st);
        else ev_to(e->a, lind(v.off, CSN_OBJ_HDR));
        a.len = 0;
        arg_lab(&a, cls_label(st));
        arg_imm(&a, t->id);
        call_rt("csn_find_itab", &a, NULL);
        x_store(lmem(lplus(d, 8), R10), RAX, 8);
        load_int(RAX, v, t_int);
        x_store(lmem(d, R10), RAX, 8);
        return;
    }
    VL v = tmp8();
    ev(e->a);
    x_store(mb(RBP, v.off), RAX, 8);
    x_load(RDI, mb(RAX, 8), 8, false);
    x_mov_ri(RSI, t->id);
    xcall(rt("csn_find_itab"));
    x_store(lmem(lplus(d, 8), R10), RAX, 8);
    load_int(RAX, v, t_int);
    x_store(lmem(d, R10), RAX, 8);
}

static void call_iface_x(CExpr *e, VL *dst) {
    Type *t = e->type;
    Post q = { 0 };
    VL r = ev_tmp(e->args[0]);
    Args a = { 0 };
    VL res = { 0 };
    bool mem_ret = vc(t) == VC_AGG;
    if (mem_ret) { res = *dst; arg_ptr(&a, res); }
    arg_word(&a, r);
    // what is already worked out is released if a later argument leaves early (`try`)
    push_sc(0);
    sc_add(r, e->args[0]->type);
    for (int i = 1; i < e->nargs; i++) {
        if (e->refs && e->refs[i]) { VL l = lv(e->args[i], &q); arg_ptr(&a, l); }
        else { VL tn = ev_tmp(e->args[i]); sc_add(tn, e->args[i]->type); arg_val(&a, e->args[i]->type, tn); }
    }
    pop_sc(false);
    VL fp = tmp8();
    x_load(RAX, lmem(lplus(r, 8), R11), 8, false);
    x_load(RAX, mb(RAX, 8 * e->index), 8, false);
    x_store(mb(RBP, fp.off), RAX, 8);
    trace_call(e);
    do_call(&a, -1, fp);
    run_post(&q, t);
}

static void call_closure_x(CExpr *e, VL *dst) {
    Type *t = e->type;
    Post q = { 0 };
    VL f = borrow1(e->a, &q);
    if (is_path(e->a) && e->nargs) {
        // the function value is read before its arguments are worked out
        VL fv = tmp8();
        load_int(RAX, f, e->a->type);
        x_store(mb(RBP, fv.off), RAX, 8);
        f = fv;
    }
    Args a = { 0 };
    bool mem_ret = vc(t) == VC_AGG;
    if (mem_ret) arg_ptr(&a, *dst);
    arg_word(&a, in_mem(f, e->a->type));
    // what is already worked out is released if a later argument leaves early (`try`)
    push_sc(0);
    if (!is_path(e->a)) sc_add(f, e->a->type);     // a function value worked out here
    for (int i = 0; i < e->nargs; i++) { VL tn = ev_tmp(e->args[i]); sc_add(tn, e->args[i]->type); arg_val(&a, e->args[i]->type, tn); }
    pop_sc(false);
    VL fp = tmp8();
    load_int(RAX, a.data[mem_ret ? 1 : 0].src, t_int);
    x_load(RAX, mb(RAX, 8), 8, false);
    x_store(mb(RBP, fp.off), RAX, 8);
    trace_call(e);
    do_call(&a, -1, fp);
    run_post(&q, t);
}

static void slice_x(CExpr *e) {
    Post q = { 0 };
    VL b = borrow1(e->a, &q);
    VL base = tmp8(), lo = tmp8(), hi = tmp8();
    load_int(RAX, b, e->a->type);
    x_store(mb(RBP, base.off), RAX, 8);
    push_sc(0);
    sc_add_post(&q, 0);         // released if a bound leaves early
    if (e->b) ev(e->b); else x_mov_ri(RAX, 0);
    x_store(mb(RBP, lo.off), RAX, 8);
    if (e->c) ev(e->c);
    else { x_load(RAX, mb(RBP, base.off), 8, false); x_load(RAX, mb(RAX, 8), 8, false); }
    pop_sc(false);
    x_store(mb(RBP, hi.off), RAX, 8);
    Args a = { 0 };
    arg_word(&a, base);
    arg_word(&a, lo);
    arg_word(&a, hi);
    if (e->a->type == t_string) {
        arg_imm(&a, locid(e->loc));
        arg_imm(&a, chk(e));
        call_rt("csn_str_slice", &a, NULL);
    } else {
        arg_lab(&a, td_label(e->type->elem));
        arg_imm(&a, locid(e->loc));
        arg_imm(&a, chk(e));
        call_rt("csn_list_slice", &a, NULL);
    }
    run_post(&q, e->type);
}

// ---- the expression switch

// Evaluate e to an owned value: in rax / xmm0, or written to *dst for values kept in memory.
static void gen(CExpr *e, VL *dst) {
    Type *t = e->type;
    if (t->kind == TY_ERROR) return;
    int mark = fdepth;
    if (vc(t) == VC_AGG && !dst) {
        // a value kept in memory that nobody wants: work it out, then let it go
        VL d = tmp_for(t);
        gen(e, &d);
        release_at(d, t);
        fdepth = mark;
        return;
    }
    Mem pm;
    if (vc(t) != VC_AGG && (e->kind == CE_INDEX || e->kind == CE_FIELD || e->kind == CE_TUPLE_GET) && path_mem(e, &pm)) {
        Mem m = pm;
        if (vc(t) == VC_INT) { x_load(RAX, m, L(t)->size, L(t)->sign); if (managed(t)) retain_rax(); }
        else x_movf_rm(0, m, vc(t) == VC_F32);
        fdepth = mark;
        return;
    }
    if (is_path(e)) {
        VL p = peek(e);
        if (vc(t) == VC_AGG) {
            copy_loc(*dst, p, t);
            if (e->kind != CE_NONE) retain_at(*dst, t);
        } else {
            load_v(p, t);
            if (e->kind != CE_STR && e->kind != CE_NONE && managed(t)) retain_rax();
        }
        fdepth = mark;
        return;
    }
    Post q = { 0 };
    switch (e->kind) {
    case CE_MAP_GET: {
        Type *mt = e->a->type;
        if (e->empty) {
            // read as part of a change (`m[k] += f()`): a missing key gets the empty value now
            VL p = lv(e, &q);
            if (vc(t) == VC_AGG) { copy_loc(*dst, p, t); retain_at(*dst, t); }
            else { load_v(p, t); if (managed(t)) retain_rax(); }
            run_post(&q, t);
            break;
        }
        VL m = borrow1(e->a, &q);
        push_sc(0);
        sc_add_post(&q, 0);
        VL k = addr_of(e->b, &q);
        pop_sc(false);
        Args a = { 0 };
        arg_word(&a, m);
        arg_ptr(&a, k);
        map_tds(&a, mt);
        arg_imm(&a, locid(e->loc));
        call_rt("csn_map_get", &a, NULL);
        VL p = tmp8();
        x_store(mb(RBP, p.off), RAX, 8);
        if (vc(t) == VC_AGG) { copy_loc(*dst, lind(p.off, 0), t); retain_at(*dst, t); }
        else { load_v(lind(p.off, 0), t); if (managed(t)) retain_rax(); }
        run_post(&q, t);
        break;
    }
    case CE_FIELD: case CE_TUPLE_GET: case CE_ENUM_GET: case CE_INDEX: {
        if (in_array(e)) {
            VL p = look(e, &q);
            if (vc(t) == VC_AGG) { copy_loc(*dst, p, t); retain_at(*dst, t); }
            else { load_v(p, t); if (managed(t)) retain_rax(); }
            run_post(&q, t);
            break;
        }
        if (e->kind == CE_INDEX && vc(t) != VC_AGG && is_quiet_path(e->a) && !has_effects(e->b)) {
            // as borrow_all does it: the index first, then a look at the list in place
            ev(e->b);
            x_mov_rr(RCX, RAX);
            VL l = peek(e->a);
            load_int(RAX, l, e->a->type);
            Mem m = index_mem(e, t, e->a->type == t_string);
            if (vc(t) == VC_INT) { x_load(RAX, m, L(t)->size, L(t)->sign); if (managed(t)) retain_rax(); }
            else x_movf_rm(0, m, vc(t) == VC_F32);
            break;
        }
        if (e->kind == CE_INDEX) {
            VL c[2];
            CExpr *ops[2] = { e->a, e->b };
            borrow_all(ops, 2, c, &q);
            bool is_str = e->a->type == t_string;
            load_int(RCX, c[1], e->b->type);
            load_int(RAX, c[0], e->a->type);
            index_addr(e, t, is_str);
            VL p = tmp8();
            x_store(mb(RBP, p.off), RAX, 8);
            if (vc(t) == VC_AGG) { copy_loc(*dst, lind(p.off, 0), t); retain_at(*dst, t); }
            else { load_v(lind(p.off, 0), t); if (managed(t)) retain_rax(); }
            run_post(&q, t);
            break;
        }
        // the base is a temporary: take the part out, then let the rest go
        VL b = ev_tmp(e->a);
        post_add(&q, b, e->a->type);
        CVar fake = { 0 };
        fake.name = "<base>";
        fake.type = e->a->type;
        set_var(&fake, b);
        CExpr base = { 0 };
        base.kind = CE_VAR;
        base.type = e->a->type;
        base.var = &fake;
        CExpr tmpv = *e;
        tmpv.a = &base;
        VL p = peek(&tmpv);
        if (vc(t) == VC_AGG) { copy_loc(*dst, p, t); retain_at(*dst, t); }
        else { load_v(p, t); if (managed(t)) retain_rax(); }
        run_post(&q, t);
        break;
    }
    case CE_OPT_GET:
        if (type_opt_is_pointer(e->a->type)) { gen(e->a, dst); break; }
        {
            VL o = ev_tmp(e->a);
            VL v = lplus(o, L(e->a->type)->voff);
            if (vc(t) == VC_AGG) copy_loc(*dst, v, t);
            else load_v(v, t);
        }
        break;
    case CE_UPCAST: case CE_DOWNCAST:
        gen(e->a, dst);
        break;
    case CE_UNOP: unop_x(e); break;
    case CE_BINOP: binop_x(e); break;
    case CE_CMP: cmp_x(e); break;
    case CE_AND: case CE_OR: {
        int done = new_label();
        ev(e->a);
        x_test_rr(RAX, RAX);
        x_jcc(e->kind == CE_AND ? CC_E : CC_NE, done);
        ev(e->b);
        bind_label(done);
        break;
    }
    case CE_NOT: ev(e->a); x_alu_ri(ALU_XOR, RAX, 1); break;
    case CE_COND: {
        int els = new_label(), done = new_label();
        cond_jump(e->a, false, els);
        gen(e->b, dst);
        x_jmp(done);
        bind_label(els);
        gen(e->c, dst);
        bind_label(done);
        break;
    }
    case CE_CALL: case CE_CALL_VIRT: call_x(e, dst); break;
    case CE_CALL_IFACE: call_iface_x(e, dst); break;
    case CE_CALL_CLOSURE: call_closure_x(e, dst); break;
    case CE_INTR: intr_x(e, dst); break;
    case CE_LIST: list_x(e); break;
    case CE_MAP: case CE_SET: map_x(e); break;
    case CE_TUPLE: case CE_STRUCT: tuple_x(e, dst); break;
    case CE_ARRAY: array_x(e, dst); break;
    case CE_ENUM: enum_x(e); break;
    case CE_NEW: new_x(e); break;
    case CE_CLOSURE: closure_x(e); break;
    case CE_FUNCREF: funcref_x(e); break;
    case CE_CONV: conv_x(e); break;
    case CE_OPT_WRAP:
        if (type_opt_is_pointer(t)) { gen(e->a, NULL); break; }
        zero_bytes(*dst, L(t)->size);
        x_mov_mi(lmem(*dst, R10), 1, 1);
        ev_to(e->a, lplus(*dst, L(t)->voff));
        break;
    case CE_OPT_HAS: {
        VL v = borrow1(e->a, &q);
        if (type_opt_is_pointer(e->a->type)) {
            load_int(RAX, v, e->a->type);
            x_test_rr(RAX, RAX);
            x_setcc(CC_NE, RAX);
        } else x_load(RAX, lmem(v, R11), 1, false);
        run_post(&q, t_bool);
        break;
    }
    case CE_ENUM_TAG: {
        VL v = borrow1(e->a, &q);
        load_int(RAX, v, e->a->type);
        if (type_is_boxed_enum(e->a->type)) x_load(RAX, mb(RAX, CSN_BENUM_TAG), 4, true);
        run_post(&q, t_int);
        break;
    }
    case CE_IS: {
        VL v = borrow1(e->a, &q);
        Args a = { 0 };
        arg_word(&a, in_mem(v, e->a->type));
        arg_lab(&a, cls_label(e->type2));
        call_rt("csn_obj_is", &a, t_bool);
        run_post(&q, t_bool);
        break;
    }
    case CE_TO_IFACE: to_iface_x(e, dst); break;
    case CE_BLOCK: block_x(e, dst); break;
    case CE_STRBUILD: strbuild_x(e); break;
    case CE_RANGE: {
        VL d = *dst;
        ev(e->a);
        x_store(lmem(d, R10), RAX, 8);
        ev(e->b);
        x_store(lmem(lplus(d, 8), R10), RAX, 8);
        break;
    }
    case CE_SLICE: slice_x(e); break;
    default:
        fatal("internal error: native code generator: expression kind %d", e->kind);
    }
    fdepth = mark;
}

// ---------------------------------------------------------------- statements

static void st(CStmt *s);
static int gen_nyields;
typedef struct { int label; VEC(RV) live; } YieldPt;
static VEC(YieldPt) yields;
static VL gen_slot, out_slot;

static void st_list(CStmt **ss, int n) {
    for (int i = 0; i < n; i++) st(ss[i]);
}
static void st_block(CStmt **ss, int n) {
    int m = fdepth;
    push_sc(0);
    st_list(ss, n);
    pop_sc(true);
    fdepth = m;
}

static CExpr **find_place_read(CExpr **pe, bool *others_have_effects) {
    CExpr *e = *pe;
    if (!e) return NULL;
    if (e->place_read) return pe;
    CExpr **found = NULL;
    CExpr **kids[3] = { &e->a, &e->b, &e->c };
    for (int i = 0; i < 3; i++) {
        if (!*kids[i]) continue;
        CExpr **f = find_place_read(kids[i], others_have_effects);
        if (f) found = f; else if (has_effects(*kids[i])) *others_have_effects = true;
    }
    for (int i = 0; i < e->nargs; i++) {
        CExpr **f = find_place_read(&e->args[i], others_have_effects);
        if (f) found = f; else if (has_effects(e->args[i])) *others_have_effects = true;
    }
    if (e->kind == CE_BLOCK || e->kind == CE_CALL || e->kind == CE_CALL_VIRT || e->kind == CE_CALL_CLOSURE || e->kind == CE_CALL_IFACE) *others_have_effects = true;
    return found;
}

// store a plain value (described by v) at m; m's registers are not touched
static void store_plain(Mem m, VL v, Type *t, Type *vt) {
    if (vc(t) == VC_INT) {
        if (v.k == L_IMM && fits32(v.imm)) { x_mov_mi(m, (int32_t)v.imm, L(t)->size); return; }
        load_int(RDX, v, vt);
        x_store(m, RDX, L(t)->size);
    } else {
        load_flt(2, v, vt);
        x_movf_mr(m, 2, vc(t) == VC_F32);
    }
}

// `x = y` and `x = x op y` when x is in a register: no trip through rax
static bool assign_in_place(CVar *var, VL v, CExpr *e) {
    VL b;
    if (v.k != L_REG && v.k != L_XREG) return false;
    if (simple_loc(e, &b)) {
        if (v.k == L_REG) load_int(v.reg, b, e->type);
        else load_flt(v.reg, b, e->type);
        return true;
    }
    if (e->kind != CE_BINOP || e->a->kind != CE_VAR || e->a->var != var || !simple_loc(e->b, &b)) return false;
    Type *t = e->type;
    if (v.k == L_XREG) {
        int op = e->op == OP_ADD ? 0x58 : e->op == OP_SUB ? 0x5C : e->op == OP_MUL ? 0x59 : e->op == OP_DIV ? 0x5E : 0;
        if (!op) return false;
        if (b.k == L_XREG) x_fop(op, v.reg, b.reg, t == t_f32);
        else { if (b.k == L_IMM) b = in_mem(b, t); x_fop_m(op, v.reg, lmem(b, R11), t == t_f32); }
        return true;
    }
    if (L(t)->size != 8) return false;
    int op;
    switch (e->op) {
    case OP_ADD: op = ALU_ADD; break;
    case OP_SUB: op = ALU_SUB; break;
    case OP_BAND: op = ALU_AND; break;
    case OP_BOR: op = ALU_OR; break;
    case OP_BXOR: op = ALU_XOR; break;
    default: return false;
    }
    if (b.k == L_IMM && fits32(b.imm)) x_alu_ri(op, v.reg, b.imm);
    else if (b.k == L_REG) x_alu_rr(op, v.reg, b.reg);
    else { load_int(RCX, b, e->b->type); x_alu_rr(op, v.reg, RCX); }
    if ((e->op == OP_ADD || e->op == OP_SUB) && chk(e) && !e->wrapping)
        x_jcc(type_is_signed(t) ? CC_O : CC_B, arith_stub(locid(e->loc), arith_code(t, e->op == OP_ADD ? AR_ADD : AR_SUB) | AR_RESULT, v.reg, b, e->b->type));
    return true;
}

// `s = s + p1 + ... + pn` on text, the pieces added to the storage of s: emit_c's st_append
static bool st_append(CStmt *s, CExpr **parts, int n) {
    CExpr *target = s->target;
    if (target->kind != CE_VAR)
        for (int i = 0; i < n; i++) if (has_block(parts[i])) return false;
    Post q = { 0 }, p = { 0 };
    VL place, codes[8];
    if (target->kind == CE_VAR) place = var_loc(target->var);
    else {
        VL l = lv(target, &q);
        if (l.k == L_IND || l.k == L_FRAME || l.k == L_ABS) place = l;
        else {
            VL slot = tmp8();
            lea_loc(RAX, l);
            x_store(mb(RBP, slot.off), RAX, 8);
            place = lind(slot.off, 0);
        }
    }
    bool look = n == 1 && !is_lit(parts[0]) && is_path(parts[0]);
    push_sc(0);
    for (int i = 0; i < n && !look; i++) {
        CExpr *e = parts[i];
        if (is_lit(e)) { codes[i] = lit_loc(e); continue; }
        VL t = ev_tmp(e);
        post_add(&p, t, t_string);
        sc_add(t, t_string);
        codes[i] = t;
    }
    pop_sc(false);
    if (look) codes[0] = peek(parts[0]);
    for (int i = 0; i < n; i++) {
        Args a = { 0 };
        arg_val(&a, t_string, place);
        arg_val(&a, t_string, codes[i]);
        call_rt("csn_str_append", &a, t_string);
        store_v(place, t_string);
    }
    run_post(&p, NULL);
    run_post(&q, NULL);
    return true;
}

static void st_assign(CStmt *s) {
    CExpr *target = s->target;
    Type *t = target->type;
    if (t->kind == TY_ERROR) return;
    if (t == t_string) {
        CExpr *parts[8];
        int n = str_append_parts(s, parts, 8);
        if (n && st_append(s, parts, n)) return;
    }
    if (s->compound && target->kind != CE_VAR) {
        // find the target once, then read and write through that
        bool effects = false;
        CExpr **rd = find_place_read(&s->e, &effects);
        if (rd && !effects) {
            Post q = { 0 };
            VL l = lv(target, &q);
            VL place;
            int held = 0;
            if (l.k == L_IND && !managed(t) && vc(t) != VC_AGG && no_calls(s->e) && int_depth < 4) {
                // the place's address stays in a register while the value is worked out
                int r = int_scratch[int_depth++];
                held = 1;
                x_load(r, mb(RBP, l.off), 8, false);
                place = l;
                place.k = L_RMEM;
                place.reg = r;
            } else if (l.k == L_IND || l.k == L_FRAME || l.k == L_ABS) place = l;
            else {
                VL slot = tmp8();
                lea_loc(RAX, l);
                x_store(mb(RBP, slot.off), RAX, 8);
                place = lind(slot.off, 0);
            }
            CVar fake = { 0 };
            fake.name = "<place>";
            fake.type = t;
            set_var(&fake, place);
            CExpr fakev = { 0 };
            fakev.kind = CE_VAR;
            fakev.type = t;
            fakev.var = &fake;
            fakev.loc = target->loc;
            CExpr *saved = *rd;
            *rd = &fakev;
            if (!managed(t) && vc(t) != VC_AGG) {
                ev(s->e);
                *rd = saved;
                store_v(place, t);
                int_depth -= held;
                run_post(&q, NULL);
                return;
            }
            VL n = ev_tmp(s->e);
            *rd = saved;
            release_at(place, t);
            copy_loc(place, n, t);
            run_post(&q, NULL);
            return;
        }
    }
    if (target->kind == CE_MAP_GET) {
        Type *mt = target->a->type;
        Post q = { 0 };
        VL v = ev_tmp(s->e);
        push_sc(0);
        sc_add(v, mt->val);             // the value is released if the key leaves early
        VL m = lv(target->a, &q);
        sc_add_post(&q, 0);
        VL k = ev_tmp(target->b);
        pop_sc(false);
        VL ex_ = tmp8();
        Args a = { 0 };
        arg_ptr(&a, m);
        arg_ptr(&a, k);
        map_tds(&a, mt);
        arg_ptr(&a, ex_);
        call_rt("csn_map_put", &a, NULL);
        VL slot = tmp8();
        x_store(mb(RBP, slot.off), RAX, 8);
        int skip = new_label();
        x_load(RAX, mb(RBP, ex_.off), 1, false);
        x_test_rr(RAX, RAX);
        x_jcc(CC_E, skip);
        release_at(k, mt->elem);
        release_at(lind(slot.off, 0), mt->val);
        bind_label(skip);
        copy_loc(lind(slot.off, 0), v, mt->val);
        run_post(&q, NULL);
        return;
    }
    if (const_array(s->e)) {
        // made of numbers written in the program: built right where it goes, however big it is
        Post q = { 0 };
        VL l = lv(target, &q);
        gen(s->e, &l);
        run_post(&q, NULL);
        return;
    }
    if (target->kind == CE_VAR) {
        VL v = var_loc(target->var);
        if (!managed(t)) {
            if (vc(t) == VC_AGG) { VL n = ev_tmp(s->e); copy_loc(v, n, t); }
            else if (!assign_in_place(target->var, v, s->e)) { ev(s->e); store_v(v, t); }
            return;
        }
        VL n = ev_tmp(s->e);
        release_at(v, t);
        copy_loc(v, n, t);
        if (target->var->unique && t->kind == TY_LIST && !uq_is_fresh(s->e)) list_unique(v, t);
        return;
    }
    Post q = { 0 };
    if (!managed(t) && vc(t) != VC_AGG) {
        VL v;
        Type *vt = s->e->type;
        if (!simple_loc(s->e, &v)) { ev(s->e); v = save_v(t); vt = t; }
        if (target->kind == CE_INDEX && target->a->type->kind == TY_LIST) {
            VL l = lv(target->a, &q);
            bool uniq = (target->a->kind == CE_VAR && target->a->var->unique) || target->no_cow;
            bool pc = par_chk(target);
            VL i;
            if (!simple_loc(target->b, &i) || pc) {
                push_sc(0);
                sc_add_post(&q, 0);
                ev(target->b);
                pop_sc(false);
                if (uniq && !pc) { x_mov_rr(RCX, RAX); i = lreg(RCX); }
                else { i = tmp8(); x_store(mb(RBP, i.off), RAX, 8); }
            }
            if (!uniq) list_unique(l, target->a->type);
            if (pc) { stripe_test(target, i); no_stripe_once = true; }
            if (!(i.k == L_REG && i.reg == RCX)) load_int(RCX, i, t_int);
            load_int(RAX, l, target->a->type);
            Mem m = index_mem(target, t, false);
            store_plain(m, v, t, vt);
        } else {
            VL l = lv(target, &q);
            if (l.k == L_REG || l.k == L_XREG) { load_v(v, vt); store_v(l, t); }
            else { Mem m = lmem(l, R10); store_plain(m, v, t, vt); }
        }
        run_post(&q, NULL);
        return;
    }
    VL n = ev_tmp(s->e);
    push_sc(0);
    sc_add(n, t);                       // released if the place's index leaves early
    VL l = lv(target, &q);
    pop_sc(false);
    release_at(l, t);
    copy_loc(l, n, t);
    run_post(&q, NULL);
}

static void cond_false(CExpr *e, int label) {
    int mark = fdepth;
    cond_jump(e, false, label);
    fdepth = mark;
}

// a tail call: arguments go where the callee expects them, then this frame is reused
static void tailcall(CStmt *s) {
    CExpr *c = s->e;
    Func *g = c->fn;
    int off = g->is_method ? 1 : 0;
    VL *a = xalloc(sizeof(VL) * (size_t)(c->nargs + 1));
    for (int i = off; i < c->nargs; i++) {
        if (c->refs && c->refs[i]) {
            // a ref argument hands on the pointer this function was given
            VL p = var_loc(c->args[i]->var);
            VL t = tmp8();
            lea_loc(RAX, p);
            x_store(mb(RBP, t.off), RAX, 8);
            a[i] = t;
            continue;
        }
        a[i] = ev_tmp(c->args[i]);
    }
    if (g == fn) {
        release_locals_only();
        for (int i = off; i < c->nargs; i++) {
            CVar *p = fn->params[i - off];
            if (p->is_ref) continue;
            VL pl = var_loc(p);
            release_at(pl, p->type);
            copy_loc(pl, a[i], p->type);
        }
        if (req_noted(c)) x_mov_mi(mb(RBP, from_slot.off), locid(c->loc) + 1, 8);
        x_jmp(top_label);
        return;
    }
    VL recv = { 0 };
    if (off) {
        if (g->owner->kind == TY_STRUCT) {
            VL t = tmp8();
            lea_loc(RAX, var_loc(fn->this_var));
            x_store(mb(RBP, t.off), RAX, 8);
            recv = t;
        } else recv = ev_tmp(c->args[0]);
    }
    bool can = sig_compatible(fn, g) && !(c->kind == CE_CALL_VIRT && g->has_overrides) && !fn->is_generator && !g->is_lambda;
    if (!can) {
        Args args = { 0 };
        bool mem_ret = ret_in_mem(g);
        if (mem_ret) arg_word(&args, lframe(sret_slot));
        if (off) arg_word(&args, recv);
        for (int i = off; i < c->nargs; i++) {
            if (c->refs && c->refs[i]) arg_word(&args, a[i]);
            else arg_val(&args, c->args[i]->type, a[i]);
        }
        release_to_function();
        if (req_noted(c)) req_at = locid(c->loc);
        do_call(&args, func_label(g), (VL){ 0 });
        x_jmp(ret_label);
        return;
    }
    release_to_function();
    // values bigger than a word go into the memory this function's own arguments came in
    for (int i = off; i < c->nargs; i++) {
        CVar *p = fn->params[i - off];
        if (c->refs && c->refs[i]) continue;
        if (vc(p->type) == VC_AGG) {
            copy_loc(var_loc(p), a[i], p->type);
            VL pl = var_loc(p);
            VL t = tmp8();
            x_load(RAX, mb(RBP, pl.off), 8, false);
            x_store(mb(RBP, t.off), RAX, 8);
            a[i] = t;
        }
    }
    // now the registers and this frame's incoming stack slots
    int ng = 0, nx = 0, ns = 0;
    Args all = { 0 };
    if (ret_in_mem(g)) arg_word(&all, lframe(sret_slot));
    if (off) arg_word(&all, recv);
    for (int i = off; i < c->nargs; i++) {
        CVar *p = fn->params[i - off];
        if (vc(p->type) == VC_AGG || (c->refs && c->refs[i])) arg_word(&all, a[i]);
        else arg_val(&all, p->type, a[i]);
    }
    int *where = xalloc(sizeof(int) * (size_t)(all.len + 1));
    for (int i = 0; i < all.len; i++) {
        bool x = all.data[i].cls != VC_INT;
        if (x ? nx < 8 : ng < 6) where[i] = x ? nx++ : ng++;
        else where[i] = -1 - ns++;
    }
    for (int i = 0; i < all.len; i++) {
        if (where[i] >= 0) continue;
        Arg *gg = &all.data[i];
        Mem m = mb(RBP, 16 + 8 * (-1 - where[i]));
        if (gg->cls != VC_INT) { put_arg(gg, 0, true); x_movf_mr(m, 0, gg->cls == VC_F32); }
        else { put_arg(gg, RAX, false); x_store(m, RAX, 8); }
    }
    for (int i = 0; i < all.len; i++) {
        if (where[i] < 0) continue;
        Arg *gg = &all.data[i];
        if (gg->cls != VC_INT) put_arg(gg, where[i], true);
        else put_arg(gg, gpr_args[where[i]], false);
    }
    if (req_noted(c)) put_req(locid(c->loc) + 1);
    restore_regs();
    x_leave();
    x_jmp(func_label(g));
}

static void st(CStmt *s) {
    int mark = fdepth;
    switch (s->kind) {
    case CS_LET: {
        CVar *v = s->var;
        Type *t = v->type;
        if (!t || t->kind == TY_ERROR || t == t_void) return;
        VL l;
        VL *pre = pmap_get(&var_locs, v);
        if (fn->is_generator && pre) l = *pre;        // a generator's variable lives in its saved state
        else if (var_reg(v, &l)) set_var(v, l);
        else { l = tmp_for(t); set_var(v, l); }
        int m2 = fdepth;
        if (s->e && (l.k == L_REG || l.k == L_XREG)) { if (!assign_in_place(v, l, s->e)) ev_to(s->e, l); }
        else if (s->e) ev_to(s->e, l);
        else if (l.k == L_REG) x_mov_ri(l.reg, 0);
        else if (l.k == L_XREG) x_xorp(l.reg, l.reg);
        else zero_bytes(l, L(t)->size);
        sc_add(l, t);
        if (v->unique && t->kind == TY_LIST && s->e && !uq_is_fresh(s->e)) list_unique(l, t);
        fdepth = m2;
        return;
    }
    case CS_ASSIGN:
        st_assign(s);
        break;
    case CS_EXPR: {
        CExpr *e = s->e;
        if (e->kind == CE_BLOCK && !e->a) { st_block(e->stmts, e->nstmts); break; }
        if (e->type == t_void || e->type->kind == TY_ERROR) ev(e);
        else if (vc(e->type) == VC_AGG) { VL t = ev_tmp(e); release_at(t, e->type); }
        else { ev(e); if (managed(e->type)) release_rax(e->type); }
        break;
    }
    case CS_IF: {
        int els = new_label(), done = new_label();
        cond_false(s->e, els);
        fdepth = mark;
        st_block(s->body, s->nbody);
        if (s->nels) x_jmp(done);
        bind_label(els);
        if (s->nels) st_block(s->els, s->nels);
        bind_label(done);
        break;
    }
    case CS_LOOP: {
        int top = new_label(), brk = new_label(), cont = new_label();
        bind_label(top);
        if (s->e) cond_false(s->e, brk);
        fdepth = mark;
        push_sc(1);
        scope->brk = brk;
        scope->cont = cont;
        st_list(s->body, s->nbody);
        pop_sc(true);
        fdepth = mark;
        bind_label(cont);
        if (s->nstep) st_block(s->step, s->nstep);
        x_jmp(top);
        bind_label(brk);
        break;
    }
    case CS_BREAK: {
        Sc *l = release_to_loop();
        x_jmp(l->brk);
        break;
    }
    case CS_CONTINUE: {
        Sc *l = release_to_loop();
        x_jmp(l->cont);
        break;
    }
    case CS_YIELD: {
        // hand back the value, remember where to continue, and come back in at the label
        int k = ++gen_nyields;
        Type *yt = fn->yield_type;
        VL n = ev_tmp(s->e);
        copy_loc(lind(out_slot.off, 0), n, yt);
        x_load(R11, mb(RBP, gen_slot.off), 8, false);
        x_mov_mi(mb(R11, CSN_GEN_STATE), k, 4);
        x_mov_ri(RAX, 1);
        x_jmp(ret_label);
        YieldPt y = { new_label(), { 0 } };
        bind_label(y.label);
        for (Sc *sc = scope; sc; sc = sc->parent)
            for (int i = sc->vars.len - 1; i >= 0; i--) vec_push(y.live, sc->vars.data[i]);
        vec_push(yields, y);
        break;
    }
    case CS_RETURN:
        if (fn->is_generator) {
            release_to_function();
            x_load(R11, mb(RBP, gen_slot.off), 8, false);
            x_mov_mi(mb(R11, CSN_GEN_STATE), -1, 4);
            x_mov_ri(RAX, 0);
            x_jmp(ret_label);
            break;
        }
        if (s->e && !fn->is_ctor && fn->ret != t_void) {
            if (vc(fn->ret) == VC_AGG) {
                ev_to(s->e, lind(sret_slot, 0));
                release_to_function();
            } else if (!releases_to_function()) {
                ev(s->e);
            } else {
                ev(s->e);
                VL n = save_v(fn->ret);
                release_to_function();
                load_v(n, fn->ret);
            }
        } else {
            if (s->e) gen(s->e, NULL);
            release_to_function();
        }
        x_jmp(ret_label);
        break;
    case CS_TAILCALL:
        tailcall(s);
        break;
    case CS_BLOCK:
        st_block(s->body, s->nbody);
        break;
    case CS_CHECK: {
        if (s->proved && !opt_checked) break;
        int loc = locid(s->loc);
        int ok = new_label();
        cond_jump(s->e, true, ok);
        // the values in the condition, for the note of the stop: read only once it has failed
        StopValue vals[STOP_VALUES_MAX];
        int nv = stop_values(s->e, vals);
        for (int i = 0; i < nv; i++) {
            Post q = { 0 };
            VL v = addr_of(vals[i].e, &q);
            Args a = { 0 };
            arg_lab(&a, cstr_label(vals[i].label, (int)strlen(vals[i].label)));
            arg_lab(&a, td_label(vals[i].e->type));
            arg_ptr(&a, v);
            call_rt("csn_note_val", &a, NULL);
        }
        if (s->msg) {
            ev(s->msg);
            x_mov_rr(RSI, RAX);
            x_mov_ri(RDI, loc);
            x_call(rt("csn_stop_msg"));
        } else if (s->stop == STOP_REQUIRES && fn && req_tested(fn)) {
            // a `requires` names the call that failed it, when the call noted its place
            x_load(RSI, mb(RBP, from_slot.off), 8, false);
            x_mov_ri(RDI, loc);
            x_call(rt("csn_stop_requires"));
        } else {
            x_mov_ri(RDI, loc);
            x_mov_ri(RSI, s->stop);
            x_call(rt("csn_stop_check"));
        }
        bind_label(ok);
        break;
    }
    case CS_UNREACHABLE:
        x_mov_ri(RDI, locid(s->loc));
        x_call(rt("csn_unreachable"));
        break;
    case CS_LOCK: {
        // the value inside the mutex is reached through `var` for the body; on every way
        // out the mutex is given back (unlocked) and released
        VL m = ev_tmp(s->e);
        Args la = { 0 };
        arg_word(&la, m);
        arg_imm(&la, locid(s->loc));
        call_rt("csn_mutex_lock", &la, NULL);
        VL p = tmp8();
        load_int(RAX, m, t_int);
        x_lea(RAX, mb(RAX, CSN_MUTEX_VAL));
        x_store(mb(RBP, p.off), RAX, 8);
        set_var(s->var, lind(p.off, 0));
        push_sc(0);
        RV held = { m, s->e->type, true };
        vec_push(scope->vars, held);
        st_list(s->body, s->nbody);
        pop_sc(true);
        break;
    }
    }
    fdepth = mark;
}

// ---------------------------------------------------------------- functions

// ---- choosing which variables live in registers

typedef struct { CVar *v; double w; bool bad; } Cand;
static VEC(Cand) cands;
static PMap cand_of;

static bool reg_type(Type *t) {
    if (!t || t->kind == TY_ERROR) return false;
    int k = vc(t);
    return (k == VC_INT && !managed(t)) || k == VC_F64 || k == VC_F32;
}
static void ra_cand(CVar *v) {
    if (!reg_type(v->type) || v->is_ref || v->is_global) return;
    if (pmap_get(&cand_of, v)) return;
    Cand c = { v, 0, false };
    vec_push(cands, c);
    pmap_put(&cand_of, v, (void *)(intptr_t)cands.len);
}
static Cand *ra_get(CVar *v) {
    intptr_t i = (intptr_t)pmap_get(&cand_of, v);
    return i ? &cands.data[i - 1] : NULL;
}
static void ra_stmts(CStmt **ss, int n, double w);
static void ra_expr(CExpr *e, double w) {
    if (!e) return;
    if (e->kind == CE_VAR) { Cand *c = ra_get(e->var); if (c) c->w += w; return; }
    if ((e->kind == CE_CALL || e->kind == CE_CALL_VIRT || e->kind == CE_CALL_IFACE || e->kind == CE_CLOSURE) && e->refs)
        for (int i = 0; i < e->nargs; i++)
            if (e->refs[i] && e->args[i]->kind == CE_VAR) { Cand *c = ra_get(e->args[i]->var); if (c) c->bad = true; }
    ra_expr(e->a, w);
    ra_expr(e->b, w);
    ra_expr(e->c, w);
    for (int i = 0; i < e->nargs; i++) ra_expr(e->args[i], w);
    if (e->kind == CE_BLOCK) ra_stmts(e->stmts, e->nstmts, w);
}
static void ra_stmts(CStmt **ss, int n, double w) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        double wl = s->kind == CS_LOOP ? w * 8 : w;
        if (s->kind == CS_LET) { ra_cand(s->var); Cand *c = ra_get(s->var); if (c) c->w += w; }
        if (s->kind == CS_TAILCALL && s->e->refs)
            for (int k = 0; k < s->e->nargs; k++)
                if (s->e->refs[k] && s->e->args[k]->kind == CE_VAR) { Cand *c = ra_get(s->e->args[k]->var); if (c) c->bad = true; }
        ra_expr(s->target, wl);
        ra_expr(s->e, wl);
        ra_expr(s->msg, w);
        ra_stmts(s->body, s->nbody, wl);
        ra_stmts(s->els, s->nels, w);
        ra_stmts(s->step, s->nstep, wl);
    }
}
static int cmp_cand(const void *a, const void *b) {
    double x = ((const Cand *)a)->w, y = ((const Cand *)b)->w;
    return x < y ? 1 : x > y ? -1 : 0;
}
// Pick the registers, save the callee-saved ones this function will use.
static void alloc_regs(Func *f) {
    cands.len = 0;
    memset(&cand_of, 0, sizeof cand_of);
    for (int i = 0; i < f->nparams; i++) ra_cand(f->params[i]);
    // CS_LET first, so a variable declared inside a loop is known before its uses there
    ra_stmts(f->body, f->nbody, 1);
    // a second walk: uses that came before the declaration was seen (loops)
    for (int i = 0; i < cands.len; i++) cands.data[i].w = 0;
    ra_stmts(f->body, f->nbody, 1);
    qsort(cands.data, (size_t)cands.len, sizeof(Cand), cmp_cand);
    int ng = 0, nf = 0;
    for (int i = 0; i < cands.len; i++) {
        Cand *c = &cands.data[i];
        if (c->bad || c->w < 3) continue;
        bool fl = vc(c->v->type) != VC_INT;
        int *r = xalloc(sizeof(int));
        if (fl) { if (nf >= 8) continue; *r = 100 + 8 + nf++; }
        else { if (ng >= 5) continue; *r = var_gprs[ng++]; }
        pmap_put(&reg_of, c->v, r);
    }
    n_saved = ng;
    n_fregs = nf;
    for (int i = 0; i < ng; i++) { gpr_slot[i] = tmp(8, 8); x_store(mb(RBP, gpr_slot[i]), var_gprs[i], 8); }
    for (int i = 0; i < nf; i++) freg_home[i] = tmp(8, 8);
}
static bool var_reg(CVar *v, VL *out) {
    int *r = pmap_get(&reg_of, v);
    if (!r) return false;
    *out = *r >= 100 ? lxreg(*r - 100) : lreg(*r);
    return true;
}
static void restore_regs(void) {
    for (int i = 0; i < n_saved; i++) x_load(var_gprs[i], mb(RBP, gpr_slot[i]), 8, false);
}

// the classes of a function's incoming arguments, in order
typedef struct { int cls; CVar *v; int what; } InArg;     // what: 0 param, 1 sret, 2 self, 3 this
typedef VEC(InArg) InArgs;
enum { IN_PARAM, IN_SRET, IN_SELF, IN_THIS };

static InArgs in_args(Func *f, bool for_gen_resume) {
    InArgs r = { 0 };
    (void)for_gen_resume;
    if (ret_in_mem(f)) { InArg a = { VC_INT, NULL, IN_SRET }; vec_push(r, a); }
    if (f->is_lambda) { InArg a = { VC_INT, NULL, IN_SELF }; vec_push(r, a); }
    if (f->this_var) { InArg a = { VC_INT, f->this_var, IN_THIS }; vec_push(r, a); }
    for (int i = 0; i < f->nparams; i++) {
        CVar *p = f->params[i];
        int c = VC_INT;
        if (!p->is_ref && (vc(p->type) == VC_F64 || vc(p->type) == VC_F32)) c = vc(p->type);
        InArg a = { c, p, IN_PARAM };
        vec_push(r, a);
    }
    return r;
}

static int frame_patch;

static void prologue(int label) {
    bytes_align(CODE, 16);
    bind_label(label);
    x_push(RBP);
    x_mov_rr(RBP, RSP);
    // sub rsp, imm32 (patched when the frame size is known)
    put8(CODE, 0x48); put8(CODE, 0x81); put8(CODE, 0xEC);
    frame_patch = CODE->len;
    put32(CODE, 0);
}
static void finish_frame(void) {
    int size = frame_overflow ? 0x7ffffff0 : al(fmax + out_max, 16);
    if (size <= 4096) { memcpy(CODE->d + frame_patch, &size, 4); return; }
    // A big frame (it holds an array) is taken a page at a time, and every page is touched,
    // so that running out of stack is met at the guard page and stops the program the usual
    // way. The code is here, after the function; the prologue jumps to it and it jumps back.
    int at = frame_patch - 3, back = new_label(), top = new_label();
    int32_t rel = (int32_t)(CODE->len - (at + 5));
    CODE->d[at] = 0xE9;
    memcpy(CODE->d + at + 1, &rel, 4);
    CODE->d[at + 5] = 0x90;
    CODE->d[at + 6] = 0x90;
    bind_label_at(back, SEG_CODE, at + 7);
    x_lea(R11, mb(RSP, -size));
    bind_label(top);
    x_alu_ri(ALU_SUB, RSP, 4096);
    x_alu_mi(ALU_OR, mb(RSP, 0), 0);
    x_alu_rr(ALU_CMP, RSP, R11);
    x_jcc(CC_A, top);
    if (frame_overflow) x_ud2();        // (no stack is that big)
    x_mov_rr(RSP, R11);
    x_jmp(back);
}
static void begin_function(Func *f) {
    fn = f;
    fdepth = fmax = out_max = 0;
    frame_overflow = false;
    scope = NULL;
    ret_label = new_label();
    top_label = new_label();
    stubs.len = 0;
    memset(&reg_of, 0, sizeof reg_of);
    n_saved = n_fregs = 0;
}

// store the incoming arguments and give each its location
static void bind_args(Func *f, bool in_frame_vars) {
    InArgs ia = in_args(f, false);
    int ng = 0, nx = 0, ns = 0;
    for (int i = 0; i < ia.len; i++) {
        InArg *a = &ia.data[i];
        int slot;
        bool x = a->cls != VC_INT;
        VL rv;
        if (a->what == IN_PARAM && !a->v->is_ref && vc(a->v->type) != VC_AGG && (x ? nx < 8 : ng < 6) && var_reg(a->v, &rv)) {
            if (x) x_movf_rr(rv.reg, nx++);
            else x_mov_rr(rv.reg, gpr_args[ng++]);
            set_var(a->v, rv);
            continue;
        }
        if (x ? nx < 8 : ng < 6) {
            slot = tmp(8, 8);
            if (x) x_movf_mr(mb(RBP, slot), nx++, 0);
            else x_store(mb(RBP, slot), gpr_args[ng++], 8);
        } else slot = 16 + 8 * ns++;
        switch (a->what) {
        case IN_SRET: sret_slot = slot; break;
        case IN_SELF: self_slot = slot; break;
        case IN_THIS:
            if (f->owner->kind == TY_STRUCT) set_var(a->v, lind(slot, 0));
            else set_var(a->v, lframe(slot));
            break;
        default: {
            VL r;
            if (a->v->is_ref || vc(a->v->type) == VC_AGG) set_var(a->v, lind(slot, 0));
            else if (var_reg(a->v, &r)) { load_v(lframe(slot), a->v->type); store_v(r, a->v->type); set_var(a->v, r); }
            else set_var(a->v, lframe(slot));
            break;
        }
        }
    }
    (void)in_frame_vars;
}

static void epilogue(void) {
    bind_label(ret_label);
    if (fn && ret_in_mem(fn)) x_load(RAX, mb(RBP, sret_slot), 8, false);
    restore_regs();
    x_leave();
    x_ret();
    emit_stubs();
    finish_frame();
}

static void gen_collect(CStmt **ss, int n, VarVec *out) {
    for (int i = 0; i < n; i++) {
        CStmt *s = ss[i];
        if (s->kind == CS_LET && s->var->type && s->var->type->kind != TY_ERROR && s->var->type != t_void) vec_push(*out, s->var);
        if (s->kind == CS_EXPR && s->e->kind == CE_BLOCK && !s->e->a) gen_collect(s->e->stmts, s->e->nstmts, out);
        gen_collect(s->body, s->nbody, out);
        gen_collect(s->els, s->nels, out);
        gen_collect(s->step, s->nstep, out);
    }
}

// Generators: the function makes the saved state and hands back the stream; the
// body becomes a function that continues from where the last `yield` left off; and
// dropping an unfinished stream releases whatever was alive at that `yield`.
static void emit_generator(Func *f) {
    int resume = new_label(), drop = new_label();
    // the saved state: header, then `this`, the parameters, the locals
    int pos = CSN_GEN_HDR;
    int this_off = -1;
    Type *ot = f->this_var ? f->owner : NULL;
    if (ot) { TL *l = tl(ot); pos = al(pos, l->align); this_off = pos; pos += l->size; }
    int *poff = xalloc(sizeof(int) * (size_t)(f->nparams + 1));
    for (int i = 0; i < f->nparams; i++) { TL *l = tl(f->params[i]->type); pos = al(pos, l->align); poff[i] = pos; pos += l->size; }
    VarVec locals = { 0 };
    gen_collect(f->body, f->nbody, &locals);
    int *loff = xalloc(sizeof(int) * (size_t)(locals.len + 1));
    for (int i = 0; i < locals.len; i++) { TL *l = tl(locals.data[i]->type); pos = al(pos, l->align); loff[i] = pos; pos += l->size; }
    int fsize = al(pos, 8);

    // the function that makes the stream
    find_unique_locals(f);
    begin_function(f);
    prologue(func_label(f));
    bind_args(f, false);
    Args a = { 0 };
    arg_imm(&a, fsize);
    arg_lab(&a, resume);
    arg_lab(&a, drop);
    call_rt("csn_gen_new", &a, NULL);
    VL g = tmp8();
    x_store(mb(RBP, g.off), RAX, 8);
    if (ot) {
        VL src = var_loc(f->this_var);
        if (ot->kind == TY_STRUCT) {
            // works on its own copy of the struct
            copy_loc(lind(g.off, this_off), src, ot);
            retain_at(lind(g.off, this_off), ot);
        } else copy_loc(lind(g.off, this_off), src, ot);
    }
    for (int i = 0; i < f->nparams; i++) copy_loc(lind(g.off, poff[i]), var_loc(f->params[i]), f->params[i]->type);
    x_load(RAX, mb(RBP, g.off), 8, false);
    fn = NULL;
    epilogue();

    // the body
    begin_function(f);
    prologue(resume);
    gen_slot = lframe(tmp(8, 8));
    out_slot = lframe(tmp(8, 8));
    x_store(mb(RBP, gen_slot.off), RDI, 8);
    x_store(mb(RBP, out_slot.off), RSI, 8);
    push_sc(2);
    if (ot) { set_var(f->this_var, lind(gen_slot.off, this_off)); sc_add(lind(gen_slot.off, this_off), ot); }
    for (int i = 0; i < f->nparams; i++) { set_var(f->params[i], lind(gen_slot.off, poff[i])); sc_add(lind(gen_slot.off, poff[i]), f->params[i]->type); }
    for (int i = 0; i < locals.len; i++) set_var(locals.data[i], lind(gen_slot.off, loff[i]));
    VEC(RV) start_live = { 0 };
    for (int i = scope->vars.len - 1; i >= 0; i--) vec_push(start_live, scope->vars.data[i]);
    gen_nyields = 0;
    yields.len = 0;
    // int st = g->state; g->state = -2; then go to where it left off
    VL stv = tmp8();
    x_load(R11, mb(RBP, gen_slot.off), 8, false);
    x_load(RAX, mb(R11, CSN_GEN_STATE), 4, true);
    x_store(mb(RBP, stv.off), RAX, 8);
    x_mov_mi(mb(R11, CSN_GEN_STATE), -2, 4);
    int dispatch = new_label(), body = new_label();
    x_jmp(dispatch);
    bind_label(body);
    st_list(f->body, f->nbody);
    release_sc(scope);
    x_load(R11, mb(RBP, gen_slot.off), 8, false);
    x_mov_mi(mb(R11, CSN_GEN_STATE), -1, 4);
    x_mov_ri(RAX, 0);
    x_jmp(ret_label);
    bind_label(dispatch);
    x_load(RAX, mb(RBP, stv.off), 8, false);
    x_test_rr(RAX, RAX);
    x_jcc(CC_E, body);
    for (int k = 0; k < yields.len; k++) { x_alu_ri(ALU_CMP, RAX, k + 1); x_jcc(CC_E, yields.data[k].label); }
    x_load(R11, mb(RBP, gen_slot.off), 8, false);
    x_store(mb(R11, CSN_GEN_STATE), RAX, 4);
    x_mov_ri(RAX, 0);
    pop_sc(false);
    epilogue();

    // dropping an unfinished stream
    VEC(YieldPt) ys = { 0 };
    for (int k = 0; k < yields.len; k++) vec_push(ys, yields.data[k]);
    begin_function(f);
    fn = NULL;
    prologue(drop);
    VL g2 = lframe(tmp(8, 8));
    if (g2.off != gen_slot.off) fatal("internal error: native code generator: generator state slot");
    x_store(mb(RBP, g2.off), RDI, 8);
    int done = new_label();
    for (int k = 0; k <= ys.len; k++) {
        int next = new_label();
        x_load(R11, mb(RBP, g2.off), 8, false);
        x_load(RAX, mb(R11, CSN_GEN_STATE), 4, true);
        x_alu_ri(ALU_CMP, RAX, k);
        x_jcc(CC_NE, next);
        if (k == 0) for (int i = 0; i < start_live.len; i++) release_at(start_live.data[i].loc, start_live.data[i].t);
        else for (int i = 0; i < ys.data[k - 1].live.len; i++) release_at(ys.data[k - 1].live.data[i].loc, ys.data[k - 1].live.data[i].t);
        x_jmp(done);
        bind_label(next);
    }
    bind_label(done);
    epilogue();
}

typedef struct { int label; const char *name; } MapEnt;
static VEC(MapEnt) code_map;

static void emit_func(Func *f) {
    MapEnt me = { func_label(f), f->cname };
    vec_push(code_map, me);
    if (f->is_generator) { emit_generator(f); return; }
    find_unique_locals(f);
    begin_function(f);
    prologue(func_label(f));
    alloc_regs(f);
    bind_args(f, false);
    push_sc(2);
    if (f->is_lambda) {
        CloInfo *ci = clo_info(f);
        for (int i = 0; i < f->ncaptures; i++) {
            if (f->captures[i]->is_ref) {
                // the closure holds the variable's address
                VL p = tmp8();
                x_load(RAX, mb(RBP, self_slot), 8, false);
                x_load(RAX, mb(RAX, ci->off[i]), 8, false);
                x_store(mb(RBP, p.off), RAX, 8);
                set_var(f->captures[i], lind(p.off, 0));
            } else set_var(f->captures[i], lind(self_slot, ci->off[i]));
        }
        bool seen = false;
        for (int i = 0; i < lambdas_seen.len; i++) if (lambdas_seen.data[i] == f) seen = true;
        if (!seen) vec_push(lambdas_seen, f);
    }
    if (f->this_var && (f->owner->kind == TY_CLASS || f->owner->kind == TY_ENUM) && !f->is_ctor) sc_add(var_loc(f->this_var), f->owner);
    for (int i = 0; i < f->nparams; i++)
        if (!f->params[i]->is_ref) sc_add(var_loc(f->params[i]), f->params[i]->type);
    for (int i = 0; i < f->nparams; i++) {
        CVar *pv = f->params[i];
        if (pv->is_ref && pv->unique && pv->type->kind == TY_LIST) list_unique(var_loc(pv), pv->type);
    }
    if (req_tested(f)) {
        // the call that may fail the `requires` (CS_REQ_TAKE in the run-time header)
        from_slot = tmp8();
        x_fs(); x_load(RAX, mabs(-1, trace_tpoff() + CSN_TRACE_REQ), 4, true);
        x_store(mb(RBP, from_slot.off), RAX, 8);
        put_req(0);
    }
    bind_label(top_label);
    st_list(f->body, f->nbody);
    if (f->is_ctor || f->ret == t_void) release_sc(scope);
    else { x_mov_ri(RDI, -1); x_call(rt("csn_unreachable")); }
    pop_sc(false);
    epilogue();
}

// A function with the closure calling convention (self first) that calls `target`
// (mode 0, for a named function used as a value), or a struct method reached
// through an interface box (mode 1: the box comes first; the method gets a pointer
// to the struct inside it, and the box is released afterwards), or an enum method
// reached the same way (mode 3: the method gets its own count of the enum inside).
static int forwarder_at(int l, Func *target, int mode) {
    Func *saved = fn;
    begin_function(target);
    fn = NULL;
    prologue(l);
    InArgs ia = in_args(target, false);
    // incoming: [sret] self/box, then the target's arguments (without `this` in mode 1)
    InArgs in = { 0 };
    int k = 0;
    if (ret_in_mem(target)) vec_push(in, ia.data[k++]);
    InArg first = { VC_INT, NULL, IN_SELF };
    vec_push(in, first);
    bool boxed = mode == 1 || mode == 3;
    if (boxed) k++;    // the target's `this` is the box's content
    for (; k < ia.len; k++) vec_push(in, ia.data[k]);
    int ng = 0, nx = 0, ns = 0;
    int *slots = xalloc(sizeof(int) * (size_t)(in.len + 1));
    for (int i = 0; i < in.len; i++) {
        bool x = in.data[i].cls != VC_INT;
        if (x ? nx < 8 : ng < 6) {
            slots[i] = tmp(8, 8);
            if (x) x_movf_mr(mb(RBP, slots[i]), nx++, 0);
            else x_store(mb(RBP, slots[i]), gpr_args[ng++], 8);
        } else slots[i] = 16 + 8 * ns++;
    }
    Args out = { 0 };
    int box_slot = 0;
    for (int i = 0; i < in.len; i++) {
        Arg a = { in.data[i].cls, lframe(slots[i]), false, NULL };
        if (in.data[i].what == IN_SELF) {
            if (mode == 0) continue;
            box_slot = slots[i];
            VL p = tmp8();
            x_load(RAX, mb(RBP, slots[i]), 8, false);
            if (mode == 3) {
                Type *et = target->owner;
                x_load(RAX, mb(RAX, CSN_OBJ_HDR), L(et)->size, false);
                if (managed(et)) retain_rax();
            } else x_lea(RAX, mb(RAX, CSN_OBJ_HDR));
            x_store(mb(RBP, p.off), RAX, 8);
            a.src = p;
        }
        vec_push(out, a);
    }
    do_call(&out, func_label(target), (VL){ 0 });
    if (boxed) {
        Type *rt_ = target->ret;
        VL save = { 0 };
        int k2 = vc(rt_);
        if (k2 == VC_INT || k2 == VC_F64 || k2 == VC_F32) save = save_v(rt_);
        else if (k2 == VC_AGG) { save = tmp8(); x_store(mb(RBP, save.off), RAX, 8); }
        x_load(RAX, mb(RBP, box_slot), 8, false);
        release_rax(mode == 1 ? target->owner : t_error);     // the box: a counted object
        if (k2 == VC_INT || k2 == VC_F64 || k2 == VC_F32) load_v(save, rt_);
        else if (k2 == VC_AGG) x_load(RAX, mb(RBP, save.off), 8, false);
    }
    bind_label(ret_label);
    x_leave();
    x_ret();
    emit_stubs();
    finish_frame();
    fn = saved;
    return l;
}

static PMap box_thunks;
int box_thunk(Func *impl) {
    int *p = pmap_get(&box_thunks, impl);
    if (p) return *p;
    p = xalloc(sizeof(int));
    // generated now: we are between functions
    *p = forwarder_at(new_label(), impl, impl->owner->kind == TY_ENUM ? 3 : 1);
    pmap_put(&box_thunks, impl, p);
    return *p;
}

// ---------------------------------------------------------------- the program

static int emit_entry(void) {
    int l = new_label();
    begin_function(NULL);
    fn = NULL;
    prologue(l);
    xcall(func_label(init_func));
    if (main_func) {
        Args a = { 0 };
        if (main_func->nparams) {
            arg_lab(&a, td_label(t_string));
            call_rt("csn_args", &a, NULL);
            VL t = tmp8();
            x_store(mb(RBP, t.off), RAX, 8);
            a.len = 0;
            arg_word(&a, t);
        }
        do_call(&a, func_label(main_func), (VL){ 0 });
        if (main_func->ret == t_void) x_mov_ri(RAX, 0);
    } else x_mov_ri(RAX, 0);
    bind_label(ret_label);
    x_leave();
    x_ret();
    emit_stubs();
    finish_frame();
    return l;
}

static void check_foreign(void) {
    for (int i = 0; i < modules.len; i++) {
        Module *m = modules.data[i];
        for (int k = 0; k < m->nimports; k++)
            if (m->imports[k].foreign) {
                error_at(m->imports[k].loc, "foreign code needs `--backend c`: the native code generator cannot link it");
            }
    }
    for (int i = 0; i < all_funcs.len; i++) {
        Func *f = all_funcs.data[i];
        if (f->decl && f->decl->foreign && f->state == 2)
            error_at(f->decl->loc, "foreign code needs `--backend c`: the native code generator cannot link it");
    }
    if (error_count) exit(1);
}

void x64_build(const char *out) {
    check_foreign();
    for (int i = 0; i < all_funcs.len; i++) {
        Func *f = all_funcs.data[i];
        if (f->state != 2) continue;
        if (f->decl && f->decl->foreign) continue;
        if (f->decl && f->decl->is_test && !opt_tests) continue;      // tests are checked, but not part of the program
        emit_func(f);
    }
    emit_func(init_func);
    int entry = emit_entry();
    for (int i = 0; i < pending.len; i++) {
        Pending *pd = &pending.data[i];
        if (pd->kind == 2) rec_drop_thunk_at(pd->label, pd->rec);
        else forwarder_at(pd->label, pd->f, pd->kind);
    }
    // per-type tables (they can bring in more code: interface boxes)
    emit_type_tables();

    // the location table used by stops
    Bytes *ro = &segs[SEG_RO];
    // (with each place go its line of source and the marker under it: the program has them to show when it stops)
    int *names = xalloc(sizeof(int) * (size_t)(locs.len + 1) * 4);
    for (int i = 0; i < locs.len; i++) {
        const char *p = src_path(locs.data[i].file);
        const char *text = "", *mark = "", *in = locs.data[i].fn;
        Loc at = { locs.data[i].file, locs.data[i].line, locs.data[i].col };
        source_excerpt(at, &text, &mark);
        names[4 * i] = cstr_label(p, (int)strlen(p));
        names[4 * i + 1] = cstr_label(text, (int)strlen(text));
        names[4 * i + 2] = cstr_label(mark, (int)strlen(mark));
        names[4 * i + 3] = cstr_label(in, (int)strlen(in));
    }
    bytes_align(ro, 16);
    int loctab = new_label();
    bind_label_at(loctab, SEG_RO, ro->len);
    for (int i = 0; i < locs.len; i++) {
        put_addr(SEG_RO, names[4 * i]);
        put32(ro, (uint32_t)locs.data[i].line);
        put32(ro, (uint32_t)locs.data[i].col);
        for (int k = 1; k < 4; k++) put_addr(SEG_RO, names[4 * i + k]);
    }
    for (int i = 0; i < 5; i++) put64(ro, 0);

    // lay out the new segments above the image
    if (!segs[SEG_DATA].len) put64(&segs[SEG_DATA], 0);
    uint64_t base = (rt_image_end() + 0x1fffff) & ~(uint64_t)0x1fffff;
    base += 0x200000;
    seg_base[SEG_CODE] = base;
    seg_base[SEG_RO] = (base + (uint64_t)segs[SEG_CODE].len + 0xfff) & ~(uint64_t)0xfff;
    seg_base[SEG_DATA] = (seg_base[SEG_RO] + (uint64_t)segs[SEG_RO].len + 0xfff) & ~(uint64_t)0xfff;
    seg_base[SEG_ABS] = 0;
    if (seg_base[SEG_DATA] + (uint64_t)segs[SEG_DATA].len > 0x7fff0000ull) fatal("the program is too big for the native code generator");
    apply_fixups();
    write_executable(out, label_addr(entry), label_addr(loctab), (opt_trace ? CSN_F_TRACE : 0) | (program_uses_threads ? CSN_F_THREADS : 0));
    // CSAFE_NATIVE_MAP=path: where each function went, for reading the machine code
    const char *mp = getenv("CSAFE_NATIVE_MAP");
    if (mp) {
        FILE *f = fopen(mp, "w");
        if (f) {
            fprintf(f, "%llx code %llx ro %llx data\n", (unsigned long long)seg_base[SEG_CODE], (unsigned long long)seg_base[SEG_RO], (unsigned long long)seg_base[SEG_DATA]);
            for (int i = 0; i < code_map.len; i++) fprintf(f, "%llx %s\n", (unsigned long long)label_addr(code_map.data[i].label), code_map.data[i].name);
            fclose(f);
        }
    }
    (void)func_lab_map_dummy;
}
