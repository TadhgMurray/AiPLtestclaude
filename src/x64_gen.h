// The native code generator: declarations shared by x64_types.c and x64_gen.c.
#ifndef CSAFE_X64_GEN_H
#define CSAFE_X64_GEN_H
#include "x64.h"

typedef struct { const void **keys; void **vals; int len, cap; } PMap;
void *pmap_get(PMap *m, const void *k);
void pmap_put(PMap *m, const void *k, void *v);

// value classes: where a value of the type travels
enum { VC_VOID, VC_INT, VC_F64, VC_F32, VC_AGG };

typedef struct TL {
    Type *t;
    int size, align, vc;
    bool sign;                // whole number held sign-extended
    int nf; int *foff;        // tuple, struct: field offsets; class: offsets in the object
    int ncase; int *cnf; int **coff;   // boxed enum: field offsets of each case (in the block)
    int objsize;              // class, boxed enum: size of the block
    int voff;                 // optional held by value: offset of the value
    int td;                   // csn_type label
    int cls;                  // cs_class label: a class, or a struct's interface box
    int *consts;              // boxed enum: constant blocks for cases without data
} TL;

TL *tl(Type *t);
bool is_agg(Type *t);
bool managed(Type *t);
bool has_cmp(Type *t);
int td_label(Type *t);
int cls_label(Type *t);
int strlit_label(const char *s, int len);
int cstr_label(const char *s, int len);
int const_label(uint64_t bits, int size);
void put_addr(int seg, int label);
int record_td(int n, int *off, Type **ft);
void rec_drop_thunk_at(int label, int rec);
int enum_const_label(Type *t, int idx);
int rt(const char *name);
void emit_type_tables(void);

// x64_gen.c
int func_label(Func *f);
int box_thunk(Func *impl);
#endif
