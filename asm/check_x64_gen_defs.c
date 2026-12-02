// Checks asm/x64_gen_defs.inc against the headers it mirrors (src/x64.h,
// src/x64_gen.h, src/x64_abi.h): every `%define NAME VALUE` in the file must name a
// constant listed below and have its value, and every constant below must be in
// the file. Exits 1 with a message for each disagreement.
//     cc -std=gnu11 -Isrc -o build/check_x64_gen_defs asm/check_x64_gen_defs.c
//     build/check_x64_gen_defs asm/x64_gen_defs.inc
#include "x64_gen.h"
#include <stddef.h>

static const struct { const char *name; long value; } want[] = {
#define C(n) { #n, (long)(n) },
#define F(s, f) { #s "." #f, (long)offsetof(s, f) },
#define Z(s) { #s "_size", (long)sizeof(s) },
    C(SEG_CODE) C(SEG_RO) C(SEG_DATA) C(SEG_ABS) C(NSEG)
    F(Bytes, d) F(Bytes, len) F(Bytes, cap) Z(Bytes)
    F(Mem, base) F(Mem, index) F(Mem, scale) F(Mem, disp) F(Mem, label) Z(Mem)
    { "G_RAX", RAX }, { "G_RCX", RCX }, { "G_RDX", RDX }, { "G_RBX", RBX },
    { "G_RSP", RSP }, { "G_RBP", RBP }, { "G_RSI", RSI }, { "G_RDI", RDI },
    { "G_R8", R8 }, { "G_R9", R9 }, { "G_R10", R10 }, { "G_R11", R11 },
    { "G_R12", R12 }, { "G_R13", R13 }, { "G_R14", R14 }, { "G_R15", R15 },
    C(CC_O) C(CC_NO) C(CC_B) C(CC_AE) C(CC_E) C(CC_NE) C(CC_BE) C(CC_A)
    C(CC_S) C(CC_NS) C(CC_P) C(CC_NP) C(CC_L) C(CC_GE) C(CC_LE) C(CC_G)
    C(ALU_ADD) C(ALU_OR) C(ALU_AND) C(ALU_SUB) C(ALU_XOR) C(ALU_CMP)
    F(PMap, keys) F(PMap, vals) F(PMap, len) F(PMap, cap) Z(PMap)
    C(VC_VOID) C(VC_INT) C(VC_F64) C(VC_F32) C(VC_AGG)
    F(TL, t) F(TL, size) F(TL, align) F(TL, vc) F(TL, sign) F(TL, nf) F(TL, foff)
    F(TL, ncase) F(TL, cnf) F(TL, coff) F(TL, objsize) F(TL, voff) F(TL, td) F(TL, cls)
    F(TL, consts) Z(TL)
    C(CSN_OBJ_HDR) C(CSN_MUTEX_VAL) C(CSN_CLO_HDR) C(CSN_GEN_HDR) C(CSN_GEN_STATE)
    C(CSN_BENUM_TAG) C(CSN_BUF_SIZE)
};
enum { NWANT = sizeof want / sizeof want[0] };

int main(int argc, char **argv) {
    const char *path = argc > 1 ? argv[1] : "asm/x64_gen_defs.inc";
    FILE *f = fopen(path, "r");
    if (!f) { fprintf(stderr, "check_x64_gen_defs: cannot open %s\n", path); return 1; }
    bool seen[NWANT] = { 0 };
    int bad = 0, lineno = 0;
    char line[512];
    while (fgets(line, sizeof line, f)) {
        lineno++;
        char name[256];
        long value;
        if (strncmp(line, "%define", 7) != 0) continue;
        if (sscanf(line + 7, "%255s %ld", name, &value) != 2) {
            fprintf(stderr, "%s:%d: not of the form `%%define NAME VALUE`\n", path, lineno);
            bad++;
            continue;
        }
        int k = 0;
        while (k < NWANT && strcmp(want[k].name, name) != 0) k++;
        if (k == NWANT) { fprintf(stderr, "%s:%d: %s is not a constant the checker knows\n", path, lineno, name); bad++; continue; }
        seen[k] = true;
        if (want[k].value != value) {
            fprintf(stderr, "%s:%d: %s is %ld in the file but %ld in the headers\n", path, lineno, name, value, want[k].value);
            bad++;
        }
    }
    fclose(f);
    for (int k = 0; k < NWANT; k++)
        if (!seen[k]) { fprintf(stderr, "%s: %s (%ld) is missing\n", path, want[k].name, want[k].value); bad++; }
    if (bad) { fprintf(stderr, "check_x64_gen_defs: %d disagreement(s)\n", bad); return 1; }
    printf("%s matches the headers (%d constants)\n", path, (int)NWANT);
    return 0;
}
