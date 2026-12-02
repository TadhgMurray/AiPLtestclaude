// Checks asm/x64.inc against the C headers it mirrors (x64.h, x64_gen.h, x64_abi.h
// and <elf.h>). Every `%define NAME value` line of the file must have an entry in the
// table below and the value must be the one the C compiler computes; every table
// entry must be defined. Exit status 0 if all agree, 1 (with messages) if not.
//     cc -std=gnu11 -Isrc -o build/check_x64_inc asm/check_x64_inc.c
//     build/check_x64_inc asm/x64.inc
#include "x64_gen.h"
#include <elf.h>
#include <stddef.h>
#include <stdio.h>

typedef struct { const char *name; long long value; } Entry;

#define K(n) { #n, (long long)(n) }                          // a constant under its own name
#define KR(n, v) { n, (long long)(v) }                       // a constant under another name
#define S(T) { #T "_size", (long long)sizeof(T) }            // size of a structure
#define F(T, f) { #T "." #f, (long long)offsetof(T, f) }     // offset of a field
#define SZ(n, T) { n "_size", (long long)sizeof(T) }
#define FD(n, T, f) { n "." #f, (long long)offsetof(T, f) }

static const Entry table[] = {
    K(SEG_CODE), K(SEG_RO), K(SEG_DATA), K(SEG_ABS), K(NSEG),
    S(Bytes), F(Bytes, d), F(Bytes, len), F(Bytes, cap),
    K(FX_REL32), K(FX_ABS32), K(FX_ABS64),
    KR("REG_RAX", RAX), KR("REG_RCX", RCX), KR("REG_RDX", RDX), KR("REG_RBX", RBX),
    KR("REG_RSP", RSP), KR("REG_RBP", RBP), KR("REG_RSI", RSI), KR("REG_RDI", RDI),
    KR("REG_R8", R8), KR("REG_R9", R9), KR("REG_R10", R10), KR("REG_R11", R11),
    KR("REG_R12", R12), KR("REG_R13", R13), KR("REG_R14", R14), KR("REG_R15", R15),
    K(CC_O), K(CC_NO), K(CC_B), K(CC_AE), K(CC_E), K(CC_NE), K(CC_BE), K(CC_A),
    K(CC_S), K(CC_NS), K(CC_P), K(CC_NP), K(CC_L), K(CC_GE), K(CC_LE), K(CC_G),
    S(Mem), F(Mem, base), F(Mem, index), F(Mem, scale), F(Mem, disp), F(Mem, label),
    K(ALU_ADD), K(ALU_OR), K(ALU_AND), K(ALU_SUB), K(ALU_XOR), K(ALU_CMP),
    S(PMap), F(PMap, keys), F(PMap, vals), F(PMap, len), F(PMap, cap),
    K(VC_VOID), K(VC_INT), K(VC_F64), K(VC_F32), K(VC_AGG),
    S(TL), F(TL, t), F(TL, size), F(TL, align), F(TL, vc), F(TL, sign), F(TL, nf), F(TL, foff),
    F(TL, ncase), F(TL, cnf), F(TL, coff), F(TL, objsize), F(TL, voff), F(TL, td), F(TL, cls),
    F(TL, consts),
    K(CSN_BOOL), K(CSN_I8), K(CSN_I16), K(CSN_I32), K(CSN_I64), K(CSN_U8), K(CSN_U16), K(CSN_U32),
    K(CSN_U64), K(CSN_F64), K(CSN_F32), K(CSN_CHAR), K(CSN_STR), K(CSN_LIST), K(CSN_MAP), K(CSN_SET),
    K(CSN_FUNC), K(CSN_STREAM), K(CSN_RANGE), K(CSN_TUPLE), K(CSN_STRUCT), K(CSN_OPTP), K(CSN_OPTV),
    K(CSN_CLASS), K(CSN_IFACE), K(CSN_ENUM), K(CSN_BENUM), K(CSN_RECORD), K(CSN_MUTEX), K(CSN_ATOMIC),
    K(CSN_WEAK),
    K(CSN_T_SIZE), K(CSN_T_RETAIN), K(CSN_T_RELEASE), K(CSN_T_EQ), K(CSN_T_HASH), K(CSN_T_SHOW),
    K(CSN_T_CMP), K(CSN_T_KIND), K(CSN_T_ELEM), K(CSN_T_VAL), K(CSN_T_NAME), K(CSN_T_NFIELDS),
    K(CSN_T_FIELDS), K(CSN_T_NCASES), K(CSN_T_CASES), K(CSN_T_CMPFN), K(CSN_T_CLS), K(CSN_T_VOFF),
    K(CSN_T_OBJSIZE), K(CSN_T_WORDS), K(CSN_P_ENTRY), K(CSN_P_LOCS), K(CSN_P_WORDS), K(CSN_OBJ_HDR),
    K(CSN_MUTEX_VAL), K(CSN_CLO_HDR), K(CSN_GEN_HDR), K(CSN_GEN_STATE), K(CSN_BENUM_TAG),
    K(CSN_BENUM_DATA), K(CSN_BUF_SIZE),
    SZ("Elf64_Ehdr", Elf64_Ehdr), FD("Elf64_Ehdr", Elf64_Ehdr, e_ident), FD("Elf64_Ehdr", Elf64_Ehdr, e_type),
    FD("Elf64_Ehdr", Elf64_Ehdr, e_machine), FD("Elf64_Ehdr", Elf64_Ehdr, e_phoff),
    FD("Elf64_Ehdr", Elf64_Ehdr, e_shoff), FD("Elf64_Ehdr", Elf64_Ehdr, e_phnum),
    FD("Elf64_Ehdr", Elf64_Ehdr, e_shnum),
    SZ("Elf64_Shdr", Elf64_Shdr), FD("Elf64_Shdr", Elf64_Shdr, sh_type), FD("Elf64_Shdr", Elf64_Shdr, sh_offset),
    FD("Elf64_Shdr", Elf64_Shdr, sh_size), FD("Elf64_Shdr", Elf64_Shdr, sh_link),
    SZ("Elf64_Phdr", Elf64_Phdr), FD("Elf64_Phdr", Elf64_Phdr, p_type), FD("Elf64_Phdr", Elf64_Phdr, p_flags),
    FD("Elf64_Phdr", Elf64_Phdr, p_offset), FD("Elf64_Phdr", Elf64_Phdr, p_vaddr),
    FD("Elf64_Phdr", Elf64_Phdr, p_paddr), FD("Elf64_Phdr", Elf64_Phdr, p_filesz),
    FD("Elf64_Phdr", Elf64_Phdr, p_memsz), FD("Elf64_Phdr", Elf64_Phdr, p_align),
    SZ("Elf64_Sym", Elf64_Sym), FD("Elf64_Sym", Elf64_Sym, st_name), FD("Elf64_Sym", Elf64_Sym, st_value),
    { "ELFMAG_WORD", 0 },     // filled in main: ELFMAG as a little-endian dword
    K(EI_CLASS), K(ELFCLASS64), K(EM_X86_64), K(ET_EXEC), K(SHT_SYMTAB),
    K(PT_NULL), K(PT_LOAD), K(PT_NOTE), K(PT_GNU_EH_FRAME), K(PT_GNU_PROPERTY),
    K(PF_X), K(PF_W), K(PF_R),
};
#define NTABLE ((int)(sizeof table / sizeof table[0]))

int main(int argc, char **argv) {
    const char *path = argc > 1 ? argv[1] : "asm/x64.inc";
    FILE *f = fopen(path, "r");
    if (!f) { fprintf(stderr, "check_x64_inc: cannot read %s\n", path); return 1; }
    long long magic = 0;
    memcpy(&magic, ELFMAG, 4);
    int bad = 0, seen[sizeof table / sizeof table[0]] = { 0 };
    char line[512];
    for (int ln = 1; fgets(line, sizeof line, f); ln++) {
        char name[128];
        char valtext[64];
        if (strncmp(line, "%define ", 8) != 0) continue;
        if (sscanf(line + 8, "%127s %63s", name, valtext) != 2) {
            fprintf(stderr, "%s:%d: cannot read this definition\n", path, ln); bad++; continue;
        }
        char *end;
        long long v = strtoll(valtext, &end, 0);
        if (*end) { fprintf(stderr, "%s:%d: %s: `%s` is not a number\n", path, ln, name, valtext); bad++; continue; }
        int i;
        for (i = 0; i < NTABLE; i++) if (strcmp(table[i].name, name) == 0) break;
        if (i == NTABLE) { fprintf(stderr, "%s:%d: %s is not checked by check_x64_inc.c\n", path, ln, name); bad++; continue; }
        if (seen[i]++) { fprintf(stderr, "%s:%d: %s is defined twice\n", path, ln, name); bad++; continue; }
        long long want = strcmp(name, "ELFMAG_WORD") == 0 ? magic : table[i].value;
        if (v != want) {
            fprintf(stderr, "%s:%d: %s is %lld in x64.inc but %lld in the C headers\n", path, ln, name, v, want);
            bad++;
        }
    }
    fclose(f);
    for (int i = 0; i < NTABLE; i++)
        if (!seen[i]) { fprintf(stderr, "%s: %s is not defined\n", path, table[i].name); bad++; }
    if (bad) { fprintf(stderr, "check_x64_inc: %d problem(s): asm/x64.inc does not match the C headers\n", bad); return 1; }
    printf("asm/x64.inc matches the C headers (%d definitions)\n", NTABLE);
    return 0;
}
