; x64.inc: structure layouts and constants of the native code generator, for
; x64_enc.asm, x64_elf.asm and x64_types.asm. They mirror src/x64.h, src/x64_gen.h,
; src/x64_abi.h and the system header <elf.h>; the comment on each group says which.
; Everything from util.h, ast.h and core.h is in layouts.inc, not here.
;
; Every line is `%define NAME <number>` (decimal or 0x hex), nothing else: that is what
; asm/check_x64_inc.c reads. Run it after any change:
;     cc -std=gnu11 -Isrc -o build/check_x64_inc asm/check_x64_inc.c
;     build/check_x64_inc asm/x64.inc
; It fails (exit status 1, with a message) if a value here differs from the C headers,
; or if a name defined here is not covered by its table.
;
; Register numbers are named REG_RAX .. REG_R15 (not RAX): NASM's own register names are
; case-insensitive, so a plain RAX would be confusing.

; ---- src/x64.h: enum { SEG_CODE, SEG_RO, SEG_DATA, SEG_ABS, NSEG }
%define SEG_CODE 0
%define SEG_RO 1
%define SEG_DATA 2
%define SEG_ABS 3
%define NSEG 4

; ---- src/x64.h: typedef struct { uint8_t *d; int len, cap; } Bytes
%define Bytes_size 16
%define Bytes.d 0
%define Bytes.len 8
%define Bytes.cap 12

; ---- src/x64.h: enum { FX_REL32, FX_ABS32, FX_ABS64 }
%define FX_REL32 0
%define FX_ABS32 1
%define FX_ABS64 2

; ---- src/x64.h: enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8 .. R15 }
%define REG_RAX 0
%define REG_RCX 1
%define REG_RDX 2
%define REG_RBX 3
%define REG_RSP 4
%define REG_RBP 5
%define REG_RSI 6
%define REG_RDI 7
%define REG_R8 8
%define REG_R9 9
%define REG_R10 10
%define REG_R11 11
%define REG_R12 12
%define REG_R13 13
%define REG_R14 14
%define REG_R15 15

; ---- src/x64.h: enum { CC_O, CC_NO, CC_B, ... CC_G }
%define CC_O 0
%define CC_NO 1
%define CC_B 2
%define CC_AE 3
%define CC_E 4
%define CC_NE 5
%define CC_BE 6
%define CC_A 7
%define CC_S 8
%define CC_NS 9
%define CC_P 10
%define CC_NP 11
%define CC_L 12
%define CC_GE 13
%define CC_LE 14
%define CC_G 15

; ---- src/x64.h: typedef struct { int base, index, scale; int32_t disp; int label; } Mem
; (20 bytes: passed to and returned from functions in memory, not in registers)
%define Mem_size 20
%define Mem.base 0
%define Mem.index 4
%define Mem.scale 8
%define Mem.disp 12
%define Mem.label 16

; ---- src/x64.h: enum { ALU_ADD = 0, ALU_OR = 1, ALU_AND = 4, ALU_SUB = 5, ALU_XOR = 6, ALU_CMP = 7 }
%define ALU_ADD 0
%define ALU_OR 1
%define ALU_AND 4
%define ALU_SUB 5
%define ALU_XOR 6
%define ALU_CMP 7

; ---- src/x64_gen.h: typedef struct { const void **keys; void **vals; int len, cap; } PMap
%define PMap_size 24
%define PMap.keys 0
%define PMap.vals 8
%define PMap.len 16
%define PMap.cap 20

; ---- src/x64_gen.h: enum { VC_VOID, VC_INT, VC_F64, VC_F32, VC_AGG }
%define VC_VOID 0
%define VC_INT 1
%define VC_F64 2
%define VC_F32 3
%define VC_AGG 4

; ---- src/x64_gen.h: typedef struct TL { ... } TL
%define TL_size 88
%define TL.t 0
%define TL.size 8
%define TL.align 12
%define TL.vc 16
%define TL.sign 20
%define TL.nf 24
%define TL.foff 32
%define TL.ncase 40
%define TL.cnf 48
%define TL.coff 56
%define TL.objsize 64
%define TL.voff 68
%define TL.td 72
%define TL.cls 76
%define TL.consts 80

; ---- src/x64_abi.h: enum of csn_type.kind
%define CSN_BOOL 1
%define CSN_I8 2
%define CSN_I16 3
%define CSN_I32 4
%define CSN_I64 5
%define CSN_U8 6
%define CSN_U16 7
%define CSN_U32 8
%define CSN_U64 9
%define CSN_F64 10
%define CSN_F32 11
%define CSN_CHAR 12
%define CSN_STR 13
%define CSN_LIST 14
%define CSN_MAP 15
%define CSN_SET 16
%define CSN_FUNC 17
%define CSN_STREAM 18
%define CSN_RANGE 19
%define CSN_TUPLE 20
%define CSN_STRUCT 21
%define CSN_OPTP 22
%define CSN_OPTV 23
%define CSN_CLASS 24
%define CSN_IFACE 25
%define CSN_ENUM 26
%define CSN_BENUM 27
%define CSN_RECORD 28
%define CSN_MUTEX 29
%define CSN_ATOMIC 30
%define CSN_WEAK 31

; ---- src/x64_abi.h: csn_type word offsets, the program header, object layouts
%define CSN_T_SIZE 0
%define CSN_T_RETAIN 8
%define CSN_T_RELEASE 16
%define CSN_T_EQ 24
%define CSN_T_HASH 32
%define CSN_T_SHOW 40
%define CSN_T_CMP 48
%define CSN_T_KIND 56
%define CSN_T_ELEM 64
%define CSN_T_VAL 72
%define CSN_T_NAME 80
%define CSN_T_NFIELDS 88
%define CSN_T_FIELDS 96
%define CSN_T_NCASES 104
%define CSN_T_CASES 112
%define CSN_T_CMPFN 120
%define CSN_T_CLS 128
%define CSN_T_VOFF 136
%define CSN_T_OBJSIZE 144
%define CSN_T_WORDS 19
%define CSN_P_ENTRY 0
%define CSN_P_LOCS 8
%define CSN_P_WORDS 2
%define CSN_OBJ_HDR 24
%define CSN_MUTEX_VAL 16
%define CSN_CLO_HDR 32
%define CSN_GEN_HDR 40
%define CSN_GEN_STATE 32
%define CSN_BENUM_TAG 8
%define CSN_BENUM_DATA 16
%define CSN_BUF_SIZE 128

; ---- <elf.h>: the 64-bit ELF structures x64_elf.asm reads and writes
%define Elf64_Ehdr_size 64
%define Elf64_Ehdr.e_ident 0
%define Elf64_Ehdr.e_type 16
%define Elf64_Ehdr.e_machine 18
%define Elf64_Ehdr.e_phoff 32
%define Elf64_Ehdr.e_shoff 40
%define Elf64_Ehdr.e_phnum 56
%define Elf64_Ehdr.e_shnum 60
%define Elf64_Shdr_size 64
%define Elf64_Shdr.sh_type 4
%define Elf64_Shdr.sh_offset 24
%define Elf64_Shdr.sh_size 32
%define Elf64_Shdr.sh_link 40
%define Elf64_Phdr_size 56
%define Elf64_Phdr.p_type 0
%define Elf64_Phdr.p_flags 4
%define Elf64_Phdr.p_offset 8
%define Elf64_Phdr.p_vaddr 16
%define Elf64_Phdr.p_paddr 24
%define Elf64_Phdr.p_filesz 32
%define Elf64_Phdr.p_memsz 40
%define Elf64_Phdr.p_align 48
%define Elf64_Sym_size 24
%define Elf64_Sym.st_name 0
%define Elf64_Sym.st_value 8

; ---- <elf.h>: constants
%define ELFMAG_WORD 0x464c457f    ; ELFMAG ("\177ELF") read as a little-endian dword
%define EI_CLASS 4
%define ELFCLASS64 2
%define EM_X86_64 62
%define ET_EXEC 2
%define SHT_SYMTAB 2
%define PT_NULL 0
%define PT_LOAD 1
%define PT_NOTE 4
%define PT_GNU_EH_FRAME 0x6474e550
%define PT_GNU_PROPERTY 0x6474e553
%define PF_X 1
%define PF_W 2
%define PF_R 4
