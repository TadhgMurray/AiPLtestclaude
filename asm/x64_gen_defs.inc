; Layouts and constants from the native code generator's headers (src/x64.h,
; src/x64_gen.h, src/x64_abi.h) that asm/x64_gen.asm needs. They are not in
; layouts.inc; asm/check_x64_gen_defs.c checks every line of this file against the
; headers:
;     cc -std=gnu11 -Isrc -o build/check_x64_gen_defs asm/check_x64_gen_defs.c
;     build/check_x64_gen_defs asm/x64_gen_defs.inc
; Every %define here has the form `%define NAME VALUE` (the checker reads them).

; ---- x64.h: enum { SEG_CODE, SEG_RO, SEG_DATA, SEG_ABS, NSEG }
%define SEG_CODE 0
%define SEG_RO 1
%define SEG_DATA 2
%define SEG_ABS 3
%define NSEG 4

; ---- x64.h: typedef struct { uint8_t *d; int len, cap; } Bytes;
%define Bytes.d 0
%define Bytes.len 8
%define Bytes.cap 12
%define Bytes_size 16

; ---- x64.h: typedef struct { int base, index, scale; int32_t disp; int label; } Mem;
%define Mem.base 0
%define Mem.index 4
%define Mem.scale 8
%define Mem.disp 12
%define Mem.label 16
%define Mem_size 20

; ---- x64.h: enum { RAX, RCX, ... R15 } (the registers of the generated code; G_ so
; that they cannot be mistaken for this file's own registers)
%define G_RAX 0
%define G_RCX 1
%define G_RDX 2
%define G_RBX 3
%define G_RSP 4
%define G_RBP 5
%define G_RSI 6
%define G_RDI 7
%define G_R8 8
%define G_R9 9
%define G_R10 10
%define G_R11 11
%define G_R12 12
%define G_R13 13
%define G_R14 14
%define G_R15 15

; ---- x64.h: enum { CC_O, CC_NO, ... CC_G } (condition codes)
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

; ---- x64.h: enum { ALU_ADD = 0, ALU_OR = 1, ALU_AND = 4, ALU_SUB = 5, ALU_XOR = 6, ALU_CMP = 7 }
%define ALU_ADD 0
%define ALU_OR 1
%define ALU_AND 4
%define ALU_SUB 5
%define ALU_XOR 6
%define ALU_CMP 7

; ---- x64_gen.h: typedef struct { const void **keys; void **vals; int len, cap; } PMap;
%define PMap.keys 0
%define PMap.vals 8
%define PMap.len 16
%define PMap.cap 20
%define PMap_size 24

; ---- x64_gen.h: enum { VC_VOID, VC_INT, VC_F64, VC_F32, VC_AGG } (value classes)
%define VC_VOID 0
%define VC_INT 1
%define VC_F64 2
%define VC_F32 3
%define VC_AGG 4

; ---- x64_gen.h: typedef struct TL { ... } TL; (the layout of a type)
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
%define TL_size 88

; ---- x64_abi.h: object layouts the generated code relies on
%define CSN_OBJ_HDR 24
%define CSN_MUTEX_VAL 16
%define CSN_CLO_HDR 32
%define CSN_GEN_HDR 40
%define CSN_GEN_STATE 32
%define CSN_BENUM_TAG 8
%define CSN_BUF_SIZE 128
