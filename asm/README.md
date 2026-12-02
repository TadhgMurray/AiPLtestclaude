# The compiler in assembly

The specification asks for the compiler to be written twice: once in C (`src/`), and
once by hand in x86-64 assembly (this directory). Both must give byte-for-byte the same
output for the same input.

The assembly version is built up one part at a time. Each file `asm/NAME.asm` replaces
`src/NAME.c` as a whole: it defines the same global functions and variables, with the
same behaviour, following the System V calling convention so that the parts still in C
and the parts in assembly work together. `make asm` builds `build/csafe-asm` from every
assembly part that exists, plus the C version of the parts that do not exist yet.
`make compare` (or `tests/compare_compilers.sh`) then runs both compilers over every
program in `tests/` and `bench/` and compares messages, exit status, proof reports and
generated C.

Rules for the assembly sources:

- NASM syntax, 64-bit, position-dependent (`-no-pie` link). Written by hand: no compiler
  output pasted in. The C library may be called (`malloc`, `snprintf`, `fopen`, ...).
- One `.asm` file per C file, same name.
- Structure layouts and enumeration values come from `layouts.inc` (`Token.kind`,
  `Token_size`, `K_AS`, `E_CALL`, ...). That file is constants only; it is produced from
  the C headers by `make asm-layouts`, and `make asm-check` fails if it is out of date.
  Macros and other shared helpers written for the assembly go in `macros.inc`.
- Every function has a comment giving its C signature and what its registers hold.
- Local helper functions and data stay local to the file (no `global`).

Progress is listed in the top-level README.
