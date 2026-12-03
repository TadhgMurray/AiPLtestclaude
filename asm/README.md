# The compiler in assembly

**Frozen.** This compiler is no longer kept up with the C one in `src/`. Their last
common point is commit `130f0fe`: everything below describes that commit, where the two
gave byte-for-byte the same output. Later changes to the language, the messages and the
run-time library were made in `src/` and `runtime/` only
([docs/STATUS.md](../docs/STATUS.md) lists them), so at later commits `make compare`,
`make fuzz` and `make asm-check` report differences, and programs this compiler builds
with `--backend native` are laid out for the run-time library as it was then. To build
and use it, check out `130f0fe`.

The compiler was written twice: once in C (`src/`), and once by hand in x86-64 assembly
(this directory). Both gave byte-for-byte the same output for the same input.

The assembly version was built up one part at a time. Each file `asm/NAME.asm` replaces
`src/NAME.c` as a whole: it defines the same global functions and variables, with the
same behaviour, following the System V calling convention, so that a part in assembly and
a part in C can be linked together and tested at every step. `make asm` builds
`build/csafe-asm` from the assembly parts (and would take the C version of any part that
had no assembly file).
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

## Parts

| Part | What it is | Lines of C | Lines of assembly |
|---|---|---|---|
| `util` | Messages, memory, text buffers, reading files | 569 | 2,598 |
| `lexer` | Source text to tokens | 348 | 1,456 |
| `parser` | Tokens to the syntax tree | 2,276 | 7,085 |
| `types` | The type table | 254 | 1,174 |
| `check_decl` | Checker: declarations, modules, generics | 991 | 4,446 |
| `check_stmt` | Checker: statements, narrowing, generators | 1,313 | 5,577 |
| `check_expr` | Checker: expressions, closures | 1,505 | 6,602 |
| `check_call` | Checker: calls, built-in functions, literals, comprehensions | 1,399 | 6,908 |
| `check_pat` | Checker: `case` and patterns | 1,028 | 4,647 |
| `check_par` | Checker: parallel code, effects, collisions | 1,252 | 5,012 |
| `check_foreign` | Checker: C, C++ and Python imports | 318 | 1,422 |
| `check_near` | Checker: the names to offer when one is not found | 100 | 526 |
| `prove` | The prover | 2,188 | 9,595 |
| `emit_c` | Code generator: C | 2,876 | 9,197 |
| `x64_enc` | Native generator: instruction encoding | 226 | 1,536 |
| `x64_types` | Native generator: per-type helpers | 547 | 2,377 |
| `x64_gen` | Native generator: functions and expressions | 3,857 | 13,027 |
| `x64_elf` | Native generator: writing the executable | 124 | 513 |
| `main` | The command line | 267 | 1,106 |

All 21,438 lines of C have a counterpart: 84,804 lines of assembly, plus 3,033 lines of shared
definitions and macros. `build/csafe-asm` is linked from the assembly parts and the C library only.

## Checking

- `make asm-check` confirms that the constants the assembly uses (`layouts.inc`, `x64.inc`,
  `x64_gen_defs.inc`) match the C headers.
- `make compare` runs both compilers over every program in `tests/` and `bench/`, in plain,
  `--checked` and `--no-prove` modes, and compares messages, exit status, proof reports,
  generated C, and the executables written by the native code generator, byte for byte.
- `CSAFE=$PWD/build/csafe-asm ./tests/run_tests.sh` runs the conformance tests with the
  assembly compiler (add `CSAFE_FLAGS="--backend native"` for its native code generator).
- `make fuzz` (`tests/fuzz_compare.sh COUNT FIRST-SEED`) makes the same comparison on random
  programs written by `tools/random_programs.py`, which lean on the prover.

A change to a C file has to be made in its assembly file too; `make compare` shows any
difference between the two.

`x64_gen_extra/` holds three further programs written to exercise the native code generator
(many arguments, tail calls, number conversions, generators, closures); the comparison was
also run over them.

One thing the assembly has to copy exactly is the order in which things are worked out
where each step writes output or numbers a temporary. The C sources never leave that order
to the C compiler (such steps are separate statements, not arguments of one call), so the
C version gives the same output whichever C compiler builds it, and the assembly follows
the same order.
