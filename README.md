# CSafe

CSafe is a programming language that looks like C, cannot corrupt memory, and aims to run close to the speed of C++. The language is defined in [SPEC.md](SPEC.md), and [docs/TOUR.md](docs/TOUR.md) walks through it with programs that the test suite runs.

```
enum Shape {
    Circle(float r),
    Rect(float w, float h)
}

float area(Shape s) {
    | Circle(r)  => return 3.14159 * r * r;
    | Rect(w, h) => return w * h;
}

int main() {
    fixed shapes = [Circle(1.0), Rect(2.0, 3.0)];
    fixed big = [area(s) for s in shapes if area(s) > 4.0];
    print("{len(big)} big shape(s), total {big.sum()}");
    return 0;
}
```

## Building and using it

You need `make` and a C compiler for building the compiler, and `clang` for the run-time image of the native back end. Building a CSafe program needs `clang` with the default C back end; with `--backend native` it needs nothing else (see below). Programs that import C++ also need `clang++`, and programs that import Python need Python's development files (`python3-config`). The assembly version of the compiler needs `nasm`.

```
make                                   # builds build/csafe
build/csafe build hello.csafe -o hello # compile a program
build/csafe run hello.csafe            # compile and run
build/csafe check hello.csafe          # check only
make test                              # run the conformance tests
CSAFE_FLAGS="--backend native" make test   # the same tests through the native back end

make asm                               # builds build/csafe-asm: the same compiler, written in assembly
make compare                           # checks that the two compilers give identical output
make leaks                             # checks that test programs release all their memory, with both back ends
```

Options go before the file name:

| Option | Effect |
|---|---|
| `--explain` | Print the proof report: what was proved, what is checked at run time, what is trusted |
| `--strict` | Every unproved obligation is an error, as if all code were `strict` |
| `--checked` | Keep a run-time test on everything the prover claims, to test the prover itself |
| `--no-prove` | Turn the prover off: every obligation is checked at run time |
| `--leak-check` | Report class instances still alive when `main` returns |
| `--backend native` | Write the executable directly, without clang (see below). The default is `--backend c`. |
| `--quiet` | Hide warnings |
| `--color WHEN` | Colour in messages: `auto` (only on a terminal; the default), `always`, `never` |
| `--messages json` | Print each message as one JSON object per line, for editors and other tools |
| `--opt N` | The C optimization level (default 2) |
| `--emit-c PATH` | Keep the generated C |

Environment: `CSAFE_THREADS` sets the number of worker threads for parallel code; `CSAFE_CC`, `CSAFE_CXX`, `CSAFE_CFLAGS` and `CSAFE_PYTHON_CONFIG` choose the tools used to build programs. The default is clang; with a GCC older than version 15, a `tail return` is not guaranteed to reuse the stack and is left to GCC's own optimization.

## Layout

| Path | Holds |
|---|---|
| `SPEC.md` | The language specification |
| `docs/TOUR.md` | A tour of the language in tested examples |
| `docs/ERRORS.md` | The error messages: what they contain, the rules for writing them, how they are tested |
| `docs/REVIEW.md` | Outside reviews of the language, as received, and what was done about each |
| `docs/DESIGN_NOTES.md` | Proposals for after version 1 |
| `src/` | The compiler, in C: lexer, parser, checker, prover, C code generator |
| `asm/` | The second implementation of the compiler, in hand-written x86-64 assembly |
| `runtime/csafe_rt.h` | Support code that generated programs include |
| `lib/` | The standard library, written in CSafe |
| `tests/` | Conformance tests: programs that must run, be refused, or stop, expected proof reports, and expected messages |
| `bench/` | Benchmarks, each in CSafe and C++ |

## Status

The specification describes eight build stages. This table says where the implementation is.

| Stage | Content | State |
|---|---|---|
| 1 | Core language compiled through C, every obligation checked at run time | Done |
| 2 | Memory management as specified, standard library, generators | Done: reference counting, copy-on-change, a fast small-block allocator, generators, `weak` fields, `--leak-check`, and the `fs`/`os`/`time`/`random` modules |
| 3 | The prover | First version done: see below |
| 4 | Parallel code | Done: `parallel for` with `reduce`, parallel comprehensions and blocks, `Mutex`, `Atomic`, collisions decided when compiling |
| 5 | Foreign code (C, Python, C++) | Done: `import c`, `import cpp` (through a generated wrapper), `import python` (any pip package; the interpreter is built in) |
| 6 | Extended prover reach | Partly: `forall`/`exists`, `decreases`, class invariants, `old(...)`, object fields tracked one by one. Not done: learning from a known `forall`, pointers, Z3 |
| 7 | Native x86-64 code generator | Done for the core language: see below |
| 8 | The compiler again in assembly | Done: all 19 parts (21,024 lines of C) are also written by hand in x86-64 assembly (83,212 lines). `build/csafe-asm` contains no compiled C of ours, and gives the same messages, proof reports, generated C and native executables as `build/csafe`, byte for byte, on all 362 test and benchmark programs; see `asm/README.md` |

### Messages

```
shop.csafe:14:14: error: cannot show that the index is inside the list
   |
14 |     return xs[len(xs) - 1];
   |            ~~^~~~~~~~~~~~~
   = note: `last` is strict, so this must be proved when compiling
   = note: what could not be shown: `len(xs) > 0`
   = note: for example, nothing here rules out `len(xs)` = 0
   = help: add `requires len(xs) > 0` to `last`, or test it first with `if (len(xs) > 0)`
```

A message says what is wrong and where, what the compiler knows about it, and what to write instead; when the mistake lies between two places, it shows both.

- A name that is not found gets the nearest one that would have been accepted (``did you mean `count`?``), and a name from another language gets its name here (`` `println` is called `print` in CSafe ``).
- The parser knows the habits of other languages (`=` in a condition, `and`, `elif`, `new`, `let`, `const`, `def`, `switch`, `for (x in xs)`) and offers the reserved word that was meant for `retunr` or `strcut`.
- A proof that fails says what could not be shown, in the words of the program, with values that nothing rules out, and where a `requires`, a test or an `invariant` would settle it.
- The marker runs under the whole expression a message is about: `^` under the word at the place, `~` under the rest.
- A syntax error does not end the run: the parser goes on with the next statement or declaration and reports every one it can tell apart. A missing `}` is reported once, where a function starts inside another, and the rest of the file is read as what it is.
- One mistake gives one message, and warnings are held back until there are no errors.
- `--messages json` prints the same messages as one JSON object per line.

Both compilers print them identically. Every program in `tests/reject` and 45 more in `tests/messages` are compared with the full text they should produce. [docs/ERRORS.md](docs/ERRORS.md) has the details.

### The prover

`csafe build --explain file.csafe` prints, for each function, how many obligations it has, how many were proved, and which are still checked at run time. A proved obligation has no test in the generated code.

What it proves today: list and string indexes, list slices, division by zero, overflow where the values are bounded, shift amounts, conversions, `pop` on a non-empty list, `assert`, `requires` at each call, `ensures`, and loop `invariant`s. It works out loop facts by itself, follows branch conditions, uses callee contracts at call sites, and can compare products that share a factor (so `row * width + column` indexing is proved).

It also works out what simple functions need from their callers, so a helper such as `get(xs, i)` needs no written `requires`.

What it does not do yet: facts about list contents (a `forall` it is told is not used to learn about single elements), map keys, and what a function's result satisfies when it has no `ensures`.

Other options: `--strict` makes every unproved obligation an error (as does `strict` on a function), `--checked` keeps a run-time test on everything the prover claims, and `--no-prove` turns the prover off.

### Speed

`bench/run.sh` builds each benchmark in C++ (`clang++ -O3`) and in CSafe with both code generators, and reports the best of three runs. The figures are from the development machine (the best times over four such runs); speeds are the C++ time divided by the CSafe time, and vary by about a tenth from run to run:

| Benchmark | What it stresses | Through C | Native | Obligations proved |
|---|---|---|---|---|
| sieve | A large list of flags | 109% | 92% | 7 of 7 |
| nbody | Structs of floats in a list | 105% | 37% | 33 of 33 |
| matmul | Flat matrices, `i * n + j` indexing | 95% | 19% | 26 of 27 |
| fib | Function calls, small arithmetic | 58% | 42% | 2 of 3 |
| collatz | Arithmetic that could overflow | 62% | 51% | 2 of 5 |
| words | Short strings and a map | 59% | 46% | 4 of 13 |

Through C, where everything is proved, CSafe matches C++. The slower three are slower for known reasons: overflow tests that cannot be proved away (`collatz`, `fib`), and one allocation per short string where C++ stores short strings inline (`words`).

The native generator is there for independence and for comparison, not for speed: it has no loop optimizations and no vectorization and keeps only a handful of variables in registers, which costs most in the floating-point loops of `matmul` and `nbody`.

### The native code generator

`csafe build --backend native file.csafe` writes a static x86-64 Linux executable without running any other program: the compiler selects the instructions, encodes them, lays out code and data, and writes the ELF file.

- The run-time library stays in C (`runtime/csafe_rt.h`). When the compiler is built, `make` compiles `runtime/native_rt.c` into a static executable, `build/csafe_rt.bin`, which keeps its symbol table. It exports a `csn_*` function for everything generated code calls, and has the `main` that starts the run time and calls the program through `csn_prog`. `CSAFE_NATIVE_RT` names another image.
- Building a program copies that image and adds three loadable segments above it (code, read-only data, data), in the program-header slots of the image's notes; `csn_prog` is pointed at the program's entry and its table of source locations.
- Per-type behaviour (equality, hashing, text form, ordering, releasing what a value holds) is described by `csn_type` tables that generic run-time functions read; the `cs_tdesc` function pointers are tiny generated stubs. Reference counting of strings, lists, maps, objects and closures, arithmetic, comparisons, list indexing and calls are generated inline.
- The generator is simple: values live in stack slots, except that the most used whole-number and float variables of each function are kept in registers, and operands that can be read in place are not copied. Overflow, index and division tests jump to stop code at the end of each function; proved obligations have no test unless `--checked`.
- `src/x64_enc.c` encodes instructions, `src/x64_types.c` lays out values and writes the type tables, `src/x64_gen.c` generates code (following `src/emit_c.c`, which is the reference), `src/x64_elf.c` reads the image and writes the executable. `CSAFE_NATIVE_MAP=PATH` writes where each function went. `make build/csafe_rt_debug.bin` builds an image that, with `CSN_ALLOC_REPORT=1`, reports how many blocks are alive at exit.
- Parallel code runs on one thread natively: `parallel for` and parallel blocks take their chunks in order on the calling thread (the runtime image is built without `CS_PARALLEL`). A loop is cut into the same chunks whatever the number of threads, so the results are the same as with the C back end. `Mutex` and `Atomic` work, with nothing to lock. Stripe tests in parallel tasks are made as usual.
- The image is built with `CS_WEAK`, so every object has the weak-cell field; `weak` fields work as with the C back end.
- Foreign code (C, Python, C++) and `--leak-check` need `--backend c`.

### The compiler in assembly

`asm/` holds the whole compiler a second time, written by hand in x86-64 assembly: 19 files, one for each C file in `src/`, 83,212 lines in all. `make asm` builds `build/csafe-asm` from them; nothing from `src/` is compiled into it. It uses the C library (`malloc`, `fopen`, `snprintf`) and nothing else.

The two compilers must behave identically, and `make compare` checks it: for every program in `tests/` and `bench/`, in plain, `--checked` and `--no-prove` modes, it compares the messages, the exit status, the proof report, the generated C and the executable written by the native code generator, byte for byte. All 362 programs agree, and the 355 conformance tests pass with either compiler.

Further checks made on it: the same comparison over 1,400 more programs written while the parts were translated, over random programs (`make fuzz`), and over 1,500 test programs broken on purpose (a misspelled word, a dropped or doubled token), where the messages are what is compared, found no difference; valgrind reports nothing when it compiles the test suite; and the output of the C version does not depend on which C compiler builds it (gcc and clang at three optimization levels give identical results). The two compilers take the same time to compile the test suite; the assembly one is about two thirds the size.

It was written one file at a time, each a drop-in replacement for its C file, so that every mixture of C and assembly parts could be built and compared with the reference along the way. `asm/README.md` lists the parts and the rules they follow.

### Known gaps

- A tail call is guaranteed to reuse the stack only when a function calls itself, or calls a function with the same parameter types. `tail return` reports an error where it cannot be guaranteed.
- The prover can be slow on a long function whose arithmetic all hangs together: a 200-line function of masks, shifts and wrapping arithmetic on a dozen variables can take several seconds to check. `--no-prove` builds such a program at once, with every obligation tested at run time.
