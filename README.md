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

You need `make`, and `clang` for both building the compiler and building CSafe programs. Programs that import C++ also need `clang++`, and programs that import Python need Python's development files (`python3-config`).

```
make                                   # builds build/csafe
build/csafe build hello.csafe -o hello # compile a program
build/csafe run hello.csafe            # compile and run
build/csafe check hello.csafe          # check only
make test                              # run the conformance tests
```

Options go before the file name:

| Option | Effect |
|---|---|
| `--explain` | Print the proof report: what was proved, what is checked at run time, what is trusted |
| `--strict` | Every unproved obligation is an error, as if all code were `strict` |
| `--checked` | Keep a run-time test on everything the prover claims, to test the prover itself |
| `--no-prove` | Turn the prover off: every obligation is checked at run time |
| `--leak-check` | Report class instances still alive when `main` returns |
| `--quiet` | Hide warnings |
| `--opt N` | The C optimization level (default 2) |
| `--emit-c PATH` | Keep the generated C |

Environment: `CSAFE_THREADS` sets the number of worker threads for parallel code; `CSAFE_CC`, `CSAFE_CXX`, `CSAFE_CFLAGS` and `CSAFE_PYTHON_CONFIG` choose the tools used to build programs.

## Layout

| Path | Holds |
|---|---|
| `SPEC.md` | The language specification |
| `docs/TOUR.md` | A tour of the language in tested examples |
| `src/` | The compiler, in C: lexer, parser, checker, prover, C code generator |
| `asm/` | The second implementation of the compiler, in assembly (in progress) |
| `runtime/csafe_rt.h` | Support code that generated programs include |
| `lib/` | The standard library, written in CSafe |
| `tests/` | Conformance tests: programs that must run, be refused, or stop, and expected proof reports |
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
| 7 | Native x86-64 code generator | Not started |
| 8 | The compiler again in assembly | Not started |

### The prover

`csafe build --explain file.csafe` prints, for each function, how many obligations it has, how many were proved, and which are still checked at run time. A proved obligation has no test in the generated code.

What it proves today: list and string indexes, list slices, division by zero, overflow where the values are bounded, shift amounts, conversions, `pop` on a non-empty list, `assert`, `requires` at each call, `ensures`, and loop `invariant`s. It works out loop facts by itself, follows branch conditions, uses callee contracts at call sites, and can compare products that share a factor (so `row * width + column` indexing is proved).

It also works out what simple functions need from their callers, so a helper such as `get(xs, i)` needs no written `requires`.

What it does not do yet: facts about list contents (a `forall` it is told is not used to learn about single elements), map keys, and what a function's result satisfies when it has no `ensures`.

Other options: `--strict` makes every unproved obligation an error (as does `strict` on a function), `--checked` keeps a run-time test on everything the prover claims, and `--no-prove` turns the prover off.

### Speed

`bench/run.sh` builds each benchmark in CSafe and in C++ (`clang++ -O3`) and reports the best of three runs. One run on the development machine:

| Benchmark | What it stresses | Speed relative to C++ | Obligations proved |
|---|---|---|---|
| sieve | A large list of flags | 105% | 7 of 7 |
| nbody | Structs of floats in a list | 100% | 33 of 33 |
| matmul | Flat matrices, `i * n + j` indexing | 95% | 26 of 27 |
| fib | Function calls, small arithmetic | 67% | 2 of 3 |
| words | Short strings and a map | 64% | 4 of 13 |
| collatz | Arithmetic that could overflow | 62% | 2 of 5 |

Where everything is proved, CSafe matches C++. The slower three are slower for known reasons: overflow tests that cannot be proved away (`collatz`, `fib`), and one allocation per short string where C++ stores short strings inline (`words`).

### Known gaps

- A tail call is guaranteed to reuse the stack only when a function calls itself, or calls a function with the same parameter types. `tail return` reports an error where it cannot be guaranteed.
- Releasing a very long chain of linked values (hundreds of thousands of links) uses stack in proportion to its length.
