# CSafe

CSafe is a programming language that looks like C, cannot corrupt memory, and aims to run close to the speed of C++. The language is defined in [SPEC.md](SPEC.md).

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

You need `make`, and `clang` for both building the compiler and building CSafe programs.

```
make                                   # builds build/csafe
build/csafe build hello.csafe -o hello # compile a program
build/csafe run hello.csafe            # compile and run
build/csafe check hello.csafe          # check only
make test                              # run the conformance tests
```

Options go before the file name: `--quiet` hides warnings, `--opt N` sets the C optimization level, `--emit-c PATH` keeps the generated C.

## Layout

| Path | Holds |
|---|---|
| `SPEC.md` | The language specification |
| `src/` | The compiler, in C: lexer, parser, checker, C code generator |
| `runtime/csafe_rt.h` | Support code that generated programs include |
| `lib/` | The standard library, written in CSafe |
| `tests/` | Conformance tests: programs that must run, be refused, or stop |

## Status

The specification describes eight build stages. This table says where the implementation is.

| Stage | Content | State |
|---|---|---|
| 1 | Core language compiled through C, every obligation checked at run time | Done |
| 2 | Memory management as specified, standard library, generators | Partly: reference counting and copy-on-change are in; `weak`, generators and the `fs`/`os`/`time` modules are not |
| 3 | The prover | Not started |
| 4 | Parallel code | Not started |
| 5 | Foreign code (C, Python, C++) | Not started |
| 6 | Extended prover reach | Not started |
| 7 | Native x86-64 code generator | Not started |
| 8 | The compiler again in assembly | Not started |

Known gaps inside stage 1:

- A tail call is guaranteed to reuse the stack only when a function calls itself, or calls a function with the same parameter types. `tail return` reports an error where it cannot be guaranteed.
- `assert` and contracts are tested at run time until the prover exists. `decreases`, `old(...)` and class invariants are parsed but not yet used.
- Releasing a very long chain of linked values (hundreds of thousands of links) uses stack in proportion to its length.
