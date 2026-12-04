# CSafe

CSafe is a programming language that looks like C, cannot corrupt memory, and aims to run close to the speed of C++. The language is defined in [SPEC.md](SPEC.md), [docs/TOUR.md](docs/TOUR.md) walks through it with programs that the test suite runs, and [docs/STATUS.md](docs/STATUS.md) lists what exists today and what is planned.

```
datatype Shape {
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

You need `make` and a C compiler for building the compiler, and `clang` for the run-time image of the native back end. Building a CSafe program needs `clang` with the default C back end; with `--backend native` it needs nothing else (see below). Programs that import C++ also need `clang++`, and programs that import Python need Python's development files (`python3-config`).

```
make                                   # builds build/csafe
build/csafe build hello.csafe -o hello # compile a program
build/csafe run hello.csafe            # compile and run
build/csafe check hello.csafe          # check only
build/csafe test hello.csafe [FILTER]  # run the tests in the file, each in a process of its own
build/csafe doc hello.csafe            # print the public declarations and their /// comments, as Markdown
build/csafe --version                  # print the version
make test                              # run the conformance tests
CSAFE_FLAGS="--backend native" make test   # the same tests through the native back end
make test-all                          # the tests in all five set-ups: C, native, each with --trace, and --checked
make leaks                             # checks that test programs release all their memory, with both back ends
make install                           # copy the compiler and its libraries under /usr/local (PREFIX=... for elsewhere)
```

`make install` puts everything under `$(PREFIX)/lib/csafe` and a link named `csafe` in `$(PREFIX)/bin`; `make uninstall` removes both. Colouring for Vim and VS Code is in `editor/` ([editor/README.md](editor/README.md)).

Options go before the file name:

| Option | Effect |
|---|---|
| `--explain` | Print the proof report: what was proved, what is checked at run time, what is trusted |
| `--strict` | Every unproved obligation is an error, as if all code were `strict` |
| `--checked` | Keep a run-time test on everything the prover claims, to test the prover itself |
| `--no-prove` | Turn the prover off: every obligation is checked at run time |
| `--no-z3` | Do not ask the Z3 solver about what the prover cannot settle (see "The prover") |
| `--library` | With `check`: also check the functions of the imported standard library modules that the program does not use (`make lib-check` does this for every module) |
| `--leak-check` | Report class instances still alive when `main` returns |
| `--trace` | When the program stops, it also lists the calls that led there. Calls get slower |
| `--backend native` | Write the executable directly, without clang (see below). The default is `--backend c`. |
| `--quiet` | Hide warnings |
| `--color WHEN` | Colour in messages: `auto` (only on a terminal; the default), `always`, `never` |
| `--messages json` | Print each message as one JSON object per line, for editors and other tools |
| `--opt N` | The C optimization level (default 2) |
| `--emit-c PATH` | Keep the generated C |

Tests are written next to the code they test, and `csafe test` runs them (SPEC §17.6):

```
test "average of two" {
    check (average([2, 4]) == 3);
}

test "pop on empty" stops "the list is empty" {
    int[] xs = [];
    print(xs.pop());
}

test "insert keeps the order" for (int[] xs, int x) {   // run on 100 made-up inputs
    check (is_sorted(insert(xs, x)));
}
```

| Option of `test` | Effect |
|---|---|
| `--imports` | Also run the tests of the modules the file imports |
| `--timeout N` | A run that takes longer than N seconds fails (default 10) |
| `--times` | Show how long each test took |
| `--inputs N`, `--seed N` | How many made-up inputs a test with `for (...)` gets (default 100), and where they start from (default 1) |

Environment: `CSAFE_THREADS` sets the number of worker threads for parallel code; `CSAFE_CC`, `CSAFE_CXX`, `CSAFE_CFLAGS` and `CSAFE_PYTHON_CONFIG` choose the tools used to build programs. The default is clang; with a GCC older than version 15, a `tail return` is not guaranteed to reuse the stack and is left to GCC's own optimization.

## Layout

| Path | Holds |
|---|---|
| `SPEC.md` | The language specification |
| `docs/TOUR.md` | A tour of the language in tested examples |
| `docs/STATUS.md` | What exists today, what does not, what is planned, and what is proposed |
| `docs/ERRORS.md` | The messages of the compiler and of a program that stops: what they contain, the rules for writing them, how they are tested |
| `docs/REVIEW.md` | Outside reviews of the language, as received, and what was done about each |
| `docs/DESIGN_NOTES.md` | Proposals for after version 1 |
| `src/` | The compiler, in C: lexer, parser, checker, prover, C code generator |
| `asm/` | A second implementation of the compiler, in hand-written x86-64 assembly. Frozen: it is no longer kept up with `src/` |
| `runtime/csafe_rt.h` | Support code that generated programs include |
| `lib/` | The standard library, written in CSafe |
| `tests/` | Conformance tests: programs that must run, be refused, or stop, expected proof reports, expected messages and expected stop reports, and what `csafe test` and `csafe doc` print |
| `bench/` | Benchmarks, each in CSafe and C++ |
| `editor/` | Colouring for Vim and VS Code, written from the compiler's table of reserved words by `tools/make_grammar.py` |
| `examples/` | Twelve complete programs (calculator, Life, Mandelbrot, bank, Dijkstra, a Brainf*** VM, C and Python callers, ...) with their expected output; `make examples` builds and runs them with both back ends |

## Status

The specification describes eight build stages. This table says where the implementation is.

| Stage | Content | State |
|---|---|---|
| 1 | Core language compiled through C, every obligation checked at run time | Done |
| 2 | Memory management as specified, standard library, generators | Done: reference counting, copy-on-change, a fast small-block allocator, generators, `weak` fields, `--leak-check`, the `fs`/`os`/`time`/`random` modules, and later the `json` and `path` modules, files kept open (`fs.open`, closed by `using`) and the `process` module |
| 3 | The prover | First version done: see below |
| 4 | Parallel code | Done: `parallel for` with `reduce`, parallel comprehensions and blocks, `Mutex`, `Atomic`, collisions decided when compiling; threads a program starts itself (`spawn`, `Task`, `Channel`), with what may go to another thread decided when compiling |
| 5 | Foreign code (C, Python, C++) | Done: `import c`, `import cpp` (through a generated wrapper), `import python` (any pip package; the interpreter is built in) |
| 6 | Extended prover reach | Partly: `forall`/`exists`, `decreases`, class invariants, `old(...)`, object fields tracked one by one, Z3 asked about what the prover cannot settle (optional). Not done: learning from a `forall` about a list that changes, pointers |
| 7 | Native x86-64 code generator | Done for the core language: see below |
| 8 | The compiler again in assembly | Done, then frozen: all 19 parts were also written by hand in x86-64 assembly (84,804 lines), and at commit `130f0fe` that compiler gave the same messages, proof reports, generated C and native executables as the C one, byte for byte, on all 374 test and benchmark programs. Since then only the C compiler is kept up; see below and `asm/README.md` |

### Types that are worked out

A function may leave out the types of its parameters and its return type (SPEC §5.5). Each call works them out from its arguments, and the body is checked with them:

```
largest(xs) requires len(xs) > 0 {
    var best = xs[0];
    for x in xs { if (x > best) { best = x; } }
    return best;
}

struct Money {
    int cents;
    bool less(Money other) { return cents < other.cents; }
}

print(largest([3, 9, 4]));                              // 9
print(largest([Money{cents: 250}, Money{cents: 99}]));  // Money{cents: 250}
```

- `Money` has `<` and `>` because it has the method `less`; nothing is listed (SPEC §5.8). There are no interfaces and no type placeholders in a program.
- When a body does not fit the types of a call, the error is at the line of the body, with a note at each call that chose the types.
- One copy is built for each set of types, so the code runs as fast as code written for one type.
- To call one method on values of several types, make them classes that extend one class, and declare the method there with `;` in place of a body (SPEC §5.4).

### Arrays

Next to the list `T[]` there is the array `T[N]`, in one and more dimensions (SPEC §4.4.1):

```
fixed int rows = 4;
fixed int cols = 3;

struct Body { float[3] pos; float[3] vel; float mass; }

void clear(ref float[rows][cols] m) {
    for i in 0 to rows {
        for j in 0 to cols { m[i][j] = 0.0; }     // both indexes proved: no test when the program runs
    }
}
```

- The length is part of the type: a whole number or a `fixed` global. `float[4][3]` is 4 rows of 3; `float[][3]` is a list of `float[3]`.
- An array is a value stored in place, in a local, a field, a list element or another array. Nothing is allocated. Assigning and passing copy it; `ref` does not.
- `len(a)` is a constant. An index that is a constant is decided when compiling, and out of range is an error. Any other index is proved or tested against the length in the type.
- It is made from a written list of the right length, a fill (`[0.0] * 16`) or a comprehension over a known range. `list(a)` and slices give lists; `int[3](xs)` makes an array from a list and tests the length.
- It works with `for`, `==`, `in`, patterns, map keys, parallel loops and functions that leave out their types, and holds any type a list holds. Both code generators build it the same way.

### Threads

`spawn` runs a call on a thread of its own, and a `Channel` carries values between threads (SPEC §13.6 to §13.8):

```
int count_primes(int lo, int hi) { ... }

void squares(int n, Channel[int] out) {
    for i in 1 to n + 1 { out.send(i * i); }
    out.close();
}

void main() {
    fixed Task[int] low = spawn count_primes(0, 50000);       // runs while this thread goes on
    fixed out = Channel[int](4);
    spawn squares(10, out);
    for x in out { print(x); }                               // until the channel is closed and empty
    print(low.join());                                       // waits for the result
}
```

- What goes to another thread is a copy, or a value made to be shared (`Mutex`, `Atomic`, `Channel`, `Task`). A class instance, a `seq` or a lambda that captured one stays with the thread that made it, and the spawned code, through every call it makes, may use only `fixed` globals. The compiler decides all of this; a program that would share something unsafely does not compile.
- A stop in any thread ends the program with one report. When every thread waits for another in `join`, `send` or `receive`, the program stops and says where the first thread waits.
- Both code generators build it. From the first `spawn` on, counts of users are changed atomically; a program that does not spawn does not pay for it.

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

A program that stops at run time reports it in the same shape. The line of source and the marker are carried in the program, and a program built with `--trace` adds the calls that led there:

```
shop.csafe:21:18: stop: index 7 is out of range for a list of length 5
   |
21 |     return prices[i];
   |            ~~~~~~^~~
shop.csafe:30:17: note: called from `total`
   |
30 |         sum += price_of(prices, n);
   |                ^^^^^^^^~~~~~~~~~~~
shop.csafe:44:11: note: called from `main`
```

Every program in `tests/reject` and 53 more in `tests/messages` are compared with the full text they should produce, and 69 programs in `tests/stop` with the full report of their stop. [docs/ERRORS.md](docs/ERRORS.md) has the details.

### The prover

`csafe build --explain file.csafe` prints, for each function, how many obligations it has, how many were proved, and which are still checked at run time. A proved obligation has no test in the generated code.

What it proves today: list and string indexes, list slices, slices of text known to be ASCII, map reads of a key known to be there (from the map's literal, `m[k] = v`, `k in m`, or going through the map or its keys), division by zero, overflow where the values are bounded, shift amounts, conversions, `pop` on a non-empty list, `assert`, `requires` at each call, `ensures`, loop `invariant`s, and the condition of a type wherever a value is converted into it. That includes using a file after `close`: `File` says so with `requires open == 1`, and after the first use of a file the later ones are proved until something may close it. It works out loop facts by itself (including how two counters move together, so `n++` on some passes of a loop over `i` keeps `n <= i`), follows branch conditions, uses callee contracts at call sites, and can compare products that share a factor (so `row * width + column` indexing is proved).

It also works out what simple functions need from their callers, so a helper such as `get(xs, i)` needs no written `requires`. A method's `requires` may speak of the fields of its own value: at the call they are read as the fields of the value the method is called on, so `m[k]` on a type of the program's own ([SPEC 5.8](SPEC.md#58-operators-for-your-own-types)) is proved like an index into a list.

Where the branches of an `if` meet it keeps what holds on both sides, so a binary search written as a loop is proved. A class `invariant` is known at the start of every method, and for a class that only changes its own fields the test there is proved away. It knows the values of `fixed` globals, the fields an object was created with, and whether an optional holds a value: after `ensures result == none || (0 <= result && result < len(xs))`, a caller that has tested the result may index with it.

A condition can be put on a type, once, instead of on every function that takes the value (SPEC §5.6):

```
type Coord = int where 0 <= value && value < 8;
type Board = int[] where len(value) == 64;

int cell(Board board, Coord row, Coord col) {
    return board[row * 8 + col];          // proved: no test, no `requires`
}
```

Converting a value into `Coord` is proved, or tested at run time (in ordinary code), or an error (in `strict` code, or where the condition is certainly false). Wherever a `Coord` is read, its condition is known. Arithmetic gives a plain `int`, a `Coord` is an `int` wherever one is wanted, and at run time it is one. `type Meters = float;` without a condition is only another name.

#### Z3

When the [Z3 solver](https://github.com/Z3Prover/z3) is installed, an obligation the prover cannot show is put to Z3 too (SPEC §11.7). The prover's own method works over fractions and gives each product of two unknown values a name of its own; Z3 works over whole numbers and is told what each product is. So it settles questions such as `2 * i + 1 != 2 * j`, `k * k >= 0`, `i * i < n * n` where `0 <= i < n`, or that `i * w + j` cannot overflow where `i` and `w` are bounded. Only Z3's answer "these facts cannot all hold" counts; anything else leaves the test in place. `--explain` shows how many proofs came from Z3 (`12 proved (3 by z3)`). `tests/prove/z3_*.csafe` show what it adds, and what it leaves (an off-by-one index, which it refutes, and a question about cubes it does not settle within its limit).

Z3 is optional. The compiler runs the program named by `CSAFE_Z3`, or else `z3` from `PATH`; without one, it proves what it proved before and `--explain` says in a line that Z3 was not used. `--no-z3` leaves it out. To get it:

```
pip install z3-solver      # puts a `z3` program in the scripts directory of that Python (~/.local/bin with --user)
apt install z3             # or the system's package manager: brew install z3, dnf install z3, ...
csafe --version            # the second line says which z3 the compiler will use
```

The compiler talks to one `z3 -in` process per compile, in the SMT-LIB 2 language, so nothing is linked and the compiler builds the same without it. Each question has a fixed limit of work (`rlimit`), so the same program gets the same proofs on any machine. Only the obligations the prover could not show are sent, never the questions it asks itself along the way, and a question asked twice is answered from memory. Over the 291 programs in `tests/run`, `tests/prove`, `examples` and `bench` (not counting the Z3 tests), the programs' own 2,974 obligations had 2,032 proved without Z3 and 2,041 with it (for example `d++` in a loop that runs while `d * d <= n`, `Index(k * k)` for a type `Index` of whole numbers that are not negative, and `i * i` for `i` in a range). `csafe check` of all of them one after another took 34.1 s without Z3 and 39.0 s with it, and 36.0 s and 37.9 s in a second round on a shared machine: about 10% more, since most programs never need to ask.

The proof reports in `tests/prove` are of the prover alone (`--no-z3`), so that they do not depend on whether Z3 is installed or on its version, and so that a change in the prover's own reach shows in them. The tests marked `// NEEDS: z3` are run with Z3, and are skipped, with a line saying so, where none is found.

What it does not do yet: facts about list contents (a `forall` it is told is not used to learn about single elements), map keys, and what a function's result satisfies when it has no `ensures`.

Other options: `--strict` makes every unproved obligation an error (as does `strict` on a function), `--checked` keeps a run-time test on everything the prover claims, `--no-prove` turns the prover off, and `--no-z3` leaves Z3 out.

### Speed

`bench/run.sh` builds each benchmark in C++ (`clang++ -O3`) and in CSafe with both code generators, and reports the best of three runs. The figures are from the development machine (the best times over four such runs); speeds are the C++ time divided by the CSafe time, and vary by about a tenth from run to run:

| Benchmark | What it stresses | Through C | Native | Obligations proved |
|---|---|---|---|---|
| sieve | A large list of flags | 109% | 92% | 7 of 7 |
| nbody | Structs of floats in a list | 105% | 37% | 33 of 33 |
| nbody_array | The same with `Body[5]` and `float[3]` fields | 134% | 40% | 38 of 38 |
| matmul | Flat matrices, `i * n + j` indexing | 95% | 19% | 26 of 27 |
| matmul_array | The same with `float[400][400]` | 112% | 24% | 20 of 20 |
| fib | Function calls, small arithmetic | 58% | 42% | 2 of 3 |
| collatz | Arithmetic that could overflow | 62% | 51% | 3 of 5 |
| words | Short strings and a map | 111% | 85% | 5 of 13 |

Through C, where everything is proved, CSafe matches C++. The two `_array` programs are the list programs with fixed-size arrays, each against a C++ program written with `std::array`. With arrays `nbody` takes 235 ms where the list version takes 302 ms (788 ms against 861 ms natively), and every index is proved because the lengths are in the types. `matmul` runs for about 25 ms either way, which is too short to tell the two apart. The slower two are slower for a known reason: overflow tests that cannot be proved away (`collatz`, `fib`). Text built piece by piece with `s += t` costs its length, as with `std::string`: the storage of `s` grows in place when nothing else uses it.

The native generator is there for independence and for comparison, not for speed: it has no loop optimizations and no vectorization and keeps only a handful of variables in registers, which costs most in the floating-point loops of `matmul` and `nbody`.

### The native code generator

`csafe build --backend native file.csafe` writes a static x86-64 Linux executable without running any other program: the compiler selects the instructions, encodes them, lays out code and data, and writes the ELF file.

- The run-time library stays in C (`runtime/csafe_rt.h`). When the compiler is built, `make` compiles `runtime/native_rt.c` into a static executable, `build/csafe_rt.bin`, which keeps its symbol table. It exports a `csn_*` function for everything generated code calls, and has the `main` that starts the run time and calls the program through `csn_prog`. `CSAFE_NATIVE_RT` names another image.
- Building a program copies that image and adds three loadable segments above it (code, read-only data, data), in the program-header slots of the image's notes; `csn_prog` is pointed at the program's entry and its table of source locations.
- Per-type behaviour (equality, hashing, text form, ordering, releasing what a value holds) is described by `csn_type` tables that generic run-time functions read; the `cs_tdesc` function pointers are tiny generated stubs. Reference counting of strings, lists, maps, objects and closures, arithmetic, comparisons, list indexing and calls are generated inline.
- The generator is simple: values live in stack slots, except that the most used whole-number and float variables of each function are kept in registers, and operands that can be read in place are not copied. Overflow, index and division tests jump to stop code at the end of each function; proved obligations have no test unless `--checked`.
- `src/x64_enc.c` encodes instructions, `src/x64_types.c` lays out values and writes the type tables, `src/x64_gen.c` generates code (following `src/emit_c.c`, which is the reference), `src/x64_elf.c` reads the image and writes the executable. `CSAFE_NATIVE_MAP=PATH` writes where each function went. `make build/csafe_rt_debug.bin` builds an image that, with `CSN_ALLOC_REPORT=1`, reports how many blocks are alive at exit.
- Parallel code runs on worker threads, as with the C back end: one worker per core, or as many as `CSAFE_THREADS` says. The image is built with the thread pool (`CS_PARALLEL`) and linked statically with the thread library. The pool starts at the first parallel form, so a program without one never makes a thread.
- While tasks run, and from a program's first `spawn` to its end, counts of users are changed atomically. The generated code changes them inline: in a program with parallel code, `spawn`, a `Channel`, a `Mutex` or an `Atomic`, each change first tests a flag of the image (`cs_par_active`) and uses a `lock` instruction while it is set. A program with none of these is generated without the tests. With `--trace`, each thread has its own notes of calls; the generated code reaches them through the thread pointer.
- The image is built with `CS_WEAK`, so every object has the weak-cell field; `weak` fields work as with the C back end.
- Foreign code (C, Python, C++) and `--leak-check` need `--backend c`.

### The compiler in assembly

`asm/` holds the whole compiler a second time, written by hand in x86-64 assembly: 19 files, one for each C file `src/` had at commit `130f0fe`, 84,804 lines in all. It was written one file at a time, each a drop-in replacement for its C file, so that every mixture of C and assembly parts could be built and compared with the reference along the way.

**It is frozen.** Its last common point with the C compiler is commit `130f0fe`. There, for every program in `tests/` and `bench/`, in plain, `--checked` and `--no-prove` modes, the two gave the same messages, exit status, proof report, generated C and native executable, byte for byte (374 programs), and the 367 conformance tests of that commit passed with either. The same held over 1,400 more programs written while the parts were translated, over random programs, and over 1,500 programs broken on purpose; valgrind reported nothing; the two took the same time to compile the test suite, and the assembly one was about two thirds the size.

Since then the language and the run-time library have moved on in `src/` and `runtime/` only. What the assembly compiler lacks is listed in [docs/STATUS.md](docs/STATUS.md). `make asm` still builds `build/csafe-asm` (it needs `nasm`), but `make compare`, `make fuzz` and `make asm-check` now report the differences, and a program it builds with `--backend native` is laid out for the run-time library as it was at `130f0fe`. To use it, check out that commit. `asm/README.md` lists the parts and the rules they followed.

### Known gaps

- A tail call is guaranteed to reuse the stack only when a function calls itself, or calls a function with the same parameter types. `tail return` reports an error where it cannot be guaranteed.
- The prover can be slow on a long function whose arithmetic all hangs together: a 200-line function of masks, shifts and wrapping arithmetic on a dozen variables can take several seconds to check. `--no-prove` builds such a program at once, with every obligation tested at run time.
