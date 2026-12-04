# CSafe: where it stands

What the language and its compiler have today, what they do not have, what is planned,
and what else is proposed. Written on 3 December 2026 from the specification, the
tests and the other documents; each line says where the detail is. When this file and
another disagree, the tests decide.

- [1. In short](#1-in-short)
- [2. What exists today](#2-what-exists-today)
- [3. What does not exist](#3-what-does-not-exist)
- [4. Plans, in order](#4-plans-in-order)
- [5. Proposed additions](#5-proposed-additions)
- [6. Decisions that are waiting](#6-decisions-that-are-waiting)
- [7. The assembly compiler](#7-the-assembly-compiler)

## 1. In short

CSafe looks like C, cannot corrupt memory, and proves what it can when compiling:
what is proved costs nothing at run time, what is not proved is checked at run time,
and `strict` code must be proved in full. The compiler is 30,699 lines of C and
builds programs either through C (clang) or straight to an x86-64 Linux executable.

| Stage of the specification | State |
|---|---|
| 1. Core language through C | Done |
| 2. Memory management, standard library, generators | Done |
| 3. The prover | First version done |
| 4. Parallel code | Done |
| 5. Foreign code: C, C++, Python | Done |
| 6. Wider reach for the prover | Partly, with the Z3 solver asked about what the prover cannot settle when it is installed: see [2.2](#22-the-prover) and [3](#3-what-does-not-exist) |
| 7. Native x86-64 code generator | Done for the core language |
| 8. The compiler again in assembly | Done, then frozen: see [7](#7-the-assembly-compiler) |

The 802 conformance tests pass in each of five set-ups: through C, natively, each of
those with `--trace`, and through C with `--checked`. Programs with foreign imports
(14 tests) cannot be built natively and are left out there. They pass with the Z3
solver installed and without it; without it the 3 tests of what Z3 proves are skipped.

## 2. What exists today

### 2.1 The language

| Area | What there is | Spec |
|---|---|---|
| Basic types | `int` (64 bits), `float`, `bool`, `string`, `char` (a code point), `byte`; sized `i8`…`u64`, `f32`, `f64` | §4.1 |
| Arithmetic | Overflow never wraps silently: it is proved impossible or it stops. Wrapping operators `+%` `-%` `*%` where wrapping is meant. Conversions only where nothing is lost; the others are written (`i32(n)`) and checked | §4.2 |
| Text | UTF-8, immutable; `"{expr}"` with formats (`:.2`, `:8`, `:x`); text on several lines between `"""` (indentation removed); raw text `r"..."` and `r"""..."""` where `\` and `{` mean themselves; `len` and indexes count bytes, `for c in s` gives characters; a slice may not cut a character | §3.5, §4.3, §9.6 |
| Collections | Lists `T[]`, `map[K,V]`, `set[T]` (insertion order, the same every run; a change through `m[k]`, such as `m[k] += 1` or `m[k].push(x)`, gives a missing key the empty value first, and only a read of a missing key stops), tuples, ranges `a to b` and, in `for`, with a step (`10 to 0 step -1`), slices, comprehensions | §4.4–4.8, §9.5 |
| Arrays | `T[N]` in one and more dimensions (`float[4][3]` is 4 rows of 3). The length is a whole number or a `fixed` global and is part of the type. A value stored in place: no allocation, no stored length; copied on assignment, passed without a copy by `ref`. Made from a written list, a fill or a comprehension of known count; `list(a)` and `T[N](xs)` go between arrays and lists. Any element type; works with `for`, `==`, `in`, patterns, map keys and parallel loops; a function that leaves out the type of its parameter takes every length, with a copy for each | §4.4.1 |
| Optionals | `T?`, `none`, `??`; the compiler follows tests (`if (x != none)`) so no unwrapping is written; `x.map(f)`, `x.ok_or(error)` | §4.7 |
| Values and sharing | Everything is a value and is copied on assignment (cheaply: storage is shared until one side changes it), except class instances, which are shared | §4.10, §12.2 |
| Variables | Typed or `var`; `fixed` for what never changes (deep for values); both take patterns (`fixed (q, r) = div_mod(17, 5);`); tuples of targets (`(a, b) = (b, a + b);`); no reuse of a visible name; assigned on every path before use | §6 |
| Control flow | `if`, `while`, `for` in seven forms (list, index and item, map, range, characters, `seq`, C style), `case` with patterns and guards, checked for completeness, as a statement or giving a value; `x is P` in conditions | §8, §10 |
| Functions | Parameter and return types may be left out: each call works them out, the first `return` decides what the function gives, and the body is checked with the types of each call; default values, `ref` parameters (written at the call too), bodies by cases (several parameters are matched together, and the arms must cover every combination), guaranteed tail calls (`tail return`, also from the arms of `return case`), no overloading | §7 |
| Function values | Lambdas; captured variables are copied when the lambda is made | §7.5 |
| Functions in a block | Declared among the statements, visible to the end of the block; call themselves; contracts; capture as lambdas do | §7.9 |
| Types worked out | `largest(xs) { ... }` works for every type it is called with that its body fits; one copy per set of types. An error in the body is at the failing line, with a note at each call that chose the types; an error in the library is moved to the program's call. A function never called is checked without its types. A program has no type placeholders, no `where`, no type arguments at calls and no types with placeholders; the library's types are used as `Channel[int]` | §5.5 |
| Data types | Structs (values; changed copies with `p with { x = 3 }`), datatypes with data and methods (also recursive), classes (shared; constructors, `Name()` when every field has a default, `private`, one parent, `override`, `super`, methods declared with `;` in place of a body, which make the class one that cannot be made). No interfaces | §5.1–5.4 |
| Named types | `type Meters = float;` is another name for the same type (`type Grid = map[(int, int), string];`). `type Index = int where value >= 0;` is a type with a condition: a conversion into it is proved, tested at run time, or an error (in `strict` code, or where the condition is certainly false); wherever it is read the condition is known; arithmetic gives the plain type; no cost at run time. On numbers, text, lists, maps, sets, tuples, optionals, structs and datatypes; not on classes or anything else that can change from elsewhere | §5.6 |
| Operators for your own types | A struct, class or datatype has an operator by having the method of its name, with nothing listed; the operator is a call of that method. `less` (`<` `>` `<=` `>=`, `min`, `max`, `sort`, `sorted`), `add` `sub` `mul` `div` `rem` `neg`, `get` and `set` (`m[k]`, `m[k] = v`, `m[k] += v`), `items` (`for x in m`), `len`, `contains` (`in`), `to_text` (`print`, `{x}`, `string(x)`), `close` (`using`). A method of the name in another form is an error where the operator is used. No overloading: the left side decides. A `requires` on the method is proved or tested at each use, and a stop names the use | §5.8 |
| Patterns | Literals, ranges, datatype cases, struct fields, class downcast, tuples, lists with `..rest`, alternatives, `as`, guards; in `case`, `for`, `var` and `x is P` | §10 |
| Errors | `T or E`, a value or an error, with `try`, and `is_ok`, `is_err`, `ok`, `err`, `value_or`, `map`, `map_err`; a stop for what should never happen. A stop cannot be caught | §5.7, §11.8 |
| Closing | `using (File f = …) { }` closes what it declares on every way out of the block (end, `return`, `break`, `continue`, `try`), in reverse order, by calls written where the block is left; a type takes part by having `void close()`, and a local of such a type that nothing closes is warned about | §8.9, §5.4 |
| Generators | `seq[T]` functions with `give`: lazy, one pass, no separate stack. `give from xs` hands on the values of another `seq` or a list; each value passes through every level, so its cost grows with the depth of recursion | §7.6 |
| Memory | Reference counting with release at the last use, no collector pauses; `weak` fields for cycles; `--leak-check` | §12 |
| Contracts | `requires`, `ensures` (with `result` and `old(e)`), loop `invariant`, `decreases`, class `invariant`, `assert` (must be proved), `check` (tested at run time), `forall`/`exists` | §11.3, §8.7 |
| Parallel code | `parallel for` (with `reduce`), parallel comprehensions, `parallel { }` blocks, `Mutex[T]` with `lock`, `Atomic[int]`. Whether two tasks can collide is decided when compiling; there is no data race to find at run time | §13 |
| Threads | `spawn f(x)` runs a call on a thread of its own and gives a `Task[T]`; `join()` waits for the result. `Channel[T](n)` carries values between threads (`send`, `receive`, `try_receive`, `close`, `for x in c`). What goes to another thread holds no object; spawned code uses no global that can change. When every thread waits in `join`, `send`, `receive` or the end of `main`, the program stops with a report | §13.6–13.8 |
| Foreign code | `import c` (headers, libraries, inline expressions), `import cpp` (through a generated wrapper), `import python` (any module or pip package; the interpreter is built in). Foreign code is trusted and listed by `--explain` | §15 |
| Modules | One file is one module; `import m`, `import a, B from m`, `private`; cycles allowed. Cases of a datatype of another module: `m.Case`, `m.Datatype.Case`, `Datatype.Case` where the datatype is wanted, or bare where the type wanted decides; a bare case two datatypes have is an error that shows each form | §5.2, §14 |
| Tests | `test "name" { ... }` next to the code, checked and proved but left out of the program; `stops` for a test that must stop; `for (int[] xs, int x)` for made-up inputs, with the `requires` of what the test calls deciding which inputs are used | §17.6 |
| Documentation | `///` lines before a declaration, printed by `csafe doc` with the signatures and contracts | §3.2, §17.7 |

### 2.2 The prover

| | |
|---|---|
| Proves | List, array and string indexes, slices, division by zero, overflow where values are bounded, shift amounts, conversions, `pop` on a list that is not empty, `assert`, `requires` at every call, `ensures`, loop and class invariants, `decreases`, `old(...)`, writes of parallel tasks |
| Works out by itself | The length of an array from its type and the value of a `fixed` global, so `for i in 0 to len(a)` and `for i in 0 to rows` need no `requires`; loop facts, facts from branch conditions and from the patterns that matched (in a `case` arm or after `x is P`), the condition of the type of every value it reads, what a simple helper needs from its callers (no `requires` to write for `get(xs, i)`), products that share a factor (`row * width + column`) |
| Knows | What holds on both sides where branches meet (a binary search as a loop is proved). A class invariant at the start of each method; the test there is proved for classes that only change their own fields. Values of `fixed` globals, fields at creation, what `ensures` says about fields. Whether an optional holds a value, and which (`ensures result == none || ...` is proved and used by callers). Keys known to be in a map (its literal, `m[k] = v`, `k in m`, going through the map or its keys while it does not change, a copy of it), so `m[k]` needs no test there. Counters that move together through a loop (`n <= i`, `k == 2 * i`). Text that is all ASCII, whose slices then fall between characters. Lengths that `sort`, `reverse`, `sorted` and `reversed` keep, and that storing into an element keeps |
| Z3 | Optional (`CSAFE_Z3`, or `z3` on `PATH`). An obligation the prover cannot show is put to Z3 over whole numbers, with products as products; only `unsat` proves it. Settles parity (`2 * i + 1 != 2 * j`), bounds that hold only for whole numbers, and products (`k * k >= 0`, `i * i < n * n`, overflow of `i * w + j` within bounds). Counted as `proved (N by z3)` in `--explain`. `tests/prove` reports are of the prover alone; `// NEEDS: z3` tests are skipped without Z3 (SPEC §11.7) |
| When it cannot prove | Ordinary code: a run-time check. `strict` code, `assert`, a parallel write: an error that says what could not be shown, gives values nothing rules out, and says where a `requires`, a test or an `invariant` would settle it |
| Options | `--explain` (per function: obligations, proved, still checked, foreign code trusted; the standard library in one line, or per function with `--explain-library`), `--strict`, `--checked` (keeps a test on everything proved, to test the prover), `--no-prove`, `--no-z3` |

Source: README "The prover", SPEC §11, `tests/prove`.

### 2.3 The compiler and its tools

| | |
|---|---|
| Commands | `csafe build FILE [-o OUT]`, `csafe run FILE [ARGS]`, `csafe check FILE`, `csafe test FILE [FILTER]` (each test in a process of its own, with a time limit; `--imports` for the tests of imported modules), `csafe doc FILE` (Markdown) |
| Code generators | `--backend c` (the default: one C file, built by clang) and `--backend native` (the compiler writes the executable itself, no other tool). They must give the same output, the same stops and the same reports; the tests run under both. Both run parallel code on worker threads, one per core or as many as `CSAFE_THREADS` says |
| Compiler messages | Place, source line, a marker under the whole expression, notes, help, a second place where the mistake has two ends; nearest-name suggestions; the habits of other languages recognized (`elif`, `and`, `let`, `def`…); several syntax errors in one run; one mistake, one message; `--messages json`; colour. [ERRORS.md](ERRORS.md) |
| Stop reports | A program that stops prints the place, what failed with the values, the line of source and a marker. A failed condition adds a note with the values in it (`` `lo` is 9, `hi` is 4 ``); arithmetic says its operands (`3037000500 * 3037000500 does not fit in int`). A failed `requires` names the call that failed it, also of a library function or an operator such as `m[k]`, with the `requires` as a note; only a call that may fail it pays, one write. Built with `--trace`, it also lists the calls that led there. [ERRORS.md §8](ERRORS.md#8-when-the-program-stops) |
| Other options | `--opt N`, `--emit-c PATH`, `--quiet`, `--color`, `--leak-check` |
| Tests | 795: 240 programs that must run and print exactly their output, 326 that must be refused with exactly their message, 133 that must stop (69 with their whole report), 53 message tests, 30 proof reports (3 of them need Z3), 10 files whose `csafe test` output is compared whole, 3 whose `csafe doc` output is. `make test`; `CSAFE_FLAGS` chooses the set-up |
| Other checks | `make leaks` (every test program releases its memory, under both generators); `tools/random_programs.py` writes random programs for comparisons; `tests/fuzz_checked.sh` builds them with and without `--checked`, through both generators, and compares what the two do |
| Benchmarks | Eight programs, each in CSafe and C++ (`bench/run.sh`) |

### 2.4 The standard library

Written in CSafe (`lib/`, 1,750 lines), except for a few built-ins of the compiler.

| | |
|---|---|
| Always there | `print`, `write`, `eprint`, `len`, `min`, `max`, `abs`, `zip`, `reversed`, `sorted`, `sorted_by`, `parse_int`, `parse_float`, `read_line`, `read_all`, `T or E` (`Ok`, `Err`), `Mutex`, `Atomic`, `Task`, `Channel`, `Py` |
| Lists | `push`, `pop`, `insert`, `remove_at`, `clear`, `sort`, `sort_by` (stable, by a key of any ordered type), `reverse`, `contains`, `index_of`, `first`, `last`, `min`, `max`, `min_by`, `max_by`, `map`, `filter`, `reduce`, `sum`, `join` |
| Strings | `split`, `trim`, `find`, `contains`, `starts_with`, `ends_with`, `replace`, `upper`, `lower` (ASCII letters only), `chars`, `bytes`, `char_at`, `repeat` (and `s * n`), `pad_left`, `pad_right`, `lines`, `is_empty` |
| Maps and sets | Maps: `get`, `remove`, `contains`, `clear`, and `keys`, `values` and `items` (the pairs), as lists in the order the keys were added; sets: `add`, `remove`, `contains`, `clear`, `items` |
| `math` | `pi`, `e`, roots, powers, trigonometry, logarithms, rounding |
| `fs` | `read_file`, `write_file`, `append_file`, `read_lines`, `read_bytes`, `write_bytes`, `list_dir`, `make_dir`, `file_exists`, `remove`, each giving a `T or string`; `open` gives a `File` (`read_line`, `lines`, `read`, `read_all`, `read_bytes`, `read_all_bytes`, `write`, `write_bytes`, `flush`, `seek`, `position`, `close`); errors give the system's reason |
| `process` | `run` (status, output and error output, with no shell); `start` gives a `Process` to talk to, closed by `using` |
| `os`, `time`, `random` | `args`, `env`, `exit`; `now`, `clock`, `sleep`; `random`, `rand_int`, `seed`, `choice`, `shuffled` |
| `json` | The datatype `Json`; `parse` (all of RFC 8259, errors with line and column, at most 256 levels of nesting), `to_text`, `pretty`; `field`, `item`, `lookup`, `kind`, `as_bool`, `as_int`, `as_float`, `as_string`, `as_list`, `as_map` |
| `path` | POSIX paths as text: `is_absolute`, `join`, `join_all`, `dir`, `base`, `stem`, `ext`, `split`, `names`, `normalize`, `relative` |

### 2.5 Speed

C++ time divided by CSafe time, from the README (best of several runs on the
development machine; about a tenth of noise):

| Benchmark | Through C | Native | Obligations proved |
|---|---|---|---|
| sieve | 109% | 92% | 7 of 7 |
| nbody | 105% | 37% | 33 of 33 |
| nbody_array | 134% | 40% | 38 of 38 |
| matmul | 95% | 19% | 26 of 27 |
| matmul_array | 112% | 24% | 20 of 20 |
| fib | 58% | 42% | 2 of 3 |
| collatz | 62% | 51% | 3 of 5 |
| words | 111% | 85% | 5 of 13 |

Where everything is proved, CSafe through C matches C++. The `_array` rows are the same
programs with fixed-size arrays in place of lists, each against C++ with `std::array`:
`nbody` takes 235 ms with arrays and 302 ms with lists. The slower two have a known
cause: overflow tests that cannot be proved away (`fib`, `collatz`). `words` was the
third (59% and 46%) until A4; its time had gone into turning numbers into text with
`snprintf`, calls into the C library to copy and compare a few bytes, and a separate
string for `string(n)` before `+`, not into allocation.

## 3. What does not exist

| Missing | State | Where |
|---|---|---|
| The prover learning about one element from a known `forall` about a list that changes (one that does not is built); proving `exists`; the number of keys of a map against the length of `m.keys()`; what a result satisfies without `ensures` beyond what holds at every `return` in numbers and the parameters (that much is built: SPEC §11.5); `decreases` across functions that call each other | Not built (the rest of stage 6) | SPEC §11.7, §21 |
| Types with a condition: a `case` that uses the condition to cover fewer values; converting a list, map or set that is not a literal into one of a type with a condition (each element tested); proofs of conditions about floats, bools, datatype cases, optionals, tuple parts and map or set literal lengths (these are tested at run time) | Not built | SPEC §5.6, §11.7, §21 |
| `ptr[T]` | Specified as provisional, not built; proposed to be dropped (S3) | SPEC §12.4 |
| Cleanup that runs by itself (files, locks) | Decided against: `using` closes files and programs by calls that can be seen (R1, done). `Mutex` keeps its `lock` block | SPEC §8.9, §21 |
| Catching a stop | Decided against | SPEC §11.8 |
| Short strings stored without an allocation; slices and `split` pieces that share the storage of the text they come from | Decided against for now: allocation is not where the time of text goes (A4), and a shared slice would keep a large text alive for a small piece | [5](#5-proposed-additions) A4 |
| For arrays: a length written as an expression (`float[rows * cols]`: name it with a `fixed` global); passing a big array by value without the copy (use `ref`); proving the length test of `T[N](xs)` away | Not built | SPEC §4.4.1, §21 |
| Overloading (also of operators by the type of the right side, and operators other than those of §5.8), named arguments, `do … while`, `goto`, labelled `break` | Left out on purpose | SPEC §21 |
| Asynchronous input and output | Not built; proposal C1 | REVIEW row 5 |
| For threads: waiting on several channels at once (`select`), waits with a time limit, stopping a task from outside, finding threads stuck in `lock` | Not built | SPEC §13.6–13.8 |
| Foreign code and `--leak-check` with the native generator | Need `--backend c` | README |
| Building a library that Python can import | Not built; proposal Y1 | SPEC §21 |
| Any platform but x86-64 Linux | Not built; see [5](#5-proposed-additions) | SPEC §17.9 |
| A formatter, editor support beyond colouring and JSON messages, packages, line numbers for a debugger | Not built; proposals T2–T5 | DESIGN_NOTES |
| Made-up inputs that meet a `requires` by construction, smaller failing inputs (shrinking), inputs of structs and datatypes | Not built: inputs are made at random and those that do not meet a `requires` are left out | SPEC §17.6 |
| Fast builds: the standard library is proved again in every build (13.2 s against 0.7 s without the prover, over 168 programs) | Known; proposal D1 | DESIGN_NOTES D1 |
| In messages: recovery inside a statement, parsing a file that has a mistake in its characters, markers over several lines, error numbers, fixes an editor can apply | Open | ERRORS §13 |
| In stop reports: the calls without `--trace`; in the note of a failed condition, what a call or an index would give, and lists and objects | Open | ERRORS §13 |
| A licence; tests run automatically on every push | Not in the repository. The licence is the owner's choice ([6](#6-decisions-that-are-waiting)); `make test-all` is the target a workflow would run | [5](#5-proposed-additions) |

Limits that are part of the design (no race detection at run time because races are
ruled out when compiling; foreign code is trusted, not proved; cycles of objects leak
unless one link is `weak`; threads stuck in `lock` keep waiting, though threads that all
wait in `join`, `send` or `receive` stop the program) are in SPEC §1.2 and §13.8.

## 4. Plans, in order

These are the proposals of [DESIGN_NOTES.md](DESIGN_NOTES.md), in the order that
document recommends. T1 (`csafe test`) is done, in the form described in SPEC §17.6,
and so are C2 (threads in natively built programs), C3 (`spawn` and channels, SPEC
§13.6–13.8), R1 (`using`, SPEC §8.9) and N1 (types with a condition, SPEC §5.6); none
of the others is started or decided.

| # | Plan | Why | Size |
|---|---|---|---|
| D1 | Prove the standard library once and store the result; a step budget for each obligation | Build time: almost all of it is the library proved again | Medium |
| G1 | A proof ratchet: the build fails when something that was proved becomes checked | Keeps "proved" true as the code changes | Small |
| R1 | **Done.** `using (File f = …) { }` for types with `void close()`. SPEC §8.9 | Files and programs that close themselves, with no hidden code | Medium |
| Y1 | `csafe build --python-module` | Python can call CSafe, not only the other way | Medium |
| C2 | Threads in natively built programs | **Done.** Natively built programs run parallel code on the pool of worker threads. The two generators differ only in speed, and in foreign code | Medium |
| C3 | **Done.** `spawn`, `Task[T]` and `Channel[T]`. SPEC §13.6–13.8 | Threads that run beside the program, not only loops that finish together | Medium |
| T2–T5 | Formatter; `csafe type` and `csafe where` for editors; packages with a lock file and an audit; `#line` for debuggers | Tools | Small each |
| S3 | Drop `ptr[T]` from the specification | Foreign code is the one way out; say so | Negative |
| L1 | ~~Cut class inheritance and `import cpp`~~ | Decided: both stay. The reason to cut was the size of the language, and size is not a goal here | — |
| C1 | `parallel for … tasks N` for many waiting tasks; no `async` | Input and output in parallel | Medium |
| N1 | **Done.** Types with a condition: `type Index = int where value >= 0;`, and plain named types (`type Meters = float;`). SPEC §5.6 | Shorter contracts | Large |
| E1 | Messages: recovery inside a statement, `csafe explain`, fixes an editor can apply | The rest of the message work | Medium |
| K1 | A stop inside an isolated task becomes an `Err` | Programs that must keep running | Large; idea only |

## 5. Proposed additions

Not in the design notes; proposed here. The order is the order I would take them in.

| # | Proposal | Why | Size |
|---|---|---|---|
| A1 | **Half done: `make test-all`** runs the tests in the five set-ups of [1](#1-in-short). **Not done:** a workflow that runs it on every push | The specification says the tests run under both generators and with `--checked`; today that happens only when someone sets `CSAFE_FLAGS` by hand. With the assembly compiler frozen, the two generators checking each other is the cross-check that is left | Small |
| A2 | **Done.** **Fuzz the prover.** Random programs, built with and without `--checked`, through both generators; any difference is a compiler bug: `tests/fuzz_checked.sh` | The same reason: the second compiler used to catch these | Small |
| A3 | **Done.** **The values in a failed contract**: `` = note: `b` is 0 `` under `requires failed`; the operands of an overflow in its headline. Both code generators; a test that passes costs what it did. [ERRORS.md §8](ERRORS.md#8-when-the-program-stops) | The stop report now shows where and how the program got there; this is the what | Small |
| A4 | **Done.** **Text that is quick to build.** `s = s + t` and `s += t` add to the storage of `s` in place when nothing else uses it, with room that grows by half, so text built piece by piece costs its length (200,000 appends: 48 s before, 12 ms now; `list_join` of 200,000 pieces: 24 s before, 19 ms now). `a + string(n)` and chains of `+` with text forms are built in one buffer; numbers become text without `snprintf`; short copies, comparisons and hashes make no calls into the C library. Short strings stored inline was the plan, but an allocation from the free lists costs about half a nanosecond, 2 ms of the 140 of `words`, so a string stays one pointer. SPEC §4.3, §12.2 | Building text in a loop was quadratic. `words` ran at 59% of C++ through C and 46% natively; now 111% and 85% | Medium |
| A5 | **A second platform through C: ARM64, then macOS** | The generated C is portable; the run-time library uses a few Linux-only calls (the stack-overflow handler, finding the compiler's own path). Most laptops people would try this on are not x86-64 Linux | Medium |
| A6 | **Done.** **Library, written in CSafe: binary files, `process`** (`json` and `path` came first). `fs.open` and `File`, `fs.read_bytes` and `write_bytes`, `process.run` and `start`; SPEC §16 | The first programs people write need them. `json` and `path` took 718 lines and found the gaps listed in the report of that work: no string builder, no way to import datatype cases by name, slices that cannot be proved to fall between characters | Medium |
| A7 | **`try` across error types**: `try e else err => MyError.Io(err)`, or a rule for a datatype that has a case for the other error | Today `try` needs the same error type on both sides, so a function that calls two libraries with different error types has to change one of them first, now with `try e.map_err(f)` | Small; design first |
| A8 | **Done, except the licence** (the owner's choice: see [6](#6-decisions-that-are-waiting)). **Repository basics**: `csafe --version`; `make install` and `uninstall`; colouring for Vim and VS Code in `editor/`, written from the compiler's table of reserved words by `tools/make_grammar.py`. The VS Code grammar has not been tried in VS Code itself: its patterns are checked to compile, and the Vim file is checked against a sample | Needed before anyone else uses it | Small |
| A9 | **Done.** **Examples**: twelve complete programs in `examples/`, built and run with both back ends by `make examples` | Tests show that features work; examples show what the language is for, and find what is awkward | Small |
| A10 | **The compiler in CSafe** | The second implementation, again, but in the language itself: it brings back the cross-check and is the largest test the language can have. The design notes already decide that tools are written in CSafe | Large; after D1 and A6 |

## 6. Decisions that are waiting

| Decision | Options | My recommendation |
|---|---|---|
| Inheritance and `import cpp` (L1) | Keep both; cut both; cut one | **Decided: keep both.** CSafe is a language for trying features; nothing is cut to make it smaller |
| `len` and indexes of text count bytes, `for` counts characters | Keep; make `len` count characters and reach bytes through `bytes(s)` | Keep, and say why in the specification: indexing by character cannot be constant time in UTF-8 |
| "Build time is not a goal" | Keep; make `check` and `run` fast | Change it for `check` and `run`: D1 takes back most of the 13 seconds |
| The native generator | Keep it in step with the C path; freeze it like the assembly compiler | Keep it in step, and stop there: it is the cross-check for the C path and costs little per feature (`--trace` took about 30 lines there). No more work on its speed |
| `asm/` | Leave it in the tree, frozen; tag the commit and remove it | Tag `130f0fe` and remove it: it is four fifths of the source lines and no longer matches `src/` |
| Calls in a stop report | Only with `--trace` (today); always | Only with `--trace`: always costs every call two writes |
| Error numbers and `csafe explain` | Add; leave | Leave until the wording of the messages has stopped changing |
| A licence | MIT, Apache 2.0, other | The owner's choice; needed before the repository is shared |

## 7. The assembly compiler

`asm/` is the whole compiler a second time in hand-written x86-64 assembly (84,804
lines). Until commit `130f0fe` it gave byte-for-byte the same output as the C compiler
on every test. It is frozen there, by decision of 3 December 2026. What it lacks:

- stop reports with the line of source and the marker (the programs it builds print the first line only);
- `--trace`;
- the marker of a `check` or an `assert` reaching to the end of its condition;
- `--trace` and `--leak-check` in the usage text;
- test blocks, `csafe test`, `///` comments and `csafe doc`.
- the values in a stop's report: the note of a failed condition, the operands of arithmetic. Its generated C still calls the arithmetic macros of `runtime/csafe_rt.h` as they were, and no longer builds with the header as it is now.
- `case` that gives a value, `x is P`, and methods and interfaces on datatypes.
- fixed-size arrays, `T[N]`.
- the language without interfaces: abilities that come from methods, methods without a body, and functions that leave out their types. It still reads interfaces, `where` and type placeholders.

Everything later will be added to this list rather than to `asm/`.
