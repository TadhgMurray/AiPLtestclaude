# Design notes

Proposals for CSafe after version 1, written in answer to the review logged in
[REVIEW.md](REVIEW.md). **Nothing in this document is implemented or decided**, except T1,
C2, C3, R1, N1 and I1, which are marked done with what was built. Each
proposal says what problem it answers, what it would look like, what it would cost, and
what it deliberately leaves out. The numbers quoted were measured on this repository
on 3 December 2026.

## Summary

In the order I would do them:

| # | Proposal | Answers | Size | Recommendation |
|---|---|---|---|---|
| D1 | Prove the standard library once; give the prover a step budget | Review row 7 (build time) | Medium | Do first |
| G1 | A proof ratchet: fail the build when a proved obligation becomes a checked one | Row 2 (keeps it true over time) | Small | Do |
| R1 | `using` blocks and a `Closable` interface | Row 6 (cleanup) | Medium | Done |
| T1 | `csafe test`, with contracts as the test oracle | Row 7 (tools) | Medium | Done |
| Y1 | Build a CSafe module that Python can import | Row 8 (the missing direction) | Medium | Do |
| C2 | Threads in natively built programs | Row 5 | Medium | **Done** |
| C3 | `spawn`, `Task[T]` and `Channel[T]` | Row 5 | Medium | **Done** |
| T2–T5 | Formatter, editor support, packages with an audit, debugger line numbers | Row 7 (tools) | Small each, T4 medium | Do, in that order |
| S3 | Drop `ptr[T]` from the specification | Row 1 | Negative | Do |
| L1 | Cut class inheritance and `import cpp` | Row 9 (size) | Negative | Decided: keep both |
| C1 | Many I/O tasks from a `parallel for`, no `async` | Row 5 | Medium | Later |
| N1 | Types with a range or a condition | Shorter contracts | Large | Done |
| I1 | No interfaces; types worked out at each call | Size of the language | Large | Done |
| E1 | Longer explanations per kind of mistake; fixes an editor can apply | Row 7 (errors) | Medium | Later |
| K1 | A stop inside an isolated task becomes an error value | Long-running programs | Large | Idea only |

A proposal marked "negative" removes more than it adds.

---

## Part 1. What the review found

### D1. Prove the standard library once, and give the prover a budget

**Problem.** The specification says "build time is not a goal". Measured: checking the
168 programs in `tests/run`, `tests/prove` and `bench` (5,062 lines) takes 0.7 seconds
with the prover off and 13.2 seconds with it on. The median program takes 4 ms either
way. Almost all of the difference is five programs that take 1.4 to 4.4 seconds each,
and they are short: the slowest is 23 lines whose `main` has 3 obligations. Its time
goes to proving the standard library's `sort`, once for each of the three element types
it is used with, and the proof report says so: "standard library used: 76 obligations".
A five-line program that sorts one list takes 0.8 seconds to check; without the call
to `sort` it takes 3 ms. The library is the same in every build, and it is proved again
in every build.

**Proposal.**

1. **Proofs of the library are made when the compiler is built** and stored beside it
   (`lib/prelude.proofs`): for each function and each kind of element type, which
   obligations were proved. The compiler uses the stored result when the hash of the
   library source and the compiler version match, and proves again when they do not.
   Sound, because a function is proved from its own body and the contracts of what it
   calls, never from its callers.
2. **The same store for the program's own functions** (`.csafe-cache/`), keyed by the
   hash of the function's text and of the contracts it depends on. An edit to one
   function re-proves that function.
3. **A step budget per obligation.** The prover counts its own steps (not time, so
   that the result is the same on every machine and in both compilers). When the
   budget runs out the obligation is checked at run time, which is always allowed
   outside `strict`. `csafe run` and `csafe check` use a small budget; `csafe build`
   uses the present, unlimited one. In `strict` code running out is an error that says
   so, with the option that raises the budget.
4. `--explain` shows the prover's steps per function, so that a slow proof can be found.

With that, section 17.3 can say: checking is fast; a release build may take its time.

**Cost.** A file format for stored proofs and the hashing, in both compilers. The
step counter touches the prover's inner loop.

**Left out.** Separate compilation. The compiler still reads the whole program; only
proofs are reused.

### T1. `csafe test`, with contracts as the oracle

**Problem.** There is no way to run tests without writing a `main` that calls them.

**Proposal.** No new syntax. `csafe test FILE` builds a runner that calls every
function whose name starts with `test_`, takes no parameters and returns nothing.

```
void test_parse_empty() {
    check parse("") == Err(ParseError.Empty);
}
```

- A test fails when it stops. `check` is the assertion, and its stop message already
  gives the place and the values. Each test runs in its own process, since a stop
  cannot be caught; the runner reports the stop and carries on with the next.
- Tests are built with `--checked`, so every test run also tests the prover.
- **`csafe test --random`**: for each function whose parameters are plain data (numbers,
  text, lists, structs, datatypes), the runner makes random arguments that satisfy its
  `requires` and calls it. A stop, or a failed `ensures`, is a failure, reported with
  the arguments. This is what a gradual verifier should offer: whatever was not
  proved is at least exercised, and the contract that was written for the prover is
  used a second time. The proof report already lists which obligations are only
  checked; the random run aims at the functions that contain them.

**Cost.** The runner is generated CSafe plus a small driver. Random values need a
generator per type, derived by the compiler.

**Done**, in a different form (SPEC §17.6). The owner chose test blocks over functions
named `test_*`:

```
test "parse the empty text" {
    check (parse("") == Err(ParseError.Empty));
}
```

- A test is written next to the code, has a name in text, and is checked and proved like
  a function, but has no name to call and is left out of what `build` and `run` make. It
  can use the `private` declarations of its file. `test` and `stops` stay ordinary names.
- `csafe test FILE [FILTER]` builds one program whose `main` runs the test its first
  argument numbers, then runs it once per test, each in a process of its own with a time
  limit. It prints `ok` or `FAILED` per test in file order, with the report of a failed
  one under it, and the exit status says whether all passed. `--imports` adds the tests
  of the imported modules.
- `stops` (with text the message must contain, if wanted) marks a test that must stop.
- What a test prints is shown only when it fails.
- Tests are not built with `--checked` unless it is given: the run should behave as the
  program will. `CSAFE_FLAGS="--checked"` runs the test files that way in the test suite.
- Random inputs are per test, not per function: `test "insert keeps the order" for
  (int[] xs, int x) { ... }`. The inputs are made at random from a fixed seed (whole
  numbers, truth values, decimals, characters, text, and lists of these), from small to
  larger, and printed at the start of the run, so a failed run shows them. An input that
  breaks the `requires` of a function the test calls is not used. Such a test is built
  with `--trace`, so that the stop says whether the `requires` failed in a call made by
  the test itself (input not used) or deeper down (a failure). Not built: inputs made to
  meet a `requires` by construction (a sorted list is found by chance, about one try in
  three for short lists), shrinking a failing input, inputs of structs and datatypes, and
  `--random` over every function without a test.
- `///` comments and `csafe doc` (SPEC §17.7) came with it: the public declarations with
  their contracts and comments, as Markdown.

### T2–T5. Formatter, editor support, packages, debugger

**A decision first: tools are written once, in CSafe.** The rule that everything
exists in C and in assembly is for the compiler. A formatter or a test runner written
in CSafe is also the first large CSafe program outside the test suite.

- **T2. `csafe fmt`.** One style, no options. CSafe already has one way to write most
  things, so the formatter is mostly line breaking. It needs the lexer to keep
  comments, which it throws away today.
- **T3. Editor support.** `--messages json` (done in this round) is enough for an
  editor to show errors as you save. Checking without the prover takes 2 to 12 ms per
  program, so two more one-shot commands, `csafe type FILE:LINE:COLUMN` and
  `csafe where FILE:LINE:COLUMN`, give hover and go-to-definition without a server
  that has to stay running. A language-server wrapper around the three commands is
  then a small program.
- **T4. Packages.** No registry. `csafe get URL@TAG` copies a dependency into `deps/`
  and records its content hash in `csafe.lock`; `import` finds it there. The part
  worth having: **`csafe audit`** lists every foreign import in the whole tree of
  dependencies, by package, and a build option refuses foreign code in dependencies
  that are not on an allowed list. A dependency with no foreign imports cannot
  corrupt memory whatever it does, and CSafe can state that mechanically; few
  ecosystems can.
- **T5. Debugger.** The generated C carries no `#line` directives. Adding them makes
  gdb and lldb step through CSafe source lines with the C back end. Small.

### S3. Drop `ptr[T]`

**Problem.** The review counts `ptr[T]` as CSafe's missing escape hatch. As specified
(§12.4) it is not one: every use is proved or checked, and "there is no unchecked way
to use a pointer in CSafe code". It is a checked pointer that the compiler does not
have.

**Proposal.** Remove §12.4. State the design plainly instead:

> CSafe has no escape hatch inside the language. The only code that can break the
> guarantee is foreign code, every use of it is an `import` line at the top of a
> file, and `--explain` lists them.

- What `ptr[T]` was for is covered: foreign code is given lists and its own types;
  linked structures are built from classes and `weak`.
- The escape from the *prover* already exists and is safe: `check`. It tests the
  fact once, and from there on the prover has it.
- There should be no `assume` and no unchecked indexing. Each would be faster than
  `check` by one comparison and would make every claim about the language conditional.

The auditable part gets better through T4's `csafe audit`, not through pointers.

**Cost.** Deleting a section.

### C2. Threads in natively built programs

**Done.** Natively built programs run their parallel forms on the pool of worker
threads: one worker per core, or as many as `CSAFE_THREADS` says.

**Problem.** With `--backend native`, parallel loops ran on one thread: the run-time
image was built without thread support.

**Proposal.** Build the image with the thread pool, linked statically. The generated
code needs no change in what it computes: a loop is already cut into chunks that do
not depend on the number of threads, and each chunk is already a function the pool
can call. What has to be checked is that the native generator's code for a chunk
keeps nothing in fixed memory, and that reference counts are updated atomically
while tasks run (the C back end does this already).

**Cost.** Start-up code for threads in a static image; a run of the parallel tests
under both back ends with 1, 2 and 8 threads.

**What was built.**

- *The image.* `runtime/native_rt.c` is compiled with `CS_PARALLEL` and linked
  statically with the thread library. The C library's start-up code needs the
  image's `PT_TLS` header to make each thread's storage. The executable writer
  already kept it: it puts the program's segments in the slots of the notes.
- *Counts of users.* The generated code changes them inline. In a program with
  parallel code, a `Mutex` or an `Atomic`, each change first tests `cs_par_active`,
  a flag of the image that is set while tasks run. If it is set, the count is changed
  with a `lock` instruction, in cold code at the end of the function. A program with
  none of these is generated as before, and the image never starts the pool for it.
- *Fixed memory.* The generated code had one piece: the notes of calls kept under
  `--trace` (`cs_tr`). Each thread now has its own, reached through the thread
  pointer. The linker writes the distance into the image and the compiler reads it
  there. Everything else is in a stack frame, in a block the task owns, or in
  storage the checker gave to one task. The checking image used by `make leaks`
  counts its blocks atomically.
- *`Mutex` and `Atomic`.* They were plain values, with nothing to lock. They are
  now the run-time library's own. `lock` gives the `Mutex` back on every way out
  of its body.
- *Stacks.* A worker has a stack of 8 MB that the run-time library maps itself, and
  below it a megabyte that cannot be touched. A task that runs out of stack stops
  the program with `out of stack`, under both back ends. Two tasks that stop at
  the same moment give one report: this was a fault of the C back end too, and
  is mended in the shared run-time library.

**Measured** (4 cores, other work running on the machine; the best of 12 runs or more).

- The conformance tests pass natively with `CSAFE_THREADS` unset, 1, 2 and 8, and
  with `--trace`. `make leaks` passes.
- Each of the 15 test programs with parallel code, run 100 times natively with 8
  threads, gave its output and its report every time, and left no block alive.
- A loop of 2,000 passes of arithmetic: 2,649 ms on one thread, 1,343 ms on two,
  688 ms on four, 680 ms with `CSAFE_THREADS=8`. Through C: 2,572, 1,309, 649 and
  657 ms.
- Programs without parallel code are generated as before. The run-time functions
  that look at a count have one instruction more (`nbody`: 0.04% more instructions
  run; `words`: 0.06%; the other four benchmarks: 0.02% or less). Processor time
  before and after, in ms: `collatz` 797 and 793, `fib` 233 and 231, `matmul` 76.0
  and 76.5, `nbody` 510 and 516, `sieve` 151 and 150, `words` 246 and 243. A
  benchmark moves by 2% from one set of runs to the next on this machine, so
  these are the same. An executable is 123 KB bigger (1.21 MB before): the thread
  library.
- A count is read without a look at the flag on x86, where the atomic read is the
  same instruction as the plain one. With the look, `nbody` was 3% slower.

**Tests.** Four were added. `tests/run/x_parallel_stress`: many tasks hold the same
values at once; it fails on every run when counts are not atomic.
`tests/run/x_parallel_lock_exits`: every way out of a `lock` body.
`tests/run/x_parallel_made_in_tasks`: values made in one thread and released in
another. `tests/stop/x_parallel_out_of_stack`: a task runs out of stack.

### C3. `spawn`, tasks and channels

**Done.** SPEC §13.6–13.8.

**Problem.** The parallel forms finish all their passes before the program goes on.
A producer and a consumer, or work that runs while the first thread does something
else, could not be written.

**What was built.** `spawn f(x)` runs one call on a thread of its own and gives a
`Task[T]`; `join()` waits for the result and may be called again. `Channel[T](n)`
holds up to `n` values; `receive` gives `none` once it is closed and empty. Both are
shared like a `Mutex`, and neither has a `close` that `using` takes: closing a channel is a message that
only the last sender can give. The rules that make it safe are decided when
compiling:

- What goes to the new thread or comes back holds no object, at any depth. A
  function value goes only where the compiler sees that it captured none.
- The code the new thread runs, followed through every call, function value,
  overridden method and the `less` and `to_text` that sorting and printing run, uses no
  global that can change, and no Python.

When every thread waits in `join`, `send`, `receive` or the end of `main`, the
program stops, and the first thread reports at the place where it waits. Each
thread waits on a cell of its own, and a count of threads alive and threads waiting
is kept under one lock, so the test is exact, not a time limit. A wait for a `lock`
is not counted: a program stuck there keeps waiting.

**Measured.** The 62 test programs with threads, run 100 times each under both back
ends with `CSAFE_THREADS` unset, 1, 2 and 8, gave the same output and report every
time. Built with the thread sanitizer, they and a stress program gave no warning. For
a program that does not spawn, the C written is the same as before, and the number of
instructions run is the same within 0.3% (`collatz`, `fib`, `sieve`, `words`, under
both back ends).

### C1. Concurrent I/O without `async`

**Problem.** `parallel for` is for computing: it makes one task per chunk and one
worker per core. Waiting on 200 network replies needs 200 things in flight.

**Proposal.** One addition to the existing form:

```
parallel for i, url in urls tasks 64 {
    pages[i] = fetch(url, timeout: 5.0);
}
```

`tasks N` means one task per pass and up to N of them at once, on threads that may
block. Everything else is unchanged: the loop ends when every pass has ended, and
the collision rules are the same, so `pages[i]` is the pass's own element. Timeouts are
arguments of the library functions that wait, and come back as errors (`T or E`).

**Left out, on purpose.** `async` and `await`. They split every library into two
colours of function and would be the largest addition to the language since
generics. A program that needs 100,000 connections on one thread is outside what
CSafe is for in version 1.

### R1. `using` and `Closable`

**Problem.** Memory is released the moment it is unused, but a file, a socket or a
connection cannot close itself, because the specification rules out user code that
runs on release. That rule is right: with values that are copied on assignment and
objects that are shared, the moment of release depends on who else holds the object,
and code that runs "at some point" is hidden control flow.

**Proposal.** Keep the rule. Make closing explicit, tied to a block, and checked:

```
interface Closable { void close(); }

using (File f = try open("data.txt")) {
    for line in f.lines() { ... }
}                                   // f.close() runs here
```

- `close()` runs on every way out of the block: the end, `return`, `break`,
  `continue`, and an error passed up by `try`. It does not run on a stop, which ends
  the program.
- Several resources: `using (A a = ..., B b = ...)`, closed in reverse order.
- `lock (m) as x { }` is the same idea and stays as it is.
- **A warning for the one that got away**: a local of a `Closable` type that is
  neither in a `using`, nor returned, stored or passed on, gets "`f` is never closed;
  declare it in `using`".
- **Use after close is an obligation.** A resource keeps `bool open`, and its methods
  say `requires open`. Then writing to a closed file is proved impossible, or checked
  with a clear stop, by the machinery that already exists. No new rules.

**Considered and not proposed.** Destructors, for the reason above. `defer`, because
it is tied to the function rather than the block, and runs in an order that has to be
learned.

**Cost.** One statement, one interface, one warning. The block's exits are already
known to the compiler, since `lock` needs them.

**Done** (SPEC §8.9, §5.4, §16), as proposed, with these choices:

- The checker writes the `close()` calls into the program where the block is left, so
  neither code generator nor the prover has anything new to learn. `return e` works out
  `e` first, then closes. `break` and `continue` close only the blocks inside the loop
  they leave. A later resource whose `try` fails closes the earlier ones.
- `return` inside `using` is never a tail call, and `tail return` there is an error:
  the closes come after the call.
- `give` inside `using` is an error. Whoever reads the `seq` may stop asking, and the
  value would never be closed. The message says to collect the values and `give` them
  after the block.
- The name is fixed inside the block. The value may be a class, a struct or a datatype
  that provides `Closable`, or a variable of the interface itself.
- The warning is given for a local whose value is made in the function and is never
  closed, returned, stored or passed on. Calling its methods does not count as passing
  it on.
- Use after close: the prover tracks whole numbers, not truth values, so `File` and
  `Process` keep `int open` and say `requires open == 1`. To make later uses proved,
  the prover learned two things. A method's `requires` about its own object's fields
  holds for the object it was called on after the call. And the compiler now works
  out which fields of which classes each function may write, so a call drops only the
  facts about those. The first use of a file that came from elsewhere is tested; later
  ones are proved until something may change `open`. Uses inside a generator are
  tested each time.
- The library came with it: `fs.open` and `File` (lines, text, bytes, `seek`,
  `flush`), `fs.read_bytes` and `write_bytes`, `fs.make_dir`, and the module `process`
  (`run`, and `start` for a `Process` to talk to). A failure gives the system's reason.
  Programs are started with no shell. Both code generators reach the same few
  built-ins on file descriptors.
- `Mutex` is unchanged: `lock (m) as x { }` already ends on every way out.

Later (I1) interfaces were removed. A type is closed by `using` when it has the method
`void close()`, and the warning is for a local of such a type; the name `Closable` is gone.

### L1. What could be cut

**Decided: nothing is cut.** The owner's aim for CSafe is to try language features, not
to keep the language small, so class inheritance and `import cpp` stay. The counts
below are kept as a record of what the tests lean on.

The specification is 15,600 words. Counted in the repository:

| Feature | Words of specification | Test and benchmark programs using it (of 359) |
|---|---|---|
| Class inheritance (`: Parent`, `override`, `super`) | part of 343 | 11 |
| Interfaces | 125 | 7 |
| Generics | 146 | 7 |
| Generators (`give`, `seq[T]`) | 281 | 9 |
| Function bodies by cases | 123 | 35 |
| `tail return` | with 7.4 | 7 |
| Parallel code | 784 | 20 |
| `import c` | 315 | 5 |
| `import cpp` | 264 | 3 |
| `import python` | 326 | 7 |

Test programs are written to cover features, so the counts show what the tests lean
on, not what users would. With that caution:

- **Cut class inheritance.** Classes stay, as the one kind of shared object, and
  interfaces stay, as the one way to treat different types alike. Inheritance adds
  `override`, `super`, patterns over derived classes and a naming rule (decision 15 in
  §20) for something interfaces with a field of the "parent" type already do. (Since
  I1 it is the other way round: interfaces are gone, and a class with methods without a
  body is the one way to treat different types alike.)
- **Cut `import cpp`.** A C++ library is reached through a few lines of `extern "C"`,
  which is what the compiler generates behind `import cpp` anyway. Two foreign-code
  systems are easier to audit than three.
- **Keep generators for now, but they are next.** They cost the most machinery for
  their use. Comprehensions and closures cover most of what they are used for.
- **Keep bodies by cases and `tail return`.** They are small, they are used, and they
  make recursive code over lists and datatypes short.

Cutting the first two would remove about 500 words of specification and the matching
code from two compilers.

---

## Part 2. Further proposals

### G1. A proof ratchet

**Problem.** Gradual verification has a quiet failure: an edit somewhere makes a fact
unavailable, an obligation that was proved becomes checked, and nothing says so. The
program still builds and still passes its tests, a little slower and with a new place
where it can stop. `strict` prevents it for the functions that have it, and nothing
does for the rest.

**Proposal.** `csafe check --explain --baseline proofs.txt`.

- The baseline file is the proof report, kept in the repository.
- The build fails when any function has more checked obligations than the baseline
  says, and names the function and the obligation, with the same "what could not be
  shown" lines that `strict` errors now have.
- When the numbers improve, `--update-baseline` rewrites the file; the change shows
  in review as fewer checks.

A team can then adopt proofs function by function without marking anything `strict`,
and never go backwards without seeing it.

**Cost.** Reading the report format back in and comparing. The messages exist.

### Y1. A CSafe module that Python can import

**Problem.** `import python` lets CSafe call Python. The other direction is listed as
not in version 1, and it is the more likely way in: nobody rewrites a Python program,
but many would replace its slowest function.

**Proposal.** `csafe build --python-module fast.csafe` writes `fast.so`.

- Exported: every public function whose parameters and result are plain data. Numbers,
  text and lists are copied in and out, structs become named tuples, datatypes become
  small classes, `T or E` becomes a returned value or a raised exception. Copying at
  the border is what value semantics already means inside the language.
- **`requires` is always tested at the border.** The caller is code the prover never
  saw. A failed `requires` raises `ValueError` with the contract's text, and a stop
  inside becomes a Python exception instead of ending the interpreter.
- Inside the module nothing changes: what was proved stays unchecked.

**Cost.** A generator for the wrapper functions (the C back end only), and a
second way of reporting a stop.

### N1. Types with a condition

**Problem.** The new messages often end with "add `requires i >= 0`". Followed
faithfully, the same clause ends up on every function that takes an index.

**Sketch.**

```
type Index   = int where value >= 0;
type Percent = int where 0 <= value && value <= 100;
```

Giving a value to such a type is an obligation (proved or checked, as always); reading
one gives the prover the fact for free. A `requires` written once on a type instead
of on twenty functions.

**Why only a sketch.** It is a new kind of type, and questions follow at once: is
`Index + 1` an `Index`, do lists of them carry the fact per element, how does it meet
generics. It should be designed against real strict code, not from this example, and
it is the one proposal here that makes the language larger in a way users must learn.

**Done** (SPEC §5.6), with the questions above answered so:

- `type Meters = float;` is another name for the same type. (It could have placeholders
  until I1.) `type Index = int where value >= 0;` is a new type, on numbers, text,
  lists, maps, sets, tuples, optionals, structs, datatypes or another such type. Not on
  classes, functions, `seq`s, `Mutex`, `Atomic`, `Py`, foreign types or
  `weak`, nor on a struct that holds one: they change from elsewhere, and the fact must
  last as long as the value.
- The condition follows the rules of a contract: no effects, no recursion, no global that
  can change. It is compiled into a function of its own, which the prover reads as it reads
  a `requires`.
- Converting into the type (assignment, argument, `return`, struct field, element of a
  literal, `Index(x)`, a C function's result) is an obligation: proved; or tested, with a
  stop that names the type, shows the condition and gives the value in a note; or an
  error, in `strict` code or where it is certainly false.
- `Index + 1` is an `int`. Arithmetic works on the plain value, so overflow and every
  other rule stay as they were, and getting back into `Index` is a conversion like any
  other. Converting out is free, also inside lists, maps, tuples, optionals and function
  results (`Index[]` is an `int[]`); `int[]` into `Index[]` is refused, since every
  element would need a test, but `int?` into `Index?` is allowed.
- A value of the type is changed only as a whole (`r.lo = 9` and `xs.push(3)` are
  errors on it), so the fact never has to be dropped.
- Wherever a value of the type is read (variable, parameter, field, element, pattern,
  call result, global), the prover assumes its condition. In `examples/bank.csafe`,
  `type Amount = int where 0 < value && value <= 1000000000;` replaced the same
  `requires` on three functions, and proved one more obligation.
- Generic code keeps what it is given: `first(idxs)` on an `Index[]` gives an `Index`, and
  `Box[Index]` is a different type from `Box[int]`. At run time the conditions are erased:
  the program is the one it would be with plain types, minus the tests that were proved.

Left out: `case` completeness that uses the condition; converting a list that is not a
literal, element by element; proofs about floats, bools, datatype cases, optionals, tuple
parts and map or set literal lengths, which are tested instead.

### I1. No interfaces; types worked out

**Done** (SPEC §5.4, §5.5, §5.8).

**Problem.** Writing one function for several types took placeholders (`T`), lists of
them (`[T]`), what each must have (`where T: Ordered`), interfaces to name those
abilities, and for each type of the program a list of the interfaces it provides. That
is five things to learn for one idea, and the lists said again what the methods already
said.

**What was built.**

- A type has `<` by having `bool less(T other)`, `+` by having `add`, printing by having
  `to_text`, `using` by having `void close()`, and so on. Nothing is listed. A method of
  the name in the wrong form is an error where the operator is used, not at the type.
- A class may declare a method with `;` in place of a body. Such a class cannot be made,
  and `super` cannot call that method. This is the one way to call one method on values
  of several types.
- A function may leave out the types of its parameters and its return type. Each call
  works out the parameter types, and the body is checked with them; the first `return`
  decides what the function gives. A function that calls itself before such a `return`
  is an error.
- An error in a body names the calls that chose the types, at most three. An error in the
  library is reported at the program's call.
- A function never called is checked without its types, so a typo in it is still found.
- A program has no placeholders, no `where`, no type arguments at calls and no types
  with placeholders. The library keeps them: `Channel[int]`, `sorted`.

**What it costs.** A signature no longer says what a parameter must be able to do; the
body says it, and an error can appear in the body instead of at the call. The notes at
the calls are there to make up for that. Methods, constructors and functions declared in
a block still write their types, since they are called where no call says what the types
are.

### E1. Messages: the next steps

Done since these notes were first written: the parser goes on after a syntax error,
so one run reports more than one, and a marker covers the whole expression
([ERRORS.md §7](ERRORS.md#7-after-a-syntax-error)); and a program that stops shows the
line of source, and with `--trace` the calls that led there
([ERRORS.md §8](ERRORS.md#8-when-the-program-stops)).

Still open, from [ERRORS.md §13](ERRORS.md#13-what-is-still-missing): recovery inside
a statement (an error in the head of an `if` or a loop skips its body); a longer
explanation per kind of mistake (`csafe explain`); and fixes that an editor can apply.

### K1. A stop inside an isolated task

**Problem.** A stop ends the program and cannot be caught. That is right for a
calculation and wrong for a server, where one bad request should not end the other
thousand.

**Idea.** The compiler already works out, for the collision rules, what a task can
change. A task that changes nothing outside itself, and touches no class instance
from outside, leaves nothing half-done when it stops. For such a task, and only for
such a task, a stop could be turned into an `Err` at the task's edge:

```
Reply or Stopped r = isolated handle(request);
```

That is not catching a stop inside the code that failed; the failed code is gone. It
is what makes a "let it fail" server sound here, where in most languages it is a hope.

**Why only an idea.** Memory owned by the stopped task must be released without
running its code, which the reference counts do not allow today, and the meaning of
"isolated" must be simple enough to explain in one paragraph.

---

## Part 3. Decisions I would keep, and two I would look at again

**Keep.**

- *Values are copied, sharing is written out* (`ref` at the call, classes for shared
  objects). It is what lets the collision rules for parallel code be decided when
  compiling, and what makes Y1 and K1 possible at all.
- *No name is reused, nothing is overloaded.* The messages in this round lean on it:
  "did you mean" has one candidate list, and a second place can say "`x` is declared
  here" without choosing between several.
- *A stop cannot be caught.* (K1 does not change that for the code that stopped.)
- *Unproved means checked, never trusted.* Every proposal above keeps it: a budget
  that runs out leads to a check (D1), the border with Python is checked (Y1), there
  is no `assume` (S3).

**Look at again.**

- *"Build time is not a goal"* (§17.3). True for `build`; for `check` and `run` it
  should be a goal, and D1 shows it is within reach: without the prover's work on the
  library, checking is a few milliseconds.
- *Text: `len` and indexing count bytes, `for` goes through characters* (decision 6 in
  §20). Two views of the same value under the same operators. The messages now count
  characters for their columns, which is a third place where the question shows.
  Either make `len` count characters and give bytes their own name (`bytes(s)`), or
  say in one early paragraph of the specification why not.
