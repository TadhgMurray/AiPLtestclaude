# Review log

Outside reviews of CSafe, kept as they were received, each followed by what was done about it.

## Review 1: nine features of a modern safe language (3 December 2026)

A reviewer scored CSafe against nine features. The table is logged as received.

| # | Feature | CSafe | Details |
|---|---|---|---|
| 1 | Memory-safe by default, with an auditable escape hatch | ⚠️ Mostly | Safe by default, and `--explain` lists which foreign code you're trusting. The in-language escape hatch, `ptr<T>`, is marked provisional in the spec, and Claude's compiler doesn't have it. Foreign C/C++/Python code is the real escape hatch today. |
| 2 | Gradual verification | ✅ Yes | CSafe's core idea: prove what it can, check the rest at run time, use `strict` where proof is required, and `--explain` to show what's left. |
| 3 | Value semantics, explicit sharing | ✅ Yes | Everything except class instances is copied on assignment, cheaply thanks to copy-on-write. `ref` is written at the call site. |
| 4 | Data-carrying enums, exhaustive matching, errors as values | ✅ Yes | Enums with data, exhaustive `case` with guards, `Result` + `try`, optionals (`T?`) with flow-sensitive narrowing. |
| 5 | Structured concurrency, race-free | ⚠️ Half | CPU parallelism is covered and race-checked at compile time: `parallel for`, `reduce`, `parallel` blocks, `Mutex`, `Atomic`. There's no async I/O, and the native backend runs parallel code on one thread. |
| 6 | Deterministic cleanup | ⚠️ Half | Memory is freed the moment it's no longer used (reference counting), which is good. But the spec explicitly rules out "user-written code that runs when an object is released", so files and locks can't close themselves. `lock` blocks cover only mutexes. Cycles need `weak`. |
| 7 | Fast compiles, good errors, one toolchain | ⚠️ Partly | Error messages are specified well (file:line:column, a marker, a suggested fix), and Claude's are good. But the spec says "build time is not a goal" (the prover can take seconds), and there's no package manager, formatter, language server, debugger or `csafe test`. |
| 8 | Easy C and Python interop | ✅ Yes | `import c`, `import cpp` and `import python` (any pip package). The reverse direction, building a CSafe library that Python can import, is listed as not in version 1. |
| 9 | Small enough to fit in your head | ⚠️ Mostly | The spec is about 12,000 words, a short read compared with most production languages' specs. Rules like no overloading, one way to loop, and no reusing names keep it small. But it carries a lot of features: classes and inheritance, interfaces, generics, generators, closures, contracts, parallelism and three foreign-code systems. |

### Response

Four rows are a plain yes. The five that are not, and what each needs, are worked through in
[DESIGN_NOTES.md](DESIGN_NOTES.md), which also records further design proposals. In short:

| # | Gap | Status |
|---|---|---|
| 7 | Error messages | **Done in this round.** Messages were overhauled: see [SPEC.md §17.2](../SPEC.md#172-messages) and [ERRORS.md](ERRORS.md). |
| 7 | Build time, tools | Open. Proposals D1 (prover time budget), T1–T4 (`csafe test`, formatter, language server, packages). |
| 1 | No in-language escape hatch | Open, and proposed to stay that way: proposal S3 argues for dropping `ptr<T>` instead of building it. |
| 5 | No async I/O; native back end single-threaded | Open. Proposals C1 (tasks with a scope) and C2 (threads in the native runtime). |
| 6 | Files and locks cannot close themselves | Open. Proposal R1 (`using` blocks and a `Closable` interface), which keeps the "no hidden code on release" rule. |
| 9 | Many features | Open. Proposal L1 lists what could be cut. |
