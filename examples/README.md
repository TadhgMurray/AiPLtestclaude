# Examples

Complete programs, each with a header comment saying what it shows and how to run it. `make examples` (or `examples/run.sh [filter]`) builds each with `--backend c` and `--backend native` (programs that call C or Python are C-only), runs it from the repository root and compares with `expected/NAME.out`. Arguments, where a program takes them, are in `args/NAME`, one per line.

| Program | Shows |
|---|---|
| `calc.csafe` | Tokenizer, recursive-descent parser into a recursive datatype, evaluator; `case` patterns, classes, `T or E` and `try`, command-line arguments |
| `wordfreq.csafe` | Word frequencies of a file: `fs`, maps and sets, comprehensions, lambdas, sorting tuples, formatted text |
| `life.csafe` | Conway's Life: structs as values, struct methods, flat-list indexing, a `seq` of generations |
| `queens.csafe` | N-queens as a recursive generator; endless prime and Fibonacci `seq`s; `seq` helpers that leave out their types (`take`, `keep`, `each`) |
| `mandelbrot.csafe` | ASCII Mandelbrot with `parallel for` (each pass owns a row), `reduce`, `Mutex`, a parallel comprehension, writing a PPM file |
| `sortedlist.csafe` | Binary search and sorted insert, all `strict` with `requires`/`ensures`/`decreases`; `--explain` reports every obligation proved |
| `bank.csafe` | Classes, inheritance, `override`/`super`, a method without a body, a class `invariant`, a type with a condition (`Amount`) in place of repeated `requires`, `T or E` for business-rule failures, a seeded simulation |
| `dijkstra.csafe` | Shortest paths with a `Heap` class that orders tuples, maps of lists, sets, tuples, optionals, parsing with `split` |
| `brainf.csafe` | A Brainf*** compiler to an `Op` datatype and a VM that dispatches on it; `byte` wrapping arithmetic |
| `adventure.csafe` | A text adventure as a state machine: datatypes, `case` on tuples, a struct passed by value, sets and maps |
| `c_checksums.csafe` | `import c`: a local header (`checksum.h`) and `<math.h>`; `u32`, strings, lists, `ref` out-parameters, trusted contracts |
| `py_report.csafe` | `import python`: `statistics`, `json`, `re`, `fractions`; `Py` values, conversions, `Py.attempt` |

`data/sample.txt` is the input of `wordfreq` (and `c_checksums`).
