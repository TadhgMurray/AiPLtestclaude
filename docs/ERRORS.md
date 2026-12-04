# Error messages

How the CSafe compiler reports mistakes, and how a CSafe program reports that it has
stopped: what a message contains, the rules its text follows, and how the messages are
kept from getting worse. The specification's requirements are in
[SPEC.md §17.2](../SPEC.md#172-messages) and [§11.8](../SPEC.md#118-stops); this
document is for the people who write and change the messages.

## 1. What a message looks like

```
shop.csafe:10:25: error: the argument for `label` needs `string`, but this is `int`
   |
10 |     print(first([1, 2], 3));
   |                         ^
   = help: convert it with `string(...)`, or put it in text, as in `"{value}"`
shop.csafe:4:28: note: the parameter `label` is declared here
  |
4 | int first(int[] xs, string label) requires len(xs) > 0 {
  |                            ^^^^^
```

| Part | What it is for |
|---|---|
| Headline: `file:line:column: kind: text` | What is wrong, at one place. One line, in the form editors and build tools already read. |
| Source line and marker | Where. `^` covers the whole word, number, text or operator at the place. When the message is about an expression, `~` covers the rest of it, as in `~~~~~~^~~` under `maybe + 1`. Columns count characters, so the marker stays in place after `é` and after tabs. |
| `= note:` | Something the compiler knows that explains the headline. |
| `= help:` | What to write instead. |
| A second place, kind `note` | The other end of the mistake: the first declaration, the parameter, the `requires`. |

The run ends with the number of errors (`csafe: 3 errors`).

## 2. Before and after

The same five mistakes, as reported before this overhaul and now.

A misspelled name:

```
before  names.csafe:9:19: error: there is no variable or function named `cuont` here

after   names.csafe:9:19: error: there is no variable or function named `cuont` here
          |
        9 |     void bump() { cuont += 1; }
          |                   ^^^^^
          = help: did you mean `count`?
```

A name from another language:

```
before  names.csafe:16:5: error: there is no function named `println`

after   names.csafe:16:5: error: there is no function named `println`
           = help: `println` is called `print` in CSafe
```

A habit from another language:

```
before  syntax_let.csafe:3:8: error: expected `;` at the end of the statement

after   syntax_let.csafe:3:5: error: `let` is not a type
           = help: a variable starts with its type, as in `int x = 5;`, or with `var` to take the type from the value
```

A proof that fails:

```
before  strict.csafe:20:14: error: cannot show that the index is inside the list; `last` is strict,
        so this must be proved. Add a test, a `requires`, or an `invariant` that settles it

after   strict.csafe:20:14: error: cannot show that the index is inside the list
           |
        20 |     return xs[len(xs) - 1];
           |            ~~^~~~~~~~~~~~~
           = note: `last` is strict, so this must be proved when compiling
           = note: what could not be shown: `len(xs) > 0`
           = note: for example, nothing here rules out `len(xs)` = 0
           = help: add `requires len(xs) > 0` to `last`, or test it first with `if (len(xs) > 0)`
```

One mistake that used to give two messages:

```
before  cases.csafe:4:7: error: the cases of `area` do not cover every value; missing: Dot
        cases.csafe:7:1: error: `area` returns `float`, but this point can be reached without returning a value

after   cases.csafe:4:7: error: the cases of `area` do not cover every value
           = note: nothing matches: Dot
           = help: add an arm for each, or end with `| _ => ...` to take everything else
```

## 3. Rules for the text

1. **The headline says what is wrong here, in the program's words.** Types as they are
   written in the source (`int?`, `string[]`), names between backquotes, no compiler
   terms ("symbol", "unify", "node"). Small letter at the start, no full stop.
2. **Where two things disagree, name both**: ``needs `int`, but this is `string` ``,
   `` `add` takes 2 arguments, but 1 was given ``.
3. **The headline stays on one line and stands alone.** Everything else goes into note
   and help lines, so that `grep`, editors and the reject tests can rely on line one.
4. **A `help:` line is something to type.** It shows the replacement, with a small
   example where the form is not obvious: ``help: test it against `none` first, or give
   a fallback with `??` ``. If nothing useful can be suggested, there is no help line;
   a vague one ("check your types") is worse than none.
5. **A `note:` line is a fact, not advice**: ``note: it may be `none` ``,
   ``note: the passes run at the same time, so they cannot share a variable that changes``.
6. **Point at the second place instead of describing it.** "is declared here" under the
   declaration, not "(declared on line 4)".
7. **One mistake, one message.** When a mistake makes later code meaningless, the later
   code is still checked for its own mistakes, but with the damage contained: the
   value of a failed expression has an unknown type that fits everything, the names of
   a refused pattern are still declared, a lambda given to a function that does not
   exist is not asked for its parameter types, a function with missing cases is not
   also told that it can end without returning.
8. **Never guess silently.** A suggestion is offered only when one candidate is clearly
   nearest (§4); the compiler never repairs the program and carries on as if the
   suggestion had been written.

## 4. The nearest name

When a variable, function, type, field, method, datatype case, module, or member of a
module is not found, the compiler looks for what was meant among the names that would
have been accepted at that place.

- A candidate is offered when it is a few slips away: a letter added, dropped or
  replaced, or two neighbours swapped. At most one slip for every three letters of the
  longer name, so `cuont` finds `count`, and `a` never finds `s`. More than one slip is
  believed only when the first letter is right, so `sqroot` finds `sqrt` and `iter` does
  not find `filter`. A difference only in capital letters always counts as near.
- A reserved word is never offered because it is close in spelling (`nope` is not
  `none`), only as a translation, below.
- Names carried over from other languages are answered with their name here, from a
  small table: `println`/`printf`/`puts` → `print`, `length`/`size`/`count` → `len`,
  `append`/`add`/`push_back` → `push`, `null`/`None`/`nil` → `none`, `String` → `string`,
  `double` → `float`, `boolean` → `bool`, and so on. A misspelling of such a word is
  followed through it: `lenght` → `length` → `len`.
- A field or method that does not exist on a list, string, map or set, and whose name
  means "how many", gets ``help: the number of elements is `len(...)` ``; a field asked
  of a datatype value gets a pointer to `case`.

## 5. Habits from other languages

The parser stops at the first thing it cannot read. Before reporting, it looks at the
words around that place for a habit it knows:

| Written | Help |
|---|---|
| `if (x = 5)` | `=` gives a variable a value and is a statement of its own; to compare two values, write `==` |
| `a and b`, `a or b`, `not a` | written `&&`, `\|\|`, `!` |
| `elif`, `elsif`, `elseif` | write `else if` |
| `enum Shape { ... }` | write `datatype`, as in `datatype Shape { Circle(float r), Rect(float w, float h) }` |
| `Result[int, string]`, `Result<int, string>` | a value or an error is written `T or E`; write `int or string` |
| `0..n`, `10..0 by -2`, `0 to n by 2` | a range is written `a to b`, with `step s`; write `0 to n`, `10 to 0 step -2` |
| `xs[1..]`, `xs[..k]` | a slice to the end is written `xs[from a]`; one from the start `xs[0 to b]` |
| `stream[int] f()` | the values of a generator are a `seq[T]`; write `seq[int]` |
| `yield x;`, `yield from xs;` | a generator hands back a value with `give`; write `give x;` |
| `new P()` | there is no `new`: a value is created with `Name{field: value}` or `Name(arguments)` |
| `let x = 5;`, `auto x = 5;` | a variable starts with its type, or with `var` to take the type from the value |
| `const int x`, `final int x` | a variable that never changes is declared `fixed` |
| `def f(x)`, `fn`, `func`, `function` | a function starts with its name, as in `twice(x) { return x * 2; }`, or with the type it returns |
| `switch (x)`, `match (x)` | choosing between cases is written `case (value) { \| pattern => ... }` |
| `int j = i++;` | `++` is a statement of its own and gives no value |
| `for (x in xs)` | going through a list is written without parentheses |
| `flaot x = 3.0;` | did you mean `float`? |
| `retunr 7;`, `strcut P {`, `whlie (x)` | did you mean `return`? (`struct`, `while`): a reserved word with a slip in it, where a statement or declaration starts |
| `money x = 3;` | if `money` is meant as a type: a type is built in, like `int`, or its name starts with a capital letter |
| `int Count = 0;` | the name `Count` must start with a lowercase letter; only types and datatype cases are capitalized |
| `map<string, int> m`, `Mutex<int[]> m` | type arguments are written between `[` and `]`, not `<` and `>`; write `map[string, int]` |
| `first<int>(xs)`, `first[int](xs)` | a call does not write types: they are worked out from the arguments; write `first(...)` |
| `struct Pair<A, B>`, `struct Pair[A, B]` | a type of a program has no type placeholders; write the types of what it holds |
| `T largest<T: Ordered>(T[] xs)`, `Value get<Key, Value>(map<Key, Value> m, Key k)` | a function of a program has no type placeholders; write `largest(xs)`, `get(m, k)`: leave out the types written with them, and each call works them out |
| `T first(T[] xs)` | there is no type named `T`; leave out the types written with `T`, as in `first(xs) { ... }` |
| `larger(a, b) where T: Ordered` | a function does not say what its types must have; remove `where ...` |
| `interface Shape { ... }`, `struct Money : Ordered` | there are no interfaces: a type has `+`, `<`, printing and the rest by having methods of the names they go by |

The angle brackets are how C++, Java and Rust write type arguments, and how CSafe wrote
them once. Placeholders, `where` and interfaces are how CSafe wrote functions for several
types before it worked the types out (SPEC §5.5). The help shows the whole new form,
taken from what was written, and the parser reads on after the list, so every such
place in a file is reported in one run (`tests/messages/syntax_angle_generics.csafe`).
A comparison is never taken for a list: `a < b && c > d` and `1 << 2 >> 1` are read as
before.

## 6. Proofs that fail

In a `strict` function, and for every `assert`, `requires`, `ensures` and `invariant`,
a proof that fails is an error. "Cannot prove it" alone leaves the reader to work out
which fact the prover lacked, so the message gives three things:

1. **What could not be shown**, turned back from the prover's own form into the words
   of the program: `i >= 0`, `len(xs) > 0`, `b.at < len(b.items)`, `people != 0`.
2. **An example**: values for the variables involved that every fact known at that
   point allows and that break the goal: ``nothing here rules out `i` = -1``. The
   compiler finds it by trying small and extreme values (0, 1, -1, the limits of the
   number types) for up to five variables. It is what the prover cannot exclude, which
   is not always something the program can reach; the wording says so.
3. **Where to state the missing fact.** If every variable involved is a parameter of
   the function, a `requires` (the text of the clause is given, ready to paste).
   Otherwise a test, a loop `invariant`, or the `ensures` of the function the value
   came from. For an `assert`, also: use `check`, which tests while the program runs.

When the goal is false whatever the variables are, the message says "with the values
known at this point, it is certainly false" instead of an example. For a calculation
that may overflow, the example gives operands that overflow and the help names the
wrapping operators `+%`, `-%`, `*%`.

## 7. After a syntax error

The parser does not stop at the first syntax error. It reports it, moves on to where
the next statement, arm of a `case`, member of a type or declaration of the file
starts, and goes on from there. One run of `tests/messages/syntax_several.csafe`
reports fifteen, among them:

```
syntax_several.csafe:13:17: error: expected an expression, but found `;`
   |
13 |     int y = x * ;
   |                 ^

syntax_several.csafe:14:19: error: expected `)` to close the parenthesis, but found `;`
   |
14 |     int z = (x + 1;
   |                   ^

syntax_several.csafe:18:5: error: `retunr` is not a type
   |
18 |     retunr y;
   |     ^^^^^^
   = help: did you mean `return`?
```

Going on is only worth it if what is reported afterwards is true. A parser that has
lost its place reports mistakes that are not there, and one of those costs the reader
more than a second run would have. So the rule from §3 holds here too: one mistake,
one message.

| What the parser finds | What it does |
|---|---|
| A `;` is missing, and what follows starts on a new line (or is a `}` that ends its line) | Reports it and reads on as if the `;` were there. Nothing is skipped. |
| Any other error in a statement, an arm, a member or a declaration | Skips to where the next one starts: after the `;` that ends it or the `}` that closes what it opened, before the `}` of the block it is in. A `{ ... }` after the error is stepped over whole. |
| A function or a type starts where a statement should be | A `}` is missing above. Says so once, shows the function that is still open, and reads the rest as members of the type or declarations of the file. |
| The same, but indented further than the function it is in | It was meant to be there. Says that a function cannot hold one, skips it, and reads on in the function. |
| Statements where a declaration or a member should be | The function before them has one `}` too many. Says so once, reads them as statements, and goes on after the `}` that was meant to end the function. |
| A `}` or `{` in the middle of a line that fits nothing | A slip in that line: stepped over with the rest of the statement. |
| A second error on the same line; a second error at the end of the file; an error in the declaration after one that could not be read | Not reported: it follows from the one before. |
| A mistake in the characters (text or a comment that is not closed, a character that is not part of the language, a malformed number) | The lexer reports every one in the file. That file is not parsed in this run, because its words cannot be trusted. |

The two brace cases matter most, because a missing or extra `}` is what used to bury a
program under errors:

```
syntax_missing_brace.csafe:10:5: error: the function `thrice` starts inside the function `twice`
   |
10 | int thrice(int x) {
   |     ^^^^^^
   = help: a `}` is missing above this line: `twice` is not closed yet
syntax_missing_brace.csafe:3:5: note: `twice` starts here
  |
3 | int twice(int x) {
  |     ^^^^^
```

After this message `thrice` and everything below it are read as usual, and a mistake
further down is still found in the same run.

After a syntax error nothing is checked. Types and proofs are checked on a program that
could be read whole; on one that could not, they would report the holes the parser
left. So a run shows either the syntax errors of a program or its other errors.

How well this holds was measured by breaking valid test programs in one place (a
token dropped, doubled, or replaced by a bracket, a `;`, a `=`, a `,` or a `.`). Of
1,444 such programs, 1,411 (97.7%) get exactly one message. The others get two or
three; in nearly all of them the slip took away a brace, which leaves two things to
say: the token that does not fit, and the block that is now not closed.

## 8. When the program stops

A run-time check that fails, the stack running out and memory running out are *stops*
([SPEC.md §11.8](../SPEC.md#118-stops)). The program reports a stop itself, in the
shape of a compiler message:

```
shop.csafe:21:18: stop: index 7 is out of range for a list of length 5
   |
21 |     return prices[i];
   |            ~~~~~~^~~
   = help: build with `--trace` to see the calls that led here
```

Before, a stop was the first line alone.

| Part | Where it comes from |
|---|---|
| Headline | The place of the check, and the values that failed it: the index and the length, the operands of an overflow and the type, the number that does not fit, the key that is missing. A `check (c) else "text"` prints its own text. |
| Source line and marker | The compiler writes them into the program, once for every place that can stop. The program does not look for its source file, so the report is the same wherever it runs. A `check` or an `assert` is marked from its word to the end of its condition. |
| The values | For a condition that failed: a note with the values in it. |
| The calls | Only in a program built with `--trace`. |

**The values.** A `requires`, `ensures`, `check`, `assert`, `invariant` or `decreases`
that fails says what the values in its condition were, on one line:

```
range.csafe:10:11: stop: requires failed
   |
10 |     print(span(9, 4));
   |           ^^^^~~~~~~
range.csafe:3:17: note: `span` requires this
  |
3 |     requires lo <= hi
  |              ~~~^^~~~
  = note: `lo` is 9, `hi` is 4
  = help: build with `--trace` to see the calls that led here
```

A failed `requires` is reported at the call, since the mistake is the caller's: the place
and marker are the call's, and the `requires` is a note with the values under it. Before,
the report named the `requires`, which for a library function is a line in the library,
and only `--trace` said which call it was. The call writes its place down just before it
calls, with or without `--trace`, when the compiler could not prove the `requires` there:
one write. A call whose `requires` is proved costs nothing. A function called through a
value does not know its call, and is reported at its `requires` as before.

```
grow.csafe:3:21: stop: ensures failed
  |
3 |     ensures len(xs) == old(len(xs)) + n
  |             ~~~~~~~~^^~~~~~~~~~~~~~~~~~
  = note: `len(xs)` is 6, `old(len(xs))` is 3, `n` is 5
```

| Rule | Why |
|---|---|
| Only plain reads are shown: variables, parameters, globals, fields, `len` of those, `result`, `old(e)` | They cannot stop and change nothing, so reading them again on the way to the stop is safe. A call is never made again and a list is never indexed again; a variable inside them is shown (`` `i` is 2 `` for `xs[i]`) |
| Numbers, `bool`, `char`, `string`, a datatype whose cases carry no data, and `T?` of those (`none`) | They have a short text form. A list or an object does not |
| Text is quoted, as in a program. Past about 40 bytes it is cut, and `...` after the quote says so | The note stays one line |
| In the order they are written, each once, four at most | The first values are the ones the reader looks at first |
| In a class, a field is named without `this` | As it is written in the invariant |
| A `decreases` adds the measure it had before: `` `n` is 10, the measure was 3 `` | The new value alone does not say why it failed |
| The values are read only after the test has failed | A test that passes costs what it did without them |
| With `--trace`, the note comes before the calls | It belongs to the line of source above it |

A value that does not meet the condition of its type (SPEC §5.6) stops where it is
converted. The headline names the type and shows the condition as it was written; the
note gives the value, called `value` as in the condition, and the parts of it the
condition reads (`` `value.m` is 13 ``):

```
shop.csafe:12:22: stop: the value does not meet the condition of `Index`: `value >= 0`
   |
12 |         print(at(xs, n));
   |                      ^
   = note: `value` is -1
```

A value given back by C is tested in the same way, and the stop names the call.

**Arithmetic** says its operands in the headline, so it needs no note:

```
area.csafe:2:14: stop: whole-number overflow: 3037000500 * 3037000500 does not fit in int
  |
2 |     return a * b;
  |            ~~^~~
```

`x += y` says the value of `x` before. A negative right operand is in brackets:
`300 * (-300) does not fit in i16`. Negation and `abs` say the one value that overflows:
`-(-128) does not fit in i8`. A division by zero says what was to be divided:
`division of 10 by zero`, `remainder of 7 by zero`. A conversion and a shift already said
their value (`300 does not fit in byte`, `shift by 70 is out of range`). The operands are
read where the machine left them when the test failed: a sum gives back the other operand
from its result, and a product by an odd number can be undone the same way. Any other
product keeps a copy of its left operand: one register move.

**`--trace`.** Each call writes down the place it is made from and takes the note away
when it returns; a stop prints the notes, the newest first:

```
calls.csafe:13:21: stop: division by zero
   |
13 |         return side / by;
   |                ~~~~~^~~~
calls.csafe:22:14: note: called from `through_parent`
   |
22 |     return s.scaled(by);
   |            ~~^^^^^^~~~~
calls.csafe:33:23: note: called from `main`
calls.csafe:26:12: note: called from `apply`
calls.csafe:33:11: note: called from `main`
```

| Rule | Why |
|---|---|
| The first call is shown with its line of source, the others take one line each | The first is where to look when the stop is a `requires` the caller did not keep. The rest is a path, and a path should fit on a screen. |
| A call is named by the function it is written in: `name`, `Type.name`, `Type` for a constructor | A function value has no name of its own; the function it is written in is where the reader will find it. |
| The same call many times in a row is one line with a count | A function that calls itself 40,000 times is one fact. |
| Twelve lines at most, then `and N calls before these` | The program keeps the newest 256 calls; it counts all of them. |
| A generator is traced to the `for` or `next()` that read its `seq`, a parallel task to the calls that led to the parallel loop | These are the two places where the code that runs is not called by the code around it. |
| `out of stack` lists the calls too | It has no place of its own, and the calls are the whole answer. |
| A spawned task lists its own calls, starting at the function that was spawned, and ends with `` note: spawned from `main` `` at the `spawn` | The task's thread has no other calls. The `spawn` is where the task came from; without `--trace` it is not shown. |
| Tasks that stop at the same moment give one report | The first one reports and the rest wait for the exit. Two reports with their lines mixed would be worse than one. |
| It is an option | A note is two writes to memory for every call. `fib`, which does nothing but call, takes twice as long with it; the other five benchmarks are within a hundredth. Without the option nothing is added to the program. |

**Threads that all wait.** When every thread waits in `join`, `send`, `receive` or at
the end of `main` (SPEC §13.8), none can go on. The first thread reports, at the place
where it waits, and says what it waits for:

```
relay.csafe:15:13: stop: every thread is waiting, so none can go on: this one waits for a value from the channel
   |
15 |     print(b.receive());
   |           ~~^^^^^^^~~
```

The first thread reports, not the one that happened to wait last, so the report is the
same on every run. It is always among those that wait: it runs the program's code to the end.

## 9. Warnings

Warnings are for code that is accepted but could be better. There are two: a variable
that never changes and is not declared `fixed`, and a `forall` or `exists` that could
not be proved and is therefore tested with a loop each time the program gets there.
They are printed only when there are no errors: a program with errors shows only what
has to be fixed first. `--quiet` hides them.

## 10. Colour and JSON

`--color auto|always|never`. With `auto`, the default, colour is used only when the
messages go to a terminal, `NO_COLOR` is not set and `TERM` is not `dumb`. Colour marks
the kind and the marker; nothing is said by colour alone.

`--messages json` writes one JSON object per line instead of text:

| Key | Value |
|---|---|
| `kind` | `"error"` or `"warning"`; `"stopped"` for the line that says the limit of 20 errors was reached |
| `file`, `line`, `column` | The place. Line and column start at 1 and count characters. `""` and 0 for a message about the whole program. |
| `width` | The length of the `^` marker, in characters |
| `start`, `end` | The first and last column, on that line, of the whole expression the message is about (the `~` and `^` together). The marker's own columns when it is about one word. |
| `message` | The headline text |
| `lines` | The note and help lines, in order, each starting `note: ` or `help: ` |
| `notes` | The second places: objects with `file`, `line`, `column`, `width`, `start`, `end`, `message` |

## 11. In the compiler

The compiler prints through four functions (`src/util.c`):

```c
void error_at(Loc loc, const char *fmt, ...);
void warn_at(Loc loc, const char *fmt, ...);
void note_at(Loc loc, const char *fmt, ...);   // a second place, for the message before it
const char *near_help(void);                   // after near_start(name) and near_try(candidate)...
```

The formatted text of a message may hold several lines. The first is the headline; the
others start `help: ` or `note: ` and are printed under the source line:

```c
error_at(loc, "`%s` needs `%s`, but this is `%s`\nnote: it may be `none`\n"
              "help: test it against `none` first, or give a fallback with `??`", ...);
```

Keeping the whole message in one text is what makes a wording change cheap: it is a
change to one string.

**A body checked with the types of a call.** A function that leaves out its types is
checked once for each set of types it is called with (SPEC §5.5). An error in its body is
at the line that fails, which is where the fix usually is, and the reader also needs to
know which call chose the types. While a body is checked, `checking_fn` is the copy
being checked; `error_place` (`place_error` in `src/check_decl.c`) adds a note at each
call that led to the copy, `` `largest` is called here with `Point[]` ``, following the
calls back three times at most. When the body is in the standard library, the error is
moved to the program's call, with a note at the library's line: the reader cannot change
the library, and the call is what to change. A copy made to check a function that is
never called, with types that are not known, adds no notes, and an error that follows
from the missing types is not reported.

A search for the nearest name is `near_start(name)`, then one `near_try(candidate)` per
name that would have been accepted (the helpers in `src/check_near.c` offer whole
groups: the names in scope, the members of a type, the cases of a datatype), then
`near_help()`, which returns the help line or nothing and is placed at the end of the
message with `%s`.

The prover keeps a record of the last question its facts could not answer. When a proof
that must succeed fails, the record is turned into the three lines of §6
(`explain_missing` in `src/prove.c`).

**The extent of an expression.** A place in the syntax tree is one position: for
`a + b` it is the `+`. Instead of widening every place, the parser tells the printer,
for each expression of more than one token, its first and last token
(`span_note(place, first, last)`, called from `spanned` in `src/parser.c`). When a
message is printed for a place, the printer looks the place up and draws `~` from the
first token to the last, as far as they are on that line. The checker and the prover
know nothing of this: every message they already gave got the wider marker.

**Going on after a syntax error.** Each loop of the parser that reads a list of things
(the statements of a block, the arms of a `case`, the members of a type, the
declarations of a file) reads each one through `guarded`. A syntax error jumps back to
the innermost `guarded`, which calls `skip_item` to find where the next one starts
(the rules of §7) and lets the loop go on. `perr` reports and jumps; `psoft` reports
an error the parser can read past; both go through `vsay`, which is where an error
that follows from an earlier one is dropped.

**A stop.** Both code generators number the places that can stop and write one table
of them into the program (`cs_loc` in `runtime/csafe_rt.h`): file, line, column, the
line of source, the marker under it (`source_excerpt` in `src/util.c`, the same code
that draws the compiler's own markers) and the function the place is in. Every check
passes its number to the run-time library, and `cs_stopf` prints the report: the
generated code holds no text of its own. With `--trace`, a call to a function of the
program is wrapped in `CS_TRACE_IN(place)` and `CS_TRACE_OUT()` (in the native
generator, five instructions before the call and two after, in `do_call`), which keep
the newest 256 places in a ring; `cs_stop_rest` prints them. The arguments of a call
are worked out before its note is made, so a call among the arguments is not listed as
made from inside it. The report is written with `write`, piece by piece, without
locks or memory: the handler for running out of stack uses the same code.

The values of a failed condition are chosen once, for both generators, by
`stop_values` (`src/stop_values.c`). Each generator writes their reads after the failed
test, each followed by a call to `cs_note_val` (`csn_note_val` natively) with the label
and the type's text form; the run-time library keeps the note until the stop prints it.
Arithmetic calls `cs_stop_arith` with a code for the type and the operation (`arith_code`).

## 12. Tests

Messages are tested on their own:

- Every program in `tests/reject` has a `NAME.err` holding everything the compiler
  prints for it. The test passes when the expected error is given **and** the whole
  output is exactly that file.
- `tests/messages` holds 46 programs written to make mistakes on purpose, by kind
  (`names`, `types`, `declarations`, `cases`, `classes`, `strict`, `parallel`,
  `warnings`, `marker`, `extent`, 32 `syntax_*` and others), each with the expected
  output as text, and five also as JSON. Eleven of the `syntax_*` programs are about
  going on after an error: several errors in one file, a missing and an extra `}` in
  a function, a method and a type, a function inside a function, statements outside
  any function, mistakes in the characters.
- Recovery is also tested by breaking programs at random and counting the messages
  (§7).
- Every program in `tests/stop` must stop on the line marked `// STOP` with the stored
  first line. 64 of them also have a `NAME.err` holding the whole report: 56 ordinary
  stops, and eight built with `--trace` (a line `// FLAGS: --trace` in the
  program): calls through a method, a method of a parent class and a function value, a function that
  calls itself, a chain longer than the list shows, a `seq` read inside a parallel
  loop, a note of values before the calls, a spawned task, and threads that all wait. The `x_note_*` programs cover the values
  of §8: each kind of condition, each type a note shows, long and escaped text, `old(e)`,
  `result`, more than four values, and the operands of each arithmetic stop. The tests
  are run with both code generators, which must print the same report.
- Every file in `tests/test` with a `NAME.out` is run by `csafe test`, and everything it
  prints, the reports of failed tests included, must be exactly that file.
- After changing a message: `tests/update_messages.sh` rewrites the expected files,
  and the change is then read in `git diff` like any other. A wording that reads badly
  in the diff reads badly in the terminal.

## 13. What is still missing

- **Recovery is by statement, not inside one.** An error in the head of an `if`, a
  loop or a `case` skips its body, so a mistake in that body is found in the next run.
  An error in the head of a function skips the function.
- **A file with a mistake in its characters is not parsed**, so its syntax errors wait
  for the next run. Text that is not closed takes the rest of its line with it, and
  the brackets on that line with it; parsing on would report those.
- **After a syntax error nothing is checked** (§7). A run shows syntax errors or the
  other errors, not both.
- **A marker stays on one line.** An expression that runs over several lines is marked
  on the line of the place the message is at, not on the others.
- **A call is placed at its name**, so a message about the name (`there is no function
  named ...`) and a message about the call (`takes 1 argument, but 2 were given`) mark
  the same extent: `^` under the name, `~` under the arguments.
- **No error numbers.** There is no `csafe explain E0123` with a longer text per kind
  of mistake. The help lines carry what such a text would say first.
- **No machine-applicable fixes.** The JSON form says what to write in words; it does
  not give an edit an editor could apply.
- **Examples for failed proofs** cover goals that are comparisons between sums of
  variables, lengths and fields. For a goal inside a `forall`, or one that depends on
  more than five variables, the message says what could not be shown without an example.
- **A stop shows plain values only.** The note of a failed condition leaves out what a
  call or an index would give (`first(xs)`, `xs[i]`), and lists, maps and objects. Showing
  them would mean running code again on the way to the stop.
- **The calls are listed only with `--trace`.** A program built without it says how to
  get them; it cannot say them. Listing them at no cost would need the generated code
  to carry a table from return addresses to places, which the native generator could
  write and the C path could not.
