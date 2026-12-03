# Error messages

How CSafe's compilers report mistakes: what a message contains, the rules its text
follows, and how the messages are kept from getting worse. The specification's
requirements are in [SPEC.md §17.2](../SPEC.md#172-messages); this document is for the
people who write and change the messages.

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
| Source line and marker | Where. The marker covers the whole word, number, text or operator. Columns count characters, so the marker stays in place after `é` and after tabs. |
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
           |              ^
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

When a variable, function, type, field, method, enum case, module, or member of a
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
  of an enum value gets a pointer to `case`.

## 5. Habits from other languages

The parser stops at the first thing it cannot read. Before reporting, it looks at the
words around that place for a habit it knows:

| Written | Help |
|---|---|
| `if (x = 5)` | `=` gives a variable a value and is a statement of its own; to compare two values, write `==` |
| `a and b`, `a or b`, `not a` | written `&&`, `\|\|`, `!` |
| `elif`, `elsif`, `elseif` | write `else if` |
| `new P()` | there is no `new`: a value is created with `Name{field: value}` or `Name(arguments)` |
| `let x = 5;`, `auto x = 5;` | a variable starts with its type, or with `var` to take the type from the value |
| `const int x`, `final int x` | a variable that never changes is declared `fixed` |
| `def f(x)`, `fn`, `func`, `function` | a function starts with the type it returns |
| `switch (x)`, `match (x)` | choosing between cases is written `case (value) { \| pattern => ... }` |
| `int j = i++;` | `++` is a statement of its own and gives no value |
| `for (x in xs)` | going through a list is written without parentheses |
| `flaot x = 3.0;` | did you mean `float`? |
| `retunr 7;`, `strcut P {`, `whlie (x)` | did you mean `return`? (`struct`, `while`): a reserved word with a slip in it, where a statement or declaration starts |
| `money x = 3;` | if `money` is meant as a type: a type is built in, like `int`, or its name starts with a capital letter |
| `int Count = 0;` | the name `Count` must start with a lowercase letter; only types and enum cases are capitalized |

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

## 7. Warnings

Warnings are for code that is accepted but could be better. There are two: a variable
that never changes and is not declared `fixed`, and a `forall` or `exists` that could
not be proved and is therefore tested with a loop each time the program gets there.
They are printed only when there are no errors: a program with errors shows only what
has to be fixed first. `--quiet` hides them.

## 8. Colour and JSON

`--color auto|always|never`. With `auto`, the default, colour is used only when the
messages go to a terminal, `NO_COLOR` is not set and `TERM` is not `dumb`. Colour marks
the kind and the marker; nothing is said by colour alone.

`--messages json` writes one JSON object per line instead of text:

| Key | Value |
|---|---|
| `kind` | `"error"` or `"warning"`; `"stopped"` for the line that says the limit of 20 errors was reached |
| `file`, `line`, `column` | The place. Line and column start at 1 and count characters. `""` and 0 for a message about the whole program. |
| `width` | The length of the marker, in characters |
| `message` | The headline text |
| `lines` | The note and help lines, in order, each starting `note: ` or `help: ` |
| `notes` | The second places: objects with `file`, `line`, `column`, `width`, `message` |

## 9. In the compilers

Both compilers print through the same four functions (`src/util.c`, `asm/util.asm`):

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
change to one string in the C compiler and the same string in the assembly one.

A search for the nearest name is `near_start(name)`, then one `near_try(candidate)` per
name that would have been accepted (the helpers in `src/check_near.c` offer whole
groups: the names in scope, the members of a type, the cases of an enum), then
`near_help()`, which returns the help line or nothing and is placed at the end of the
message with `%s`.

The prover keeps a record of the last question its facts could not answer. When a proof
that must succeed fails, the record is turned into the three lines of §6
(`explain_missing` in `src/prove.c`).

## 10. Tests

Messages are part of what the two compilers must agree on, byte for byte, and they are
tested on their own:

- Every program in `tests/reject` has a `NAME.err` holding everything the compiler
  prints for it. The test passes when the expected error is given **and** the whole
  output is exactly that file.
- `tests/messages` holds 33 programs written to make mistakes on purpose, by kind
  (`names`, `types`, `declarations`, `cases`, `classes`, `strict`, `parallel`,
  `warnings`, `marker`, 20 `syntax_*` and others), each with the expected output as
  text, and three also as JSON.
- After changing a message: `tests/update_messages.sh` rewrites the expected files
  from the C compiler, and the change is then read in `git diff` like any other. A
  wording that reads badly in the diff reads badly in the terminal.

## 11. What is still missing

- **One syntax error per run.** The parser does not recover, so the second missing
  bracket is found only after the first is fixed. Recovery at statement boundaries
  would be the next step; it must not produce follow-on errors, which is why it was
  not done hastily.
- **No error numbers.** There is no `csafe explain E0123` with a longer text per kind
  of mistake. The help lines carry what such a text would say first.
- **Markers cover one word.** A whole expression (`a + b * c`) is marked at its
  operator, not underlined from end to end; the syntax tree keeps only where each node
  starts.
- **No machine-applicable fixes.** The JSON form says what to write in words; it does
  not give an edit an editor could apply.
- **Examples for failed proofs** cover goals that are comparisons between sums of
  variables, lengths and fields. For a goal inside a `forall`, or one that depends on
  more than five variables, the message says what could not be shown without an example.
