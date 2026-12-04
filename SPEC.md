# CSafe Language Specification

**Draft 0.1.** This document describes what the compiler is built to do. [docs/STATUS.md](docs/STATUS.md) lists what is implemented today, what is not, and what is planned. Sections marked *provisional* are designed in outline.

## Contents

1. [What CSafe is](#1-what-csafe-is)
2. [A first look](#2-a-first-look)
3. [Source text](#3-source-text)
4. [Types](#4-types)
5. [Your own types](#5-your-own-types)
6. [Variables and scope](#6-variables-and-scope)
7. [Functions](#7-functions)
8. [Statements](#8-statements)
9. [Expressions](#9-expressions)
10. [Patterns](#10-patterns)
11. [Safety](#11-safety)
12. [Memory](#12-memory)
13. [Parallel code](#13-parallel-code)
14. [Modules](#14-modules)
15. [Foreign code](#15-foreign-code-provisional)
16. [Standard library](#16-standard-library-provisional)
17. [The compilers](#17-the-compilers)
18. [Grammar](#18-grammar)
19. [Build stages](#19-build-stages)
20. [Decisions to review](#20-decisions-to-review)
21. [Not in version 1](#21-not-in-version-1)

---

## 1. What CSafe is

CSafe is a programming language that looks like C, cannot corrupt memory, and aims to run close to the speed of C++.

Its goals, in priority order:

1. **Safe.** No CSafe code can corrupt memory or contain a data race.
2. **Does not get in the way.** Whatever the compiler cannot prove safe is tested while the program runs. It is not rejected, unless you ask for that with `strict`.
3. **Fast.** Whatever the compiler does prove safe costs nothing at run time.
4. **Looks like C**, without the parts of C that exist for historical reasons.

### 1.1 The guarantee

A CSafe program that imports no foreign code can only ever do one of three things:

- run as this document describes,
- stop cleanly with a message (see [11.8](#118-stops)), or
- keep running forever.

It can never:

- read or write outside a list, string or other block of memory,
- use memory after it has been released, or release it twice,
- read a variable or field that has not been given a value,
- use "nothing" as if it were a value,
- have two parallel tasks or threads write the same place, or one write what another reads,
- do anything whose result this document does not define.

### 1.2 What is not guaranteed

- **Doing what you meant.** The compiler proves the absence of the failures above, and any contracts you write. It cannot know your intent beyond that.
- **Finishing.** Loops and recursion may run forever unless you ask for a termination proof ([11.3](#113-contracts)).
- **Not stopping.** A failed run-time check, running out of memory, or running out of stack all stop the program cleanly.
- **No leaks.** Objects that refer to each other in a cycle are not released unless one link is `weak` ([12.3](#123-cycles)).
- **No deadlocks.** Two tasks can wait on each other's locks forever. Threads that all wait in `join`, `send` or `receive` are found, and the program stops ([13.8](#138-threads-that-wait-for-each-other)).
- **Foreign code.** Python, C++ and C libraries cannot be checked. A program that imports them is only as safe as they are.
- **A correct compiler.** The compiler itself can have bugs. Section [11.10](#1110-checking-the-prover) describes how it is cross-checked.

### 1.3 Words used in this document

| Word | Meaning |
|---|---|
| error | The compiler refuses to build the program. |
| warning | The compiler builds the program and reports something that looks wrong. |
| stop | The running program prints where and why, then exits. Memory is never damaged first. |
| obligation | A condition that must be true for an operation to be safe, such as "this index is inside the list". |
| proved | The compiler has shown an obligation is always true, so nothing is tested at run time. |
| checked | The compiler could not prove an obligation, so the program tests it while running and stops if it is false. |
| foreign code | Code not written in CSafe: Python packages, C++ libraries, C libraries. |
| stage N | The build stage in which a feature arrives ([19](#19-build-stages)). |

---

## 2. A first look

```
struct Point {
    int x;
    int y;
}

datatype Shape {
    Circle(float r),
    Rect(float w, float h)
}

float area(Shape s) {
    | Circle(r)  => return 3.14159 * r * r;
    | Rect(w, h) => return w * h;
}

int add_up(int[] xs, int total) {
    | ([], _)          => return total;
    | ([x, ..rest], _) => tail return add_up(rest, total + x);
}

int main() {
    fixed Shape[] shapes = [Circle(1.0), Rect(2.0, 3.0)];
    float total = 0.0;

    for s in shapes {
        total += area(s);
    }

    fixed big = [area(s) for s in shapes if area(s) > 4.0];

    fixed string label;
    case (len(big)) {
        | 0 => label = "none";
        | 1 => label = "one";
        | _ => label = "several";
    }

    print("{label}, total {total}, sum {add_up([1, 2, 3], 0)}");
    return 0;
}
```

---

## 3. Source text

### 3.1 Files

Source files are UTF-8 text with the extension `.csafe`. Each file is one module ([14](#14-modules)).

### 3.2 Comments

```
// to the end of the line

/* between the markers,
   /* and these can nest */
   across lines */

/// says what the declaration under it is for
```

Lines that start with `///` just before a declaration, or before a field, constructor or method of a type, are its documentation, which `csafe doc` prints ([17.7](#177-documentation-comments)). `////` starts an ordinary comment. Anywhere else, `///` is an ordinary comment too.

### 3.3 Names

- A name is made of letters, digits and `_`, and does not start with a digit.
- Names of types and datatype cases start with a capital letter: `Point`, `Circle`.
- Every other name starts with a lowercase letter or `_`: `total`, `add_up`, `_tmp`.
- The compiler enforces this. It is how a pattern tells `Circle` (a case to match) from `r` (a new variable), and how the compiler tells a declaration from an expression.
- The built-in type names (`int`, `string`, `map`, and so on) are lowercase reserved words.

### 3.4 Reserved words

```
as        assert    bool      break     byte      case      char
check     class     continue  datatype  decreases else      ensures
exists    false     fixed     float     for       forall    give
if        import    in        int       invariant is        lock
map       none      override  parallel  private   ptr       reduce
ref       requires  return    seq       set       spawn     strict
string    struct    super     tail      this      true      try
using     var       void      weak      where     while
i8  i16  i32  i64  u8  u16  u32  u64  f32  f64
```

`from`, `python`, `c`, `cpp`, `link`, `old`, `result`, `test`, `stops`, `to`, `step`, `with`, `or`, `type` and `value` are special only in the places this document says so, and are ordinary names elsewhere. (`to` and `step` are words of a range only after its start and after its end, where no name can stand ([4.8](#48-ranges)), so `int to = 3;` and `for i in 0 to to` are fine. `from` starts `give from xs;` ([7.6](#76-generators)) and `xs[from a]` ([4.4](#44-lists)) only when a name, a number, a text or `this` follows it. `or` joins two types, as in `int or string` ([5.7](#57-errors-as-values)); between two values it is written `||`. `test` starts a test only at the top level of a file and followed by text ([17.6](#176-tests-in-the-language)); `type` starts a named type only at the top level of a file, and `value` is special only in the condition of one ([5.6](#56-named-types-and-types-with-a-condition)).)

A reserved word cannot be the name of a variable, parameter, field or function. A reserved word may be used as a member name after a `.`, so `xs.map(f)` and `s.set(1)` are fine. A type may also declare a method named `set`, which `m[k] = v` calls ([5.8](#58-operators-for-your-own-types)), or `map`, the name lists, optionals and `T or E` use for applying a function to what they hold. Inside the type such a method is called as `this.set(k, v)` or `this.map(f)`.

### 3.5 Literals

| Kind | Examples | Notes |
|---|---|---|
| Whole number | `42`, `1_000_000`, `0xFF`, `0b1010` | `_` may separate digits. Type `int`, or a sized type when one is expected and the value fits. |
| Decimal number | `3.14`, `1e9`, `2.5e-3` | Type `float`. |
| Truth value | `true`, `false` | |
| Character | `'a'`, `'\n'`, `'é'` | Type `char`. |
| Text | `"hello"`, `"total: {n}"` | `{expression}` inserts a value ([9.6](#96-text-with-values-in-it)). |
| Text on several lines | `"""` ... `"""` | See below. |
| Raw text | `r"\d+"`, `r"""` ... `"""` | `\` and `{` mean themselves. |
| Nothing | `none` | Only for `T?` types. |
| List | `[1, 2, 3]`, `[]` | |
| Map | `{"ada": 36, "alan": 41}` | |
| Set | `{1, 2, 3}` | |
| Tuple | `(1, "a")` | |

Escapes inside text and characters: `\n`, `\t`, `\r`, `\\`, `\"`, `\'`, `\{`, `\}`, `\0`, `\xNN`, `\u{NNNN}`. `\{` and `\}` are braces themselves, so `"\{\"a\": 1\}"` is the text `{"a": 1}`.

**Text on several lines** starts with `"""` at the end of a line and ends with `"""`.

```
fixed letter = """
    Dear {name},
      you have {n} new messages.
    """;
```

- The text starts on the line after the opening `"""`. Nothing but blanks may follow the opening `"""` on its line.
- The indentation that all the lines share is removed. The line of the closing `"""` counts too, so moving it left keeps more indentation. Lines with only blanks do not count, and become empty.
- When the closing `"""` is on a line of its own, the text ends with the last line before it, without a line end. `letter` above is two lines, the second starting with two spaces.
- Escapes and `{expression}` work as in ordinary text. A `{expression}` is on one line.

Text may also be written between `"""` on one line, as in `"""say "hi" to {name}"""`. It is then taken as it is, and may hold a `"`. It ends at the first `"""`, which must be on the same line.

**Raw text** starts with `r`: `r"..."`, `r"""..."""` on one line, or `r"""` on several lines `"""`. Inside it, `\` and `{` mean themselves: there are no escapes and no values put in. Otherwise the rules are those of the same form without the `r`. Raw text is for regular expressions, Windows paths and samples of JSON: `r"^\d+(\.\d*)?$"`, `r"""{"a": [1, 2]}"""`.

`[]` and `{}` take their type from where they are used. If nothing says what type they are, it is an error.

### 3.6 Semicolons and braces

- Every simple statement and every field declaration ends with `;`.
- A closing `}` never needs a `;`. One is accepted after a `struct`, `class` or `datatype`, for people with the C habit.
- The bodies of functions, `if`, `else`, `while`, `for` and `case` are always in `{ }`, even when they hold one statement.

---

## 4. Types

Every expression has one type, known when the program is compiled. In this document `T`, `K`, `V`, `A` and `B` stand for "any type"; a program writes the type itself, or leaves it out ([5.5](#55-types-worked-out)).

### 4.1 Built-in types

| Type | Holds | Example |
|---|---|---|
| `int` | Whole number, 64-bit, signed | `42` |
| `float` | Decimal number, 64-bit | `3.14` |
| `bool` | `true` or `false` | `true` |
| `string` | Text. Cannot be modified in place. | `"hello"` |
| `char` | One character (a Unicode code point) | `'a'` |
| `byte` | Whole number from 0 to 255: the unit raw file and network data is made of | |
| `T[]` | List of `T`, which can grow | `[1, 2, 3]` |
| `T[N]` | Array: exactly `N` values of `T`, stored in place ([4.4.1](#441-arrays)) | `float[3]` |
| `map[K, V]` | Lookup table from keys to values | `{"ada": 36}` |
| `set[T]` | Collection with no duplicates | `{1, 2, 3}` |
| `(A, B)` | Tuple: a fixed group of values, possibly of different types | `(1, "a")` |
| `T?` | Either a `T` or `none` | |
| `T or E` | Either a value `Ok(v)` of `T` or an error `Err(e)` of `E` ([5.7](#57-errors-as-values)) | `Ok(42)` |
| `A => B` | Function value taking an `A` and giving a `B` | `x => x * 2` |
| `seq[T]` | Values produced one at a time ([7.6](#76-generators)) | |
| `void` | No value. Only allowed as a return type. | |

Sized number types exist for raw data and foreign code: `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64` (signed and unsigned whole numbers of that many bits) and `f32`, `f64`. `int` is another name for `i64`, `float` for `f64`, and `byte` for `u8`.

### 4.2 Numbers

**Arithmetic.** `+ - * / %` work on two numbers of the same type and give that type.

- `7 / 2` is `3`: dividing whole numbers drops the fraction, rounding toward zero, as in C.
- `7 % 2` is `1`. The sign of the result follows the left side, as in C.
- When one side is a whole number and the other a `float`, the whole number is converted and the result is a `float`: `7 / 2.0` is `3.5`.

**Overflow.** A whole-number result that does not fit its type is an obligation ([11](#11-safety)): proved impossible, or checked and stopped. It never silently wraps around. When wrapping is what you want, for example in a hash function, use `+%`, `-%` and `*%`.

**Decimal numbers** follow the IEEE 754 standard. They never stop the program: dividing by zero gives infinity or "not a number".

**Mixing sizes.** Both sides of an operator must have the same type after the automatic conversions below. A literal takes the type of the other side when it fits, so `b + 10` works for a `byte` `b`.

**Conversions that happen by themselves** are only the ones that cannot go wrong:

- a smaller whole-number type to a larger one that holds all its values (`i32` to `int`, `byte` to `int`),
- `f32` to `float`,
- any whole number to `float`. As in C, an `int` beyond 2^53 loses its lowest digits.

**Conversions you write** look like function calls. Each has an obligation that the value fits.

| Call | Does |
|---|---|
| `int(f)` | Drops the fraction of a `float`. Obligation: finite and in range. |
| `i32(n)`, `byte(n)`, and the other sized types | Obligation: `n` fits in the target. |
| `float(n)` | Whole number to `float`. |
| `char(n)`, `int(c)` | Between a character and its code number. Obligation for `char(n)`: `n` is a valid code. |
| `string(x)` | The text form of any printable value. |
| `parse_int(s)`, `parse_float(s)` | Text to number. Gives `int?` or `float?`: `none` if the text is not a number. |

### 4.3 Text

A `string` is text stored as UTF-8. A string cannot be modified in place; operations give new strings.

- `len(s)` is the number of **bytes**. For plain English text this equals the number of characters.
- `s[i]` is the `byte` at position `i`.
- `s[a to b]` is the part from byte `a` up to but not including byte `b`, and `s[from a]` the part from byte `a` to the end. Obligation: both ends are in range and fall between characters, never inside one.
- `for c in s` goes through the **characters**, each a `char`.
- `a + b` joins two strings. `==` and `<` compare them. Building text piece by piece with `s = s + t` or `s += t` costs, over the whole loop, about the length of the result: when nothing else uses the storage of `s`, `t` is added to it in place ([12.2](#122-cheap-copies)).
- `s * n` is `s` repeated `n` times, the same as `s.repeat(n)`: `"-" * 3` is `"---"`. A negative `n` is a stop.
- `s.char_at(i)` is the `char` that starts at byte `i`. Obligation: `0 <= i < len(s)`. A byte inside a character is a stop.
- `"ab" in s` tests whether `s` contains `"ab"`.

### 4.4 Lists

A `T[]` is an ordered, growable list. Positions start at 0.

| Operation | Does | Obligation |
|---|---|---|
| `len(xs)` | Number of elements | |
| `xs[i]` | Element at position `i` | `0 <= i < len(xs)` |
| `xs[-1]`, `xs[-2]` | Last element, second to last. Only with a literal number. | List is long enough |
| `xs[a to b]` | The elements from `a` up to but not including `b` | `0 <= a <= b <= len(xs)` |
| `xs[from a]` | The elements from `a` to the end: `xs[a to len(xs)]` | `0 <= a <= len(xs)` |
| `xs[i] = v;` | Replace an element | `0 <= i < len(xs)` |
| `xs.push(v);` | Add to the end | |
| `xs.pop()` | Remove and give the last element | List is not empty |
| `xs + ys` | A new list: `xs` followed by `ys` | |
| `xs * n` | A new list: `xs` repeated `n` times. `[0] * 5` is five zeros. | `n >= 0` |
| `v in xs` | Whether `v` is an element | |
| `xs == ys` | Same length and equal elements | |

**Slices.** A slice is a range in the brackets: `xs[a to b]` ([4.8](#48-ranges)). One that goes to the end is written `xs[from a]`, which saves writing the list a second time, as in `xs[a to len(xs)]`, and works where the list is not a variable, as in `f(x)[from 1]`. One that starts at the beginning needs no form of its own: it is `xs[0 to b]`. `from` is that word only right after the `[` and followed by a name, a number, a text or `this`, as in `give from` ([7.6](#76-generators)); `xs[from]` and `xs[from + 1]` index with a variable named `from`. A slice has no step.

More operations are in the standard library ([16](#16-standard-library-provisional)).

### 4.4.1 Arrays

A `T[N]` is an array: exactly `N` values of type `T`. The length is part of the type. `float[3]` and `float[4]` are different types, and neither is a `float[]`.

```
float[3] v = [1.0, 2.0, 3.0];
float[16] m = [0.0] * 16;                           // sixteen zeros
int[5] squares = [i * i for i in 0 to 5];

fixed int rows = 4;
fixed int cols = 3;
float[rows][cols] table = [[0.0] * cols] * rows;    // 4 rows of 3
table[3][2] = 1.5;                                  // row 3, column 2
```

**The length.** `N` is a whole number, or the name of a `fixed` global whose value is known when compiling: a whole number, or `+`, `-`, `*`, `/`, `%` of whole numbers and of other such globals. A local, a parameter or a global that can change is an error. So is a length below 1 (a list can be empty; an array cannot), and so is an array that would take more than a gigabyte.

**More dimensions.** The lengths are read in the order of the indexes. `float[4][3] m` is 4 rows of 3: `m[i]` is a `float[3]` for `0 <= i < 4`, and `m[i][j]` is a `float` for `0 <= j < 3`. `[]` and `[N]` mix by the same rule: `float[3][]` is an array of 3 lists, and `float[][3]` is a list of `float[3]`. With `?`, `int?[4]` is 4 values that may each be `none`, and `int[4]?` is an array or `none`.

**Stored in place.** An array is a value ([4.10](#410-values-and-shared-objects)). Its elements lie one after the other inside whatever holds it: the local variable, the field of a struct or class, the element of a list, the outer array. Nothing is allocated and no length is stored. Assigning or passing an array copies its elements. A `ref` parameter takes it without a copy and may change it ([7.2](#72-parameters)); that is the way to pass a big one.

A local array lives on the stack. One that does not fit stops the program with `out of stack` ([11.8](#118-stops)); the stack is usually 8 megabytes. A bigger table belongs in a field of a class instance or in a list, as in `float[][1000]`.

**Elements.** An array holds any type a list holds: numbers, text, lists, structs, datatypes, class instances, maybe-nothing values, other arrays. A struct cannot hold an array of itself.

| Operation | Does | Obligation |
|---|---|---|
| `len(a)` | `N`. Known when compiling. | |
| `a[i]`, `a[i] = v;` | Read or replace an element | `0 <= i < N` |
| `a[-1]`, `a[-2]` | Last element, second to last. Only with a literal number. | Decided when compiling |
| `a == b`, `a != b`, `a < b` | Compare element by element. Both have the same type. | |
| `v in a` | Whether `v` is an element | |
| `for x in a`, `for i, x in a`, `for ref x in a` | Go through the elements ([8.4](#84-for)) | |
| `a[lo to hi]` | A list of those elements | `0 <= lo <= hi <= N` |
| `list(a)` | A list of all the elements | |
| `T[N](xs)` | An array made from the list `xs`. Stops unless `len(xs) == N`. | |

**Indexes.** An index known when compiling is decided then: a literal, a `fixed` global, or `+`, `-`, `*` of those. Inside the array it costs nothing; outside it is an error. Any other index is an obligation ([11.1](#111-obligations)) with the length a known number, so `for i in 0 to len(a)` and `for i in 0 to rows` prove theirs without a `requires`.

```
float[3] v = [1.0, 2.0, 3.0];
print(v[3]);        // error: index 3 is out of range for `float[3]`
```

**Making one.** An array is made where an array type is expected: a declaration with its type, an argument, a field, a `return`, the other side of `==`.

- A list written out, with exactly `N` elements: `[1.0, 2.0, 3.0]`.
- A fill: `[0.0] * 16`, or `[1, 2] * 8`. The count is known when compiling. Each element is worked out once and then copied. Fills nest: `[[0.0] * cols] * rows`.
- A comprehension with one `for` and no `if`, over a range between two known numbers or over an array: `[i * i for i in 0 to 5]`.

A wrong count is an error. Without an expected array type, `[1, 2, 3]` is a list, so `var a = [1, 2, 3];` declares a list. An array gets its first value as a whole ([6.6](#66-assigned-before-use)): after `int[3] a;`, the statement `a[0] = 1;` is an error.

**Arrays and lists.** Neither becomes the other by itself. `list(a)` or a slice gives a list. `T[N](xs)` gives an array from a list. It tests the length when the program runs, as a `check` would ([8.7](#87-assert-and-check)); a failure is a stop ([11.8](#118-stops)). An array has no methods, because its length never changes: make a list first, as in `var ys = list(a); ys.sort();`.

```
int[] xs = numbers();
int[3] all = int[3](xs);                // stops unless len(xs) == 3
int[3] first = int[3](xs[0 to 3]);      // the first three; the slice needs len(xs) >= 3
```

**With the rest of the language.** An array prints like a list. It can be a map key or a set element when its elements can ([4.5](#45-maps-and-sets)). A pattern `[p, q, r]` takes it apart ([10.1](#101-kinds-of-pattern)). It can be a type argument of a library type, as in `map[string, float[3]]`. A function that leaves out the type of a parameter takes arrays of any length, with one copy for each length ([5.5](#55-types-worked-out)).

### 4.5 Maps and sets

A `map[K, V]` looks values up by key. A `set[T]` holds values with no duplicates. Keys and set elements can be numbers, `bool`, `char`, `string`, and tuples, structs, datatypes or arrays built from those.

| Operation | Does | Obligation |
|---|---|---|
| `m[k]` | The value for `k`, when it is read | `k in m` |
| `m.get(k)` | The value for `k` as a `V?`: `none` if absent | |
| `m[k] = v;` | Add or replace | |
| `m[k] += v;`, `m[k]++;`, `m[k].push(x);`, `m[k].f = v;`, `ref m[k]`, ... | Change the value for `k`; a missing `k` first gets the empty `V` | |
| `m.remove(k);` | Remove if present | |
| `k in m`, `v in s` | Whether present | |
| `len(m)`, `len(s)` | Number of entries | |
| `s.add(v);`, `s.remove(v);` | Add or remove a set element | |
| `m.keys()`, `m.values()`, `m.items()` | Lists of the keys, the values, and the pairs `(k, v)` | |
| `s.items()` | A list of the elements | |

Going through a map or set with `for`, and the lists that `keys()`, `values()` and `items()` give, visit entries in the order they were first added; a new value for a key keeps the key's place. The order is the same on every run.

**Reading and changing.** `m[k]` that is read stops when `k` is missing ([11.8](#118-stops)). `m[k]` that is changed does not: a missing `k` is first added with the *empty value* of `V`, and then the change is made to it.

```
map[string, int] counts = {};
for w in words { counts[w] += 1; }        // a new word starts from 0

map[string, string[]] by_town = {};
by_town[p.town].push(p.name);             // a new town starts from []

map[int, map[int, int]] grid = {};
grid[r][c] = 1;                           // a new row starts from {}

print(counts["zebra"]);                   // a read: stops if "zebra" is missing
```

A change is anything that changes the value in place through `m[k]`, to any depth:

- a compound assignment (`+=` `-=` `*=` `/=` `%=` `&=` `|=` `^=` `<<=` `>>=`, also `+=` on text and lists), `++` and `--`;
- a method that changes its value: `push`, `insert`, `remove`, `sort`, `add`, `clear` and the others on lists, sets and maps, and a method of a struct that changes a field;
- an assignment to a part: `m[k].field = v`, `m[k].0 = v`, `m[k][i] = v`, `grid[r][c] = v`, where each `[...]` of a map adds its own key;
- `ref m[k]` passed to a function, and `for ref x in m[k]`.

`m[k] = v` itself is unchanged: it adds or replaces, and needs no empty value. A part that is read, as in `print(m[k].name)` or `m[k][i] + 1`, is a read, and stops when `k` is missing; so does `m[k][i] = v` when the list that `m[k]` adds is too short for `i`.

| Type | Empty value |
|---|---|
| numbers, `char` | `0`, `0.0`, `'\0'` |
| `bool` | `false` |
| `string` | `""` |
| `T[]`, `map[K, V]`, `set[T]` | `[]`, `{}`, `{}` |
| `T?` | `none`, whatever `T` is |
| tuple, `T[N]` | the empty value of each part |
| struct | each field with a default ([5.1](#51-structs)) takes it; each other field takes its empty value |
| type with a condition ([5.6](#56-named-types-and-types-with-a-condition)) | the empty value of its type, when it meets the condition |

**No empty value.** A class, a datatype, a function, a `seq`, a range, a `Mutex`, an `Atomic`, a `Task`, a `Channel`, a `Py` and a foreign type have none: an object exists only where the program makes one, and no case of a datatype is more empty than the others. Nor does a struct, tuple or array that holds one of these outside a `?` and without a default, nor a struct whose default for a field calls a function or makes an object, since filling in a missing key does not run code of the program. Changing `m[k]` of such a `V` is an error, which names the part that has no empty value. Give the entry a whole value with `=` instead, or take a copy, change it and store it back: `var l = lights[k]; next(ref l); lights[k] = l;`, where reading `lights[k]` stops if the key is missing.

**A type with a condition.** The empty value is the empty value of its type, and the compiler works out the condition on it while compiling, because it is the same value every time. If the condition holds, the empty value is used with no test when the program runs: for `type Index = int where value >= 0`, `idx[k] += 1` adds `0`. If the condition is false, as `value > 0` is for `0`, or the compiler cannot work it out, as when it calls a function, changing `m[k]` is an error, with the help above. A test when the program runs would stop every first change of a missing key, which is the stop this rule removes.

The empty value is made only when `k` is missing, and making it changes nothing and calls nothing. A type of the program that has a `get` method ([5.8](#58-operators-for-your-own-types)) is not a map: `m[k]` on it is always `m.get(k)`, and it gets no empty value.

### 4.6 Tuples

A tuple groups a fixed number of values. It is mainly for returning several values from a function.

```
(int, int) div_mod(int a, int b) requires b != 0 {
    return (a / b, a % b);
}

var (q, r) = div_mod(17, 5);   // q is 3, r is 2
```

`t.0`, `t.1` and so on give the parts by position, and they chain: `t.1.0` is part 0 of part 1.

### 4.7 Maybe-nothing types

`T?` holds either a `T` or `none`. There is no null in CSafe: a plain `T` always holds a real value.

A `T?` cannot be used where a `T` is needed. Inside code where the compiler knows it is not `none`, its type becomes `T`:

```
int? found = ages.get("ada");

if (found != none) {
    print(found + 1);          // found is an int here
}

int age = found ?? 0;          // the value, or 0 if it is none

check (found != none);         // stops here if it is none
print(found + 1);              // found is an int from here on
```

This narrowing happens after `if`, `while`, `case`, `check`, `assert` and `requires`.

An optional has two methods. They can be called on it whether or not it holds a value; where it is known to hold one, it is a `T` and has the methods of `T` instead.

| Method | Gives |
|---|---|
| `x.map(f)` | `f` applied to the value, or `none`: a `U?` for `f` of type `T => U` |
| `x.ok_or(error)` | `Ok` with the value, or `Err(error)`: a `T or E` ([5.7](#57-errors-as-values)) |

```
fixed age = ages.get("ada").map(a => a + 1) ?? 0;
fixed n = try parse_int(text).ok_or("not a number: {text}");
```

`x ?? fallback` is the value or the fallback; there is no method for it.

What is known about a variable from a test ends when the variable may have been given a new value: by an assignment, by passing it with `ref` (also later in the same condition), or by a loop, `lock` or `parallel` body that does either.

### 4.8 Ranges

`a to b` is the whole numbers from `a` up to **but not including** `b`. This is the same everywhere: in `for`, in slices, in patterns and in `in` tests.

```
for i in 0 to len(xs) { ... }
if (i in 0 to len(xs)) { ... }
```

`to` binds more loosely than arithmetic and the bit operators, and more tightly than comparisons ([9.1](#91-operators)): `0 to n - 1` is `0 to (n - 1)`, and `i in 0 to n` tests `i` against the range. `to` is a word only here, after the start of a range; elsewhere it is an ordinary name.

**A step.** In `for`, a range may have a step after the word `step`: `a to b step s` goes `a`, `a + s`, `a + 2s`, and so on, and stops before it reaches or passes `b`. With a negative step it counts down, and the end is again left out, as in `a to b`:

```
for i in 0 to 10 step 2 { ... }               // 0, 2, 4, 6, 8
for i in 10 to 0 step -1 { ... }              // 10, 9, ..., 1
for i in len(xs) - 1 to -1 step -1 { ... }    // the positions of xs, last first
```

- When the start is already at or past the end, in the direction of the step, there are no passes.
- The step is never 0. A literal 0 is an error; any other step is an obligation, like a divisor ([11.1](#111-obligations)).
- The last step never overflows: a range that ends near the largest `int` stops there.
- The loop variable stays between the start and the end, and the compiler knows it, so `xs[i]` in such a loop is proved as in a loop without a step.
- A step works in every `for` over a range: loops, comprehensions and `parallel for`. A slice, a pattern and an `in` test have no step.
- Like `to`, `step` is a word only here, after the end of a range: `for i in 0 to n step step` steps by a variable named `step`.

### 4.9 Function values

Functions are values. The type of a function value is written with `=>`:

| Type | Meaning |
|---|---|
| `int => int` | Takes an `int`, gives an `int` |
| `(int, int) => bool` | Takes two `int`s, gives a `bool` |
| `() => void` | Takes nothing, gives nothing |

In a declaration, a function type goes in parentheses: `(int => int) next`.

### 4.10 Values and shared objects

This rule decides what assignment and passing to a function mean.

- **Everything except a class instance is a value.** Assigning it or passing it gives the receiver its own independent copy. That covers numbers, text, lists, arrays, maps, sets, tuples, structs and datatypes.
- **A class instance is a shared object.** Assigning it or passing it gives the receiver another reference to the same object.

```
int[] a = [1, 2, 3];
int[] b = a;            // b is its own list
b.push(4);              // a is still [1, 2, 3]

Account p = Account{owner: "ada"};
Account q = p;          // p and q are the same account
q.deposit(5);           // p.balance is now 5
```

Copies are cheap. The storage is shared behind the scenes and only really copied if one side changes it ([12](#12-memory)). An array is the exception: it has no storage of its own to share, so copying it copies its `N` elements ([4.4.1](#441-arrays)).

This rule is what makes proofs and parallel code tractable: a list can only change through its own name.

---

## 5. Your own types

### 5.1 Structs

A struct groups named fields into one value.

```
struct Point {
    int x;
    int y = 0;                     // default value

    float distance_to(Point other) {
        fixed dx = float(x - other.x);
        fixed dy = float(y - other.y);
        return math.sqrt(dx * dx + dy * dy);
    }
}

Point p = Point{x: 3, y: 4};
Point q = Point{x: 1};             // y takes its default
p.x = 10;
```

- A struct is a value ([4.10](#410-values-and-shared-objects)).
- Creating one names every field that has no default.
- `==` compares field by field.
- A struct can contain functions (methods). Inside them the fields are used by name.
- A method that changes a field can only be called on a variable that is allowed to change.
- A struct cannot contain itself directly, since it would have infinite size. Use a list, a `T?` of a class, or a datatype.

**Changed copies.** `p with { x = 3, y = p.y + 1 }` is a copy of the struct value `p` with some fields changed. The other fields keep `p`'s values, and `p` itself does not change.

```
fixed q = p with { x = 3, y = p.y + 1 };
fixed l2 = l with { to = l.to with { y = 0 } };
```

- The value before `with` can be any struct value: a variable (`fixed` ones too), a field, a call or a literal.
- The struct is worked out first, then the new values in the order written.
- Each name must be a field of the struct, given at most once. `with {}` is a plain copy.
- Fields are changed with `=`, since nothing is assigned to `p`; a new value names its fields with `:`.
- `with` is for structs. The objects of a class are shared, so a changed copy of one is not a value; change its fields instead.

### 5.2 Datatypes

A datatype is a type whose value is one of several named cases. A case can carry data.

```
datatype Color { Red, Green, Blue }

datatype Shape {
    Circle(float r),
    Rect(float w, float h)
}

datatype Expr {
    Num(int value),
    Add(Expr left, Expr right),    // a datatype may contain itself
    Neg(Expr inner)
}

Shape s = Circle(2.0);
Color c = Red;
```

- A datatype is a value.
- The data in a case is only reachable through a pattern ([10](#10-patterns)), so it is impossible to read the radius of a `Rect`.
- A case can always be written with the name of its datatype, `Shape.Circle`, also in a pattern. For a datatype of another module, `geometry.Circle` names the case through the module, and `geometry.Shape.Circle` names it when that module has two datatypes with a case `Circle`. Where a `Shape` is wanted, `Shape.Circle` is enough even when `Shape` is not imported by name.
- A bare case, `Circle`, is enough where the type wanted is the datatype: a declared variable, a parameter, a return value, the other side of `==`, and every pattern. Elsewhere it is looked for among the datatypes known by name in the module: its own, those imported by name (`import Shape from geometry`) and the always-available ones. When exactly one of them has the case, that one is meant. When more than one has it, that is an error that shows how to write each; when none has it but an imported module does, the error shows the form with the module's name.

**Methods.** A datatype can contain functions, written after its cases, as in a struct. Inside them `this` is the value the method was called on. A method takes it apart with `case (this)`, and calls the other methods by name.

```
datatype Shape {
    Circle(float r),
    Rect(float w, float h)

    float area() {
        return case (this) {
            | Circle(r)  => 3.14159 * r * r;
            | Rect(w, h) => w * h;
        };
    }

    string describe() { return "a shape of area {area()}"; }
}

print(Circle(2.0).area());
```

- The cases come first, then the methods. The last case needs no comma.
- A datatype has no fields: its data is carried by its cases.
- `this` cannot be assigned. A method that makes a changed value returns it: `light = light.next();`.
- A method cannot have the name of a case. Cases start with a capital letter and methods with a lowercase one, so this only happens by mistake.
- Nothing is written after the name of a datatype: it has no parent type, and what it can do with operators and printing comes from its methods ([5.8](#58-operators-for-your-own-types)).

### 5.3 Classes

A class describes shared objects with fields and methods.

```
class Account {
    fixed string owner;
    int balance = 0;
    private int[] history = [];

    void deposit(int amount) requires amount > 0 {
        balance += amount;
        history.push(amount);
    }
}

class Savings : Account {
    float rate = 0.02;

    override void deposit(int amount) requires amount > 0 {
        super.deposit(amount);
        print("saved {amount}");
    }
}

Account a = Account{owner: "ada"};
a.deposit(50);
```

- A class instance is a shared object ([4.10](#410-values-and-shared-objects)).
- **Creating.** A class with no constructor is created like a struct, by naming its fields. When every field has a default value, `Heap()` is the same as `Heap{}`. A class may instead define constructors, written as the class name with parameters: `Account(string name) { owner = name; }`. Every field must have a value by the end of the constructor. The object is then created with `Account("ada")`.
- **`private`** fields and methods are usable only inside the class.
- **`fixed`** fields are set when the object is created and never change.
- **Inheritance.** `class Savings : Account` gets all of `Account`'s fields and methods. A class has at most one parent class.
- **`override`** is required on a method that replaces a parent's method, and is an error on one that does not.
- **`super.method(...)`** calls the parent's version.
- **A method without a body**, declared with `;`, is written by each class that extends the class ([5.4](#54-methods-without-a-body)). A class that has one cannot be made.
- **Equality.** `a == b` on class instances asks whether they are the same object.
- **No null.** A variable of type `Account` always refers to an object. Use `Account?` for "maybe no account".
- **`weak`** fields are described in [12.3](#123-cycles).
- **Class invariants** are described in [11.3](#113-contracts).
- A parameter or local variable cannot have the same name as a field of its class ([6.5](#65-no-reuse-of-names)).

A constructor must give every field a value before it calls a method of the object, hands `this` to anything, or makes a function that uses the object; until then only single fields can be read and set. The constructor of a class that other classes extend cannot do those things at all, because the extending class's own fields have no values yet while it runs.

### 5.4 Methods without a body

There are no interfaces. To call one method on values of several types, make them classes that extend one class, and declare the method in that class with `;` in place of a body.

```
class Shape {
    float area();
    string describe() { return "area {area()}"; }
}

class Square : Shape {
    float side;
    Square(float s) { side = s; }
    override float area() { return side * side; }
}

class Circle : Shape {
    float r;
    Circle(float radius) { r = radius; }
    override float area() { return 3.14 * r * r; }
}

float total_area(Shape[] things) {
    float total = 0.0;
    for t in things { total += t.area(); }
    return total;
}
```

Here `Square(2.0).describe()` is `"area 4.0"`.

- Only a method of a class can be declared without a body. In a struct or a datatype it is an error.
- A class that declares such a method, or inherits one and does not write it, cannot be made: `Shape{}` is an error that names the method. A class that extends it and writes every such method can be made.
- The class that writes the method marks it `override`, as every method that replaces one of a parent class is.
- `super.area()` is an error when the parent's `area` has no body.
- The other methods of the class can call it. The call reaches the method of the object's own class.
- A method without a body has no contracts. The methods that the extending classes write have their own.

What a type can do with operators, printing, `using` and the rest comes from the methods it has, not from a list after its name ([5.8](#58-operators-for-your-own-types)). `struct Money : Ordered` and `interface Shape { ... }` are errors that say what to write instead.

A local variable whose type has the method `void close()` should be closed by something ([8.9](#89-using)). When its value is made in the function and is never closed, returned, stored or passed on, the compiler warns: `` `f` is never closed; declare it in `using` ``.

### 5.5 Types worked out

A function may leave out the types of its parameters, its return type, or both. Each call works out the types of the parameters from its arguments, and the body is checked with those types.

```
largest(xs) requires len(xs) > 0 {
    var best = xs[0];
    for x in xs {
        if (x > best) { best = x; }
    }
    return best;
}

print(largest([3, 9, 4]));          // 9
print(largest(["pear", "apple"]));  // pear
```

**Parameters.** A parameter written without a type, as `xs` above, has the type of what each call gives it. Written and left-out types can be mixed: `repeat(s, int n)`.

- An argument must have a type of its own. `[]` and `none` have none, so `count([])` is an error. Give the value a type first: `int[] none_yet = [];`.
- A lambda passed for such a parameter writes the types of its own parameters: `each(xs, (int n) => n * 2)`.
- A `ref` parameter may leave out its type: `bump(ref xs, v)`.
- A parameter with a default value writes its type: `join_all(parts, string sep = ", ")`. A call that leaves it out gives nothing to work the type out from.

**The return type.** A function that does not write its return type gives the type of its first `return` with a value, reading the body from the top. When it has no such `return` it gives nothing, as a `void` function does. Every other `return` must give a value of that type.

- The first `return` must give a value whose type is known: `return [];` there is an error.
- A function that calls itself needs a `return` with a value before the call, which says the type:

```
power(base, int n) {
    if (n == 0) { return 1; }
    return base * power(base, n - 1);       // fine: the `return` above says what it gives
}

fib(n) {
    return n < 2 ? n : fib(n - 1) + fib(n - 2);     // error: no `return` before this call
}
```

  Write the return type, `int fib(n)`, or put a `return` first. The same holds for functions that call each other.
- A generator may leave out its return type. Its first `give` says what its `seq` holds ([7.6](#76-generators)).
- `main` may leave out its return type ([7.8](#78-main)).

**One copy for each set of types.** The compiler builds a separate copy of the function for each set of parameter types it is called with. Code that leaves out its types runs as fast as code written for one type. Contracts are proved or tested in each copy, and the proof report lists each copy under the function's name ([11.9](#119-the-proof-report)).

**Errors in the body.** The body is checked with the types of each call. When it does not fit them, the error is at the line of the body that fails, with a note at each call that chose the types:

```
largest.csafe:11:18: error: `>` cannot be used on `Point`: it has no order
   |
11 |         if (item > best) {
   |             ~~~~~^~~~~~
   = help: a type has `<`, `>`, `<=` and `>=` by having the method `bool less(Point other)`
largest.csafe:19:12: note: `largest` is called here with `Point[]`
   |
19 |     return largest(xs);
   |            ^^^^^^^~~~~
largest.csafe:24:11: note: `top` is called here with `Point[]`
   |
24 |     print(top([Point{x: 1, y: 2}, Point{x: 3, y: 4}]));
   |           ^^^~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
```

The notes follow the calls back to the code that chose the types, at most three. When the body is a function of the standard library, the error is at the program's call, with a note at the line of the library.

**A function that is never called** is still checked, as far as that can be done without the types: a name that does not exist, a statement that is not CSafe and a wrong number of arguments are errors. It does not become part of the program.

**As a value.** A function that leaves out the types of its parameters cannot be used as a value: each call works out its types, and a value has one type. Wrap it in a lambda that says the types: `xs.map((int x) => twice(x))`. A function that leaves out only its return type can be used as a value.

**What writes its types.**

- A method writes the types of its parameters and its return type, and a constructor the types of its parameters: a method may be called through a parent class, where no call says what the types are.
- A function declared in a block writes all its types ([7.9](#79-functions-declared-in-a-block)).
- A foreign function ([15](#15-foreign-code)), a global variable and a field write their types.

**No placeholders.** A program does not name a type that it does not declare. Each of these is an error, and the message shows what to write:

| Written | Write |
|---|---|
| `T first(T[] xs)` | `first(xs)` |
| `T largest(T[] xs) where T: Ordered` | `largest(xs)`: the body works for every type that has `>` |
| `first[int](xs)` | `first(xs)` |
| `struct Pair[A, B] { A first; B second; }` | a struct with the types of its fields written, or a tuple `(int, string)` |
| `T largest<T>(T[] xs)`, `Pair<int, string>` | the same, without `<` and `>` |

**The library's types.** The standard library is written with placeholders: `Channel[T]`, `Mutex[T]`, `Task[T]`, and functions such as `sorted`, which take a list of any type that has an order. A program uses these types with the types written in, between `[` and `]`: `Channel[int]`, `Mutex[int[]]`, `map[string, int[]]`. A list of them is still written with `[]` after: `Channel[int][]`.

### 5.6 Named types and types with a condition

**Another name.** `type Name = T;` at the top level of a file gives the type `T` another name. The two are the same type everywhere: a value of one is a value of the other, and nothing is converted.

```
type Meters = float;
type Grid = map[(int, int), string];

Meters double(Meters m) { return m * 2.0; }

Grid g = {};
g[(0, 0)] = "start";
fixed float f = double(1.5);
```

A named type has no placeholders: `type Grid = map[(int, int), string];`. A name may stand for another name, but not, through any chain, for itself. `private type` keeps the name inside its module ([14](#14-modules)).

**A condition.** `type Name = T where condition;` is a new type: the values of `T` for which the condition holds. Inside the condition, `value` is the value being tested.

```
type Index = int where value >= 0;
type Digit = Index where value <= 9;
type Word  = string where len(value) > 0 && len(value) <= 8;
type Board = int[] where len(value) == 64;
type Span  = (int, int) where value.0 <= value.1;
type Date  = Ymd where 1 <= value.m && value.m <= 12 && 1 <= value.d && value.d <= 31;
type Round = Shape where value is Circle(_);
```

`T` may be a number, `bool`, `char`, `string`, a list, map, set, tuple or `T?` of such values, a struct or a datatype, or another type with a condition, whose condition then holds as well. It may not be, or hold anywhere inside it, a class, a function, a `seq`, a `Mutex`, an `Atomic`, a `Task`, a `Channel`, a `Py`, a foreign type or a `weak` reference: those can change from elsewhere, and a condition must stay true for as long as the value exists.

The condition is a `bool`, uses `value`, and follows the rules of a contract ([11.3](#113-contracts)): it changes nothing, does not depend on itself, and reads no global that can change. It may call functions that follow the same rules, and read `fixed` globals.

**Going in.** A value becomes a `Name` wherever a `Name` is wanted: in an assignment, an argument, a `return`, a field of a struct literal, an element of a list, map or tuple literal, or written out as `Name(x)`. Each such conversion is an obligation ([11.1](#111-obligations)):

- if the compiler proves the condition, nothing is tested when the program runs;
- if it shows the condition false, as for `fixed Index i = -1;`, that is an error;
- otherwise the value is tested when the program runs, and a value that fails stops the program ([11.8](#118-stops)); in `strict` code it is an error.

```
int at(int[] xs, Index i) {
    return i < len(xs) ? xs[i] : -1;     // `i >= 0` is known: no test on the index
}

fixed n = parse_int(text) ?? 0;
print(at(xs, n));                        // `n` is tested on the way in
```

```
shop.csafe:12:22: stop: the value does not meet the condition of `Index`: `value >= 0`
   |
12 |         print(at(xs, n));
   |                      ^
   = note: `value` is -1
```

A list, map, set or tuple converts as a whole only from a literal, part by part. `int[]` does not become `Index[]`, since nothing says its elements meet the condition; build the new list an element at a time. An optional has at most one part, so `int?` does become `Index?`: the value is tested when there is one. A struct or datatype with type arguments is a different type for each: `Box[Index]` is not `Box[int]`.

**Coming out.** A `Name` is a `T` wherever a `T` is wanted, with no test and no cost: a `Digit` is an `Index`, which is an `int`. The same holds inside lists, maps, sets, tuples and optionals (an `Index[]` is an `int[]`), and a function that gives a `Digit` can be used where one that gives an `int` is wanted. Arithmetic, slices and the other operations work on the plain value and give the plain type: `i + 1` is an `int`, and goes back into an `Index` only by a conversion as above. `var` and `fixed` keep the type of the value they are given, condition and all.

**Changing.** A variable of a type with a condition is changed only by giving it a whole new value, which is converted as above. No part of it is changed on its own: `r.lo = 9`, `xs[0] = 1` and `xs.push(3)` are errors there. Work out the new value in a variable of the plain type, then assign all of it.

**What is known.** Wherever a value of the type is read, the compiler knows that its condition holds: in a parameter, a field, an element of a list or map, a tuple, an optional that is not `none`, a pattern, or a call's result. This is what lets a type state once what each function would otherwise have to `require` ([11.5](#115-what-the-compiler-knows)).

**Foreign code.** A foreign function may be declared with types that have a condition ([15](#15-foreign-code-provisional)). What it gives back is tested on the way in like any other value, and the stop names the call. A `ref` parameter with a condition is an error: foreign code could leave a value there that does not meet it.

At run time a value of a type with a condition is the plain value: the type costs nothing but the tests that were not proved. `case` and patterns match the plain value; the parts they name keep their own types. A `case` must still cover every value of the plain type ([10.2](#102-rules)).

### 5.7 Errors as values

Failures that a program is expected to handle, such as a missing file, are ordinary values. A value of the type `T or E` is either a value, `Ok(v)` with `v` a `T`, or an error, `Err(e)` with `e` an `E`. These are the two cases of a datatype of the library:

```
Ok(T value)     // a value
Err(E error)    // an error
```

They are matched, tested and built like the cases of any datatype ([5.2](#52-datatypes)). The datatype itself has no name a program can write: it is always written `T or E`.

`try` is the shortcut for passing a failure up to the caller:

```
int or string read_number(string path) {
    string text = try fs.read_file(path); // on Err, return that Err from read_number
    int? n = parse_int(text.trim());
    if (n == none) { return Err("not a number: {text}"); }
    return Ok(n);
}
```

`try e` requires `e` to be a `T or E`. If it is `Ok(v)` the value is `v`. If it is `Err(x)` the enclosing function returns `Err(x)` at once, so that function must itself return a `U or E` with the same error type.

**Writing the type.** `or` joins two types. It is special only there: between two values `a or b` is not CSafe, and the compiler says to write `a || b` ([3.4](#34-reserved-words)).

- `[]`, `[N]` and `?` bind tighter than `or`: `int[] or string` is a list or an error, and `int? or string` an optional or an error. `int or string[]` is an `int`, or an error that is a `string[]`.
- An `or` type that is part of another type is written in parentheses: `(int or string)[]` is a list of them, `(int or string)?` may be `none`, and `map[string, (int or string)]`, `set[(int or string)]`, `Task[(int or string)]` and `Box[(int or string)]` hold them. Parentheses around one type are allowed anywhere and change nothing: `(int)` is `int`.
- `int or string or bool` is an error: it reads like a choice of three, but `or` joins two types, a value and an error. Write `(int or string) or bool`, a value or an error that is a `bool`, or declare a datatype with a case for each of the three.
- Inside the parentheses of a tuple type, and in the parameter list and the result of a function type, an `or` type needs no parentheses of its own: `(int or string, bool)` is a pair. The result of a function type reaches to the `)` that closes it, so `(string => int or string)` is a function that gives an `int or string`, and `(string => int) or string` is a function or an error. A single parameter that is an `or` type is written in parentheses, `((int or string) => bool)`, since `(int or string => bool)` would read like `int or (string => bool)`.
- `Result[T, E]`, the earlier way of writing it, and `Result<T, E>` are not accepted; the message shows how the same type is written now.

The compiler writes the type the same way in its messages: `int or string`, `(int or string)[]`, `string => int or string`.

A value or an error has these methods, written in the library as the methods of any datatype are ([5.2](#52-datatypes)):

| Method | Gives |
|---|---|
| `r.is_ok()`, `r.is_err()` | `bool` |
| `r.ok()`, `r.err()` | The value, or the error, as an optional: `T?`, `E?` |
| `r.value_or(fallback)` | The value, or `fallback` for an error |
| `r.map(f)` | `Ok(f(v))` for `Ok(v)`; an `Err` as it is. A `U or E` |
| `r.map_err(f)` | `Err(f(x))` for `Err(x)`; an `Ok` as it is. A `T or F`: the way to give an error the type `try` needs |

```
fixed port = parse_port(text).value_or(8080);
fixed config = try read_config(path).map_err(why => "{path}: {why}");
```

A stop ([11.8](#118-stops)) is different: it means a bug or an exhausted resource, and it cannot be caught.

### 5.8 Operators for your own types

A struct, class or datatype takes part in the operators and the built-in functions by having the method that goes with each. Nothing is listed. The operator is then a call of that method.

```
struct Money {
    int cents;

    bool less(Money other) { return cents < other.cents; }
    Money add(Money other) { return Money{cents: cents + other.cents}; }
    string to_text() { return "{cents / 100}.{cents % 100} EUR"; }
}

Money tea = Money{cents: 250};
Money cake = Money{cents: 399};
print(tea < cake);              // tea.less(cake)
print(tea + cake);              // tea.add(cake), printed with to_text: 6.49 EUR
print(sorted([cake, tea]));     // [2.50 EUR, 3.99 EUR]
```

| Method | Gives |
|---|---|
| `bool less(T other)` | `<`  `>`  `<=`  `>=`, and with them `min`, `max`, `sort` and `sorted` |
| `R add(X other)`, `sub`, `mul`, `div`, `rem` | `+`  `-`  `*`  `/`  `%` and `+=`  `-=`  `*=`  `/=`  `%=` |
| `T neg()` | `-x` |
| `V get(K key)` and, to store, `void set(K key, V value)` | `m[k]`, `m[k] = v`, `m[k] += v`, `m[k]++` |
| `seq[E] items()` | `for x in m`, `for i, x in m`, comprehensions |
| `int len()` | `len(m)` |
| `bool contains(E x)` | `x in m` |
| `string to_text()` | `print(x)`, `"{x}"`, `string(x)`, and the text of any list, map, tuple, struct or optional that holds one |
| `void close()` | `using` ([8.9](#89-using)) |

`T` is the type itself, written by its name. `R`, `X`, `K`, `V` and `E` are whatever types the method is written with.

**In this form.**

- The method must have the form of the table, not be `private`, and have no `ref` parameters. A method of the name in another form is an error where the operator is used, with the form that is expected and a note at the method. Nothing is said at the type, which may use the name for something else as long as the operator is not used.
- `==`, `!=` and use as a map key are automatic, part by part ([5.1](#51-structs)). They are not taken from a method, and not from `less`.
- There is no `operator` keyword and no overloading: a type has one `add`, so `+` on it means one thing.
- Nothing is listed after the name of a type for this. `struct Money : Ordered` is an error that says which method to write.

**The operator is the call.** `a + b` is `a.add(b)`, and the method can also be called by its name.

- The contracts of the method are obligations at each use, proved or tested like those of any call ([11.3](#113-contracts)). A `requires` on `get` is the obligation of every `m[k]`.
- When such a `requires` is tested and fails, the report of the stop names the use, as it names any call that fails a `requires` ([11.8](#118-stops)).
- The two sides are worked out in the order they are written ([9.2](#92-order-of-evaluation)).

**The left side decides.**

- `v * 2.0` is `v.mul(2.0)`. The right side has the type that the method takes, so `Vec2 mul(float k)` gives `Vec2 * float`. A number literal becomes that type as it does for any argument.
- `2.0 * v` is an error: `float` has no `*` for a `Vec2`. Write `v * 2.0`.
- The result has the type the method gives. `a += b` is `a = a + b`, so there the result must fit `a`.
- An operator of a type is not an operator of its maybe-nothing type: `maybe + a` is an error until `maybe` has been tested against `none`.

**Comparisons.** All four come from `less`:

| Written | Is |
|---|---|
| `a < b` | `a.less(b)` |
| `a > b` | `b.less(a)` |
| `a <= b` | `!b.less(a)` |
| `a >= b` | `!a.less(b)` |

Chains work as for numbers: `a < b < c`. A list or a tuple of ordered values is ordered part by part, by the same `less`.

**Indexing.**

- `m[k]` is `m.get(k)`. `m[k] = v` is `m.set(k, v)`, with the right side worked out first as in every assignment. `m[k] += v` is `m.set(k, m.get(k) + v)`, with `m` and `k` worked out once. It calls `get` also for a key that is missing: the empty value that a change of a map entry starts from ([4.5](#45-maps-and-sets)) is for the built-in `map` only, and a type decides in its own `get` what a missing key gives.
- `set` takes the key that `get` takes and the value that `get` gives. Without a `set` the type can be read with `[ ]` but not assigned through it.
- `set` is a reserved word. It is allowed as the name of this method; inside the type the method is called as `this.set(k, v)`.
- `m[k]` is a value, not a place: `m[k].x = 1`, `ref m[k]` and `for ref` do not work on it. Take the value out, change it, and store it back. There are no slices `m[a to b]`.

**Looping.** `for x in m` goes through the `seq` that `m.items()` gives. With two names the first counts from 0. A `parallel for` does not go through a type's `items()`, because a `seq` gives its values one after the other: collect them into a list first.

**Printing.**

- `to_text` gives the text of a value wherever it is shown, also inside other values: a list of `Money` prints as `[2.50 EUR, 3.99 EUR]`.
- Without `to_text` a value has the usual form, `Money{cents: 250}` ([9.6](#96-text-with-values-in-it)).
- `to_text` cannot put its own value in a text (`"{this}"`): that would call `to_text` again without end.

**No effects in `less` and `to_text`.** Sorting, comparing and printing call these two while they are going through the values. So they must not change a global variable, an object, or the value they are called on. This is checked.

**Classes.** A class passes its methods on to the classes that extend it, and with them its operators. The method is an ordinary method and can be overridden. The parameter of `less` may be a parent class, so one `less(Shape other)` orders all shapes.

**Functions that leave out their types.** A body that uses `x > best` works for every type that has `less`, and `a * 2.0` for every type whose `mul` takes a `float` ([5.5](#55-types-worked-out)). Each set of types gets its own copy of the function, so the call of `less` or `mul` in it is a direct call.

**`reduce`.** A `reduce` variable of a parallel loop combines numbers, lists and `bool` values only ([13.3](#133-reduce)). A type with its own `add` is refused there: nothing says what its starting value is, or that the parts may be joined in any grouping.

---

## 6. Variables and scope

### 6.1 Declaring

```
int count = 0;              // type, name, value: as in C
string name;                // no value yet: see 6.6
var total = price * qty;    // type worked out from the value
fixed int limit = 100;      // cannot change
fixed ratio = 0.5;          // cannot change, type worked out
var (lo, hi) = (0, len(xs)); // a pattern ([10](#10-patterns)) declares several at once
fixed (q, r) = div_mod(17, 5);
```

`var` and `fixed` take the same patterns: any pattern that always matches. The variables of one pattern are all `var` or all `fixed`; the warning that a variable never changes is given for a `var` pattern only when none of its variables changes.

### 6.2 `var`

`var` means "work out the type from the value". The type is decided once, on that line, and enforced from then on:

```
var x = 5;
x = "five";     // error: x is an int
```

`var` is allowed only for local variables. Parameters, return types, fields and global variables always have their type written out.

### 6.3 `fixed`

A `fixed` variable is given a value once and never changes. The compiler enforces it.

- Assigning to a `fixed` variable a second time is an error.
- For values, `fixed` goes all the way down: a `fixed int[] xs` cannot have elements replaced, added or removed.
- For a class instance, `fixed` fixes which object the variable refers to. The object's own non-fixed fields can still change.
- A local variable that is never changed but is not marked `fixed` gets a warning, so the markings stay true in both directions.
- Function parameters and `for` loop variables are always fixed ([7.2](#72-parameters)).

### 6.4 Scope

A scope is a region of the program in which a name can be used.

- **Global scope.** Functions, types and variables declared outside any function. They are visible in the whole file, in any order: there is no need to declare something before using it.
- **Local scopes.** Each call of a function creates a fresh local scope holding its parameters. Each `{ }` block inside adds a nested scope. A name declared in a block is visible from its declaration to that block's closing `}`.
- **Lookup.** A name refers to the declaration in the innermost enclosing scope that has it, then outward to the globals.
- When a block ends, its names are gone and the surrounding scope is back exactly as it was.

Global variables are created before `main` starts, in the order written. A global's starting value may use only literals, operators and earlier globals.

### 6.5 No reuse of names

Declaring a name that is already visible is an error.

```
int limit = 10;

void f(int n) {
    int limit = 5;      // error: limit is already visible
    if (n > 0) {
        int n = 2;      // error: n is already visible
    }
}
```

Two blocks that are side by side, not nested, may each declare the same name.

The one exception is the standard library's always-available names, such as `max`, `min` and `len` ([16](#16-standard-library-provisional)). You may use those for your own variables; inside that scope the name means your variable.

This removes a classic C bug, and it is also what makes patterns unambiguous: writing a lowercase name in a pattern always creates a new variable, and can never accidentally mean an existing one.

### 6.6 Assigned before use

A variable declared without a value cannot be read until it has been given one on **every** path that reaches the read. The compiler checks this by following the branches; if it cannot see that every path assigns, it is an error.

```
string label;
if (n == 0) { label = "none"; }
print(label);           // error: label has no value when n != 0
```

A `fixed` variable declared without a value must be assigned exactly once on every path.

An array counts as one variable here. It is given a value as a whole, as in `a = [0] * 8;`. Assigning to an element reads the array, so it does not count as giving it a value ([4.4.1](#441-arrays)).

---

## 7. Functions

### 7.1 Declaring

```
int add(int a, int b) {
    return a + b;
}
```

The parts in order: return type, name, parameters, optional contracts ([11.3](#113-contracts)), body. A function that gives nothing back has return type `void`.

The return type and the types of the parameters may be left out. Each call then works them out ([5.5](#55-types-worked-out)):

```
add(a, b) {
    return a + b;
}
```

There is one function per name. CSafe does not have overloading (several functions with the same name and different parameters).

### 7.2 Parameters

**Parameters are fixed.** A parameter cannot be assigned to or modified inside the function. Since arguments are values ([4.10](#410-values-and-shared-objects)), changing one could never affect the caller anyway, and making it an error prevents that false impression. To work on a changing copy, declare a local.

**`ref` parameters** let a function change the caller's variable. The word is written in the declaration and again at every call, so the change is visible where it happens.

```
void add_twice(ref int[] xs, int v) {
    xs.push(v);
    xs.push(v);
}

int[] nums = [1];
add_twice(ref nums, 7);     // nums is now [1, 7, 7]
```

- The argument for a `ref` parameter must be a variable that is allowed to change, or a field or element of one.
- A variable passed with `ref` cannot appear anywhere else in the same call.
- A global variable cannot be passed with `ref`.
- Class instances are shared already and do not need `ref` to be changed.

**Default values.** Trailing parameters may have defaults: `string join(string[] parts, string sep = ", ")`.

### 7.3 Returning

- `return value;` ends the function and gives back the value. Every path through a non-`void` function must end in a `return`.
- Several values are returned as a tuple ([4.6](#46-tuples)).
- **Tail calls.** A call is a *tail call* when it is the last thing a function does: `return f(x);`. Tail calls always reuse the current function's stack space, so a function that calls itself this way runs like a loop and cannot run out of stack. This is a guarantee, not an optimization that may or may not happen.
- **`tail return f(x);`** states that you are relying on this. It is an error if the call is not actually a tail call, for example `tail return 1 + f(x);`, or a `return` inside `using`, where values are closed after the call ([8.9](#89-using)).
- **`return case (x) { ... };`** returns from each arm ([8.6](#86-case)). A call that gives an arm's value is a tail call there. `tail return case` states that you rely on it: then every arm whose value is a call must make a tail call, and at least one arm must have a call.

### 7.4 Bodies by cases

A function body may consist only of `|` arms. The arms are matched against the function's argument.

```
int length(int[] xs) {
    | []          => return 0;
    | [_, ..rest] => return 1 + length(rest);
}
```

With more than one parameter, the arms match all the arguments together as a tuple. The parameter names stay usable, so a pattern only needs to describe the arguments it takes apart and can use `_` for the others:

```
int add_up(int[] xs, int total) {
    | ([], _)          => return total;
    | ([x, ..rest], _) => tail return add_up(rest, total + x);
}
```

The arms follow the same rules as a `case` statement ([8.6](#86-case)). Together they must cover every value of the arguments, every combination of them when there are several; otherwise the error at the function shows one that nothing matches, as in `(Amber, _)`. They match the parameters, not `this`: a method that takes `this` apart uses `case (this)`.

### 7.5 Lambdas and closures

A lambda is a function written inline as a value.

```
x => x * 2
(a, b) => a + b
() => print("hi")
x => {
    fixed y = x * x;
    return y + 1;
}
```

Parameter types are taken from where the lambda is used. Where nothing determines them, write them: `(int x) => x * 2`.

A lambda can read the variables around it. It receives its own copy of each at the moment it is created, and cannot assign to them. Class instances it uses are shared as always.

A named function can be used as a value by its name: `xs.map(twice)`. A function that leaves out the types of its parameters cannot; a lambda that says the types can call it: `xs.map((int x) => twice(x))` ([5.5](#55-types-worked-out)).

### 7.6 Generators

A function whose return type is `seq[T]` produces values one at a time with `give`.

```
seq[int] countdown(int from) {
    int n = from;
    while (n > 0) {
        give n;             // hand back n, pause here, resume on the next request
        n--;
    }
}

for n in countdown(3) { print(n); }     // 3, 2, 1
```

- The function body runs only as far as each value is asked for. Calling the function runs none of it; its `requires` are tested when the first value is asked for.
- A `seq` can be gone through once. After its last value, asking again gives nothing.
- `for x in s` and comprehensions take values until the `seq` ends. `for i, x in s` also counts them from 0. `s.next()` asks for one value by hand and gives a `T?`, which is `none` at the end.
- A `seq` is shared, like a class instance: copying it gives another name for the same `seq`, not a second pass.
- `give from xs;` hands on every value of `xs`, a `seq` or anything else `for` can go through, and is the same as `for x in xs { give x; }`. A generator that walks a tree calls itself this way: `give from walk(left);`. Each value goes up through every `give from` it passes, so with recursion its cost grows with the depth. `from` is part of the statement when a name, a number, a text or `this` follows it; `give from;` still hands back a variable named `from`.
- A plain `return;` ends the `seq` early. `return` with a value, `ensures`, and `ref` parameters are not allowed in a generator. A generator method of a struct works on its own copy of the struct and cannot change it.
- A generator may leave out its return type, as in `evens(int n) { ... }`. The first `give` says what its `seq` holds, and the body must have one.
- A generator is compiled into an ordinary function with saved state. It does not use a separate stack. Dropping a `seq` before its end releases everything it was holding.
- A generator whose body asks its own `seq` for a value is a stop ([11.8](#118-stops)).

CSafe does not have `callcc` or any other way to capture "the rest of the program" as a value.

### 7.7 Recursion and the stack

Functions may call themselves and each other. Each call that is not a tail call uses stack space. A program that runs out of stack stops cleanly ([11.8](#118-stops)); it never overwrites other memory.

### 7.8 `main`

A program starts at `main`, declared as one of:

```
int main() { ... }
int main(string[] args) { ... }
void main() { ... }
main() { ... }
```

The `int` returned is the program's exit status. `void main` exits with 0. `main() { ... }` gives what its first `return` gives, and nothing when it has none.

### 7.9 Functions declared in a block

A function can be declared inside a block, among the statements.

```
int main() {
    int base = 10;
    int add_base(int x) {
        return x + base;
    }
    int fact(int n) requires n >= 0 {
        if (n <= 1) { return 1; }
        return n * fact(n - 1);
    }
    print(add_base(fact(3)));       // 16
    print([1, 2].map(add_base));    // [11, 12]
    return 0;
}
```

- It is written as at the top level ([7.1](#71-declaring)), with contracts and a body by cases if wanted, but with all its types: `twice(x) { ... }` in a block is an error.
- Its name is a fixed local holding the function as a value. It is visible from the declaration to the end of the block ([6.4](#64-scope)), and it cannot reuse a visible name ([6.5](#65-no-reuse-of-names)).
- It can call itself. A call of itself in tail position starts it again, as at the top level ([7.3](#73-returning)). With `decreases`, each call of itself is tested.
- It is a lambda with a name, and the rules for lambdas ([7.5](#75-lambdas-and-closures)) are the same: it gets its own copy of each variable it uses from around it, taken at the declaration, and cannot assign to them. Class instances are shared as always. Above, changing `base` after the declaration does not change what `add_base` adds.
- Since it is called through its value, its types must be known where it is declared, and it cannot have `ref` parameters or default values or be a generator. Inside a function that leaves out its types it can use the values of that function, whatever their types are in each copy. Its `requires` are tested each time it starts ([11.3](#113-contracts)).
- A type cannot be declared in a block.

---

## 8. Statements

### 8.1 Assignment

```
x = 5;
x += 2;                 // also -= *= /= %= &= |= ^= <<= >>=
i++;                    // also i--
a, b = b, a;            // right side is worked out first, then assigned
(a, b) = (b, a + b);    // the same, written as tuples
(q, r) = div_mod(17, 5);    // the parts of any tuple
```

A tuple of targets in parentheses takes the parts of a tuple: the right side is worked out first, as one tuple, then its parts are stored from left to right. The targets may be variables, elements and fields, and may nest: `((xs[0], xs[1]), p.y) = ((7, 8), 9);`. Only `=` works this way.

In an assignment with `=` the right side is worked out before any index or key on the left. `m[k] = v` with `k` missing adds `k` with the value `v`; it needs no empty value.

A compound assignment `t op= v`, `++` and `--` work out the target once, as `t = t op v` with every index and key of `t` worked out first ([5.8](#58-operators-for-your-own-types) states the same for `get` and `set`). The order is:

1. the indexes and keys of `t`, from left to right;
2. the current value of `t`, which for a missing map key ([4.5](#45-maps-and-sets)) adds the key with the empty value, so that the key is in the map from here on;
3. the right side `v`;
4. the new value, stored in `t`. Its place is looked up again, so a right side that adds to the map or removes from it leaves nothing stale: a key that `v` removed is added again with the new value.

```
map[string, int] m = {};
m["a"] += len(m);       // "a" is added with 0 first, so len(m) is 1, and m is {"a": 1}
```

A method that changes `m[k]`, as in `m[k].push(f())`, keeps the same order: the key is added before the arguments are worked out, and the entry is looked up again after them. No part of the program holds on to the place of an entry while code that can change the map runs.

Assignment, `++` and `--` are statements. They are not expressions and give no value, so `if (x = 5)` and `y = i++` are errors.

### 8.2 `if`

```
if (n < 0) {
    ...
} else if (n == 0) {
    ...
} else {
    ...
}
```

The condition must be a `bool`. A number is not a truth value: write `n != 0`.

### 8.3 `while`

```
while (lo < hi) {
    ...
}
```

A `while` may carry `invariant` and `decreases` clauses before its body ([11.3](#113-contracts)).

### 8.4 `for`

| Form | Goes through |
|---|---|
| `for x in xs { }` | The elements of a list, array or set |
| `for i, x in xs { }` | Position and element of a list or array |
| `for k, v in m { }` | Key and value of a map |
| `for i in a to b { }` | The whole numbers from `a` up to but not including `b` |
| `for i in a to b step s { }` | The same in steps of `s`, which may be negative ([4.8](#48-ranges)) |
| `for c in text { }` | The characters of a string |
| `for x in s { }` | The values of a `seq` ([7.6](#76-generators)) |
| `for x in mine { }` | The values of `mine.items()`, for a type that has that method ([5.8](#58-operators-for-your-own-types)); with two names the first counts from 0 |
| `for (a, b) in pairs { }` | Elements taken apart by a pattern that always matches |
| `for ref x in xs { }` | The elements of a list or array, changeable in place |
| `for (int i = 0; i < n; i++) { }` | C's classic form |

- With two names, the first is always the position or key and the second the element or value. To take tuples apart, use a pattern in parentheses: `for (a, b) in zip(xs, ys)`. Two names work on lists, arrays, maps and strings (where the first is the byte position), not on sets or ranges.
- With one name, a map gives its keys.
- The loop variables are fixed, except with `ref`, where assigning to `x` changes the element.
- The collection being gone through cannot be changed inside the loop.

### 8.5 `break` and `continue`

`break;` leaves the nearest enclosing loop. `continue;` skips to its next pass.

### 8.6 `case`

`case` picks one arm by matching a value against patterns ([10](#10-patterns)).

```
case (shape) {
    | Circle(r) if (r > 100.0) => print("big circle");
    | Circle(_)                => print("circle");
    | Rect(w, h)               => {
        fixed a = w * h;
        print("rect of area {a}");
    }
}
```

- Arms are tried top to bottom. The first whose pattern matches, and whose `if` condition (if any) is true, runs. Then the `case` is finished: there is no falling through.
- After `=>` comes one statement or a `{ }` block.
- Every possible value must be matched by some arm. A missing case is an error that lists what is missing.
- An arm that can never be reached is an error.

**A `case` that gives a value.** Where an expression is expected, `case` gives the value of the arm that matched. Each arm ends with `;`; the last `;` may be left out.

```
fixed area = case (shape) {
    | Circle(r) if (r < 0.0) => 0.0;
    | Circle(r)              => 3.14159 * r * r;
    | Rect(w, h)             => w * h;
};

print("{case (n) { | 0 => "none"; | 1 => "one"; | _ => "many" }}");

int first_or(int[] xs) {
    fixed v = case (xs) {
        | []      => return -1;             // this arm leaves the function
        | [x, ..] => x;
    };
    return v * 10;
}
```

- The same rules hold as for the statement: arms are tried top to bottom, every value must be matched, and every arm must be reachable.
- The value being matched is worked out once, first. Then the guards are worked out in order until an arm is chosen. Only the chosen arm's value is worked out.
- Every arm gives the same type. When the place the value goes to has a type, as in `float f = case ...` or an argument, each arm is converted to it like any value assigned there. Otherwise the arms must agree, as the two sides of `c ? a : b` do ([9.7](#97-choosing-between-two-values)): an `int` arm next to a `float` arm becomes a `float`, and `none` next to an `int` makes an `int?`.
- An arm may leave instead of giving a value. After `=>` it is then a statement: `return ...;`, or a `{ }` block whose every path returns or stops the program. Since `{` after `=>` always starts a block, a map or set given as an arm's value goes in parentheses: `| _ => ({});`.
- `break`, `continue` and `give` cannot leave a `case` that gives a value. They may be used for loops inside an arm's block.
- `return case (x) { ... };` returns from each arm, so calls in arms are tail calls ([7.3](#73-returning)).

### 8.7 `assert` and `check`

```
assert (lo <= hi);                          // must be proved when compiling
check (index < len(xs));                    // tested when running
check (age >= 0) else "age was {age}";      // with a message
```

- `assert (c);` asks the compiler to prove `c`. If it cannot, that is an error. Nothing happens at run time.
- `check (c);` tests `c` while the program runs and stops if it is false. After it, the compiler treats `c` as known. It is the way to bring facts about outside input into the program, and the assertion of a test ([17.6](#176-tests-in-the-language)). The names a pattern test in `c` gives ([10.4](#104-testing-a-pattern)) can be used after it.

The condition of an `assert` must have no effects, like every contract ([11.3](#113-contracts)). The condition of a `check` may do things, and is then always run, whether or not the compiler can tell how it will come out.

### 8.8 Blocks

`{ ... }` groups statements and opens a scope ([6.4](#64-scope)).

### 8.9 `using`

`using` declares values that must be closed, and closes them when its block is left.

```
using (fs.File f = try fs.open("data.txt")) {
    for line in f.lines() { print(line); }
}

using (fs.File src = try fs.open(a), fs.File dst = try fs.open(b, "w")) {
    try dst.write(src.read_all());
}
```

- Each declaration is written as a variable is ([6.1](#61-declaring)) and must have a value. Its type must have the method `void close()` ([5.8](#58-operators-for-your-own-types)): a class, a struct or a datatype. Patterns are not allowed.
- The body is a `{ }` block. The names are visible only inside it.
- A declared name is fixed inside the block: it cannot be assigned or passed as `ref`. So the value closed is the value that was given.
- `close()` is called once for each value, on every way out of the block: its end, `return`, `break` and `continue` that leave it, and a `try` that passes an error up. The calls are written into the program where the block is left; nothing runs behind the scenes.
- Several values are closed in the reverse of the order they were declared. If a later declaration fails, through a `try` that passes its error up, the ones before it are closed.
- `return e;` works out `e` first, then closes. So `return f.read_all();` reads before the file is closed.
- `break` and `continue` close only the values of `using` blocks inside the loop they leave.
- A stop ([11.8](#118-stops)) does not close anything: the program ends at once.
- A `return` inside `using` is never a tail call: the closes come after the call. `tail return` there is an error ([7.3](#73-returning)).
- `give` cannot be used inside `using`. Whoever reads the `seq` may never ask for the next value, and the value would then never be closed. Collect the values inside the block, and `give` them after it.
- `using` does not stop the block from calling `close()` itself. Whether a second `close()` does harm is up to the type: the library's `File` and `Process` do nothing the second time.

**Using a value after it is closed.** The language has no rule for it; a type states it with contracts, as the library does. `fs.File` and `process.Process` keep a private field `open`, every method but `close` has `requires open == 1`, and `close` has `ensures open == 0`. Using a file after `close` is then an ordinary obligation ([11.1](#111-obligations)):

- The first use of a value that came from elsewhere is tested when running: nothing is known about it yet.
- After that call the requirement is known. Later uses are proved, for as long as nothing runs that may change `open`. A method that changes only other fields keeps it known; so does a call that changes only objects of other classes.
- A call that may change the `open` of some object of that class, or calls through something unknown, drops the fact, and the next use is tested again.
- In `strict` code each of these must be proved.

---

## 9. Expressions

### 9.1 Operators

From tightest binding to loosest. Operators on the same row bind equally and group left to right.

| Level | Operators | Meaning |
|---|---|---|
| 1 | `f(x)`  `xs[i]`  `xs[a to b]`  `p.x`  `t.0`  `p with {...}` | Call, index, slice, field, changed copy |
| 2 | `-x`  `!x`  `~x` | Negate, not, flip bits |
| 3 | `*`  `/`  `%`  `*%` | Multiply, divide, remainder |
| 4 | `+`  `-`  `+%`  `-%` | Add, subtract |
| 5 | `<<`  `>>` | Shift bits |
| 6 | `&` | Bitwise and |
| 7 | `^` | Bitwise exclusive or |
| 8 | `\|` | Bitwise or |
| 9 | `a to b` | Range |
| 10 | `==`  `!=`  `<`  `<=`  `>`  `>=`  `in`  `is` | Compare, membership, pattern test |
| 11 | `&&` | And |
| 12 | `\|\|` | Or |
| 13 | `??` | Value, or a fallback if `none` |
| 14 | `c ? a : b` | `a` if `c` is true, otherwise `b` |
| 15 | `x => ...` | Lambda |

Differences from C:

- Bit operators bind tighter than comparisons, so `a & mask == 0` means `(a & mask) == 0`.
- Comparisons chain: `0 <= i < n` means `0 <= i && i < n`, with `i` worked out once. Later operands are not worked out once an earlier comparison is false.
- `x is P` ([10.4](#104-testing-a-pattern)) does not chain: write `(x is P) == b`. `!x is P` means `(!x) is P`, so a test that the pattern does not match is written `!(x is P)`.
- There is no comma operator and no assignment inside expressions.
- `try` ([5.7](#57-errors-as-values)) binds like the other prefix operators on level 2.
- `>>` on a signed number keeps the sign.
- `a ?? b` works out `b` only when `a` is `none`. If `b` may itself be `none`, so may the result.
- `c ? a : b` works out only the side it picks.

**On your own types.** `+  -  *  /  %`, unary `-`, the four comparisons, `[ ]` and `in` work on a struct, class or datatype that has the method for them ([5.8](#58-operators-for-your-own-types)). The operator is then a call of the type's method: `a + b` is `a.add(b)`. Precedence and grouping are the same as for numbers. The left operand decides which method is called. The other operators (`!`, `~`, the bit operators, the wrapping `+%  -%  *%`, `to`, `&&`, `||`, `??`) work on built-in types only, and `==` and `!=` are never taken from a method.

### 9.2 Order of evaluation

Operands and arguments are always worked out left to right. `&&` and `||` skip their right side when the left side already decides the answer.

An operator that is a call of a method ([5.8](#58-operators-for-your-own-types)) keeps this order: in `a > b`, which is `b.less(a)`, `a` is still worked out before `b`.

### 9.3 Calls

```
add(1, 2)
account.deposit(50)
add_twice(ref nums, 7)
Circle(2.0)                    // datatype case
Point{x: 1, y: 2}              // struct or class, by field name
Account("ada")                 // class constructor
```

### 9.4 Indexing and slices

See [4.3](#43-text), [4.4](#44-lists), [4.4.1](#441-arrays) and [4.5](#45-maps-and-sets). A slice is a value like any other: changing it does not change the list it came from. A slice of an array is a list.

An index into an array is tested against the length in its type. With more dimensions each index has its own length: in `m[i][j]` with `float[4][3] m`, `i` is tested against 4 and `j` against 3.

A type of the program that has a `get` method is indexed with its `get` and `set` ([5.8](#58-operators-for-your-own-types)). The `requires` of `get` is then what the index must meet, in place of the built-in test that an index is inside a list.

### 9.5 Comprehensions

A comprehension builds a collection from a loop written inside the brackets.

```
[x * x for x in xs]                         // list
[x * x for x in xs if x > 0]                // only where the condition holds
[a + b for a in xs for b in ys]             // nested loops
{name: len(name) for name in names}         // map
{x % 10 for x in xs}                        // set
```

The loop part accepts every `for ... in` form in [8.4](#84-for). Its variables exist only inside the comprehension.

Where an array is expected, a comprehension makes the array, if how many values it gives is known when compiling: one `for`, no `if`, over a range between two known numbers or over an array ([4.4.1](#441-arrays)). Otherwise make a list and convert it, as in `int[3]([...])`.

### 9.6 Text with values in it

Inside a text literal, `{expression}` is replaced by the text form of the expression's value.

```
print("{name} is {age} years old, {price * qty:.2} due");
```

A format may follow a colon: `:.2` for two decimal places, `:8` for a minimum width (numbers are pushed right, text left), `:x` for lowercase hexadecimal. Width and decimal places combine, as in `:8.2`. Write `\{` and `\}` for the braces themselves, or use raw text ([3.5](#35-literals)), where `{` means itself. A `{expression}` must end on its line.

**Text forms.** `print`, `string(x)` and `{x}` all use the same text form:

| Type | Text form | Example |
|---|---|---|
| `int` and sized whole numbers, `byte` | Decimal digits | `42`, `-7` |
| `float` | The shortest decimal that reads back as the same number, always with a `.` or an exponent | `3.0`, `0.1`, `1e+20`, `inf`, `nan` |
| `bool` | | `true`, `false` |
| `string` | The text itself | `hello` |
| `char` | The character itself | `a` |
| `T[]` | | `[1, 2, 3]`, `[]` |
| `map[K, V]` | | `{"ada": 36, "alan": 41}`, `{}` |
| `set[T]` | | `{1, 2, 3}`, `{}` |
| tuple | | `(1, "a")` |
| `T?` | `none`, or the value's form | `none`, `5` |
| struct, class | Name and fields in declared order | `Point{x: 1, y: 2}` |
| datatype | Case name and data | `Red`, `Circle(1.5)` |
| a type that has `to_text()` | What its `to_text()` gives ([5.8](#58-operators-for-your-own-types)), also inside other values, and without quotes | `2.50 EUR`, `[2.50 EUR, 3.99 EUR]` |
| function value | | `<function>` |

A `string` or `char` that appears **inside** another value is shown in quotes, with `"`, `\` and line ends escaped: `["a", "b"]`, `('x', 1)`. The `float` form is the same one Python's `repr` gives.

### 9.7 Choosing between two values

`cond ? a : b` is `a` when `cond` is true and `b` otherwise. Both sides must have the same type after the conversions that happen by themselves ([4.2](#42-numbers)): `b ? 1 : 2.5` is a `float`. `none` on one side makes a maybe-nothing type: `b ? none : 3` is an `int?`.

To choose by the shape of a value, use a `case` that gives a value ([8.6](#86-case)).

### 9.8 `try`

See [5.7](#57-errors-as-values).

---

## 10. Patterns

A pattern describes a shape a value might have, and names the parts to pull out.

### 10.1 Kinds of pattern

| Pattern | Matches | Example |
|---|---|---|
| `_` | Anything | `_` |
| a lowercase name | Anything, and names it | `n` |
| a literal | That exact value | `0`, `"yes"`, `'a'`, `true`, `none` |
| `a to b` | A whole number or character in the range | `1 to 10`, `'a' to '{'` |
| a datatype case | That case; inner patterns match its data | `Circle(r)`, `Red`, `Add(Num(0), x)` |
| `Type{fields}` | A struct or class with matching fields; fields not mentioned are ignored | `Point{x: 0, y}` |
| `Type name` | A class instance of that class or a class derived from it | `Savings s` |
| `(p, q)` | A tuple, part by part | `(0, y)` |
| `[]` | The empty list | `[]` |
| `[p, q]` | A list of exactly that length; or an array, with one pattern for each element and no `..` | `[a, b]` |
| `[p, ..rest]` | A list with at least these leading elements; `rest` names the remainder | `[first, ..rest]` |
| `[..init, p]` | The same from the end | `[.., last]` |
| `p as name` | What `p` matches, and also names the whole value | `[_, ..] as whole` |

In a field pattern, `y` alone is short for `y: y`: it names the field's value `y`.

### 10.2 Rules

- **Alternatives.** Inside one arm, `|` separates patterns that share the arm: `| 0 | 1 => ...`. All alternatives must name the same variables with the same types. A pattern test takes alternatives the same way: `n is 0 | 1`.
- **Conditions.** An arm may add `if (condition)` after its pattern. The names from the pattern can be used in it.
- **Complete.** The arms of a `case` or function body must together match every possible value. An arm with an `if` condition does not count toward completeness, because the condition might be false.
- **Reachable.** An arm that earlier arms always pre-empt is an error.
- **New names only.** A lowercase name in a pattern always creates a new variable. If the name is already visible, that is the error in [6.5](#65-no-reuse-of-names). To compare against an existing variable, use a condition: `| n if (n == limit) => ...`.
- **Facts.** Inside an arm the compiler knows the pattern matched. Inside `[first, ..rest]` it knows the list is not empty; inside `1 to 10` it knows the number is in that range.

### 10.3 Where patterns appear

- In `case` arms ([8.6](#86-case)).
- In function bodies written by cases ([7.4](#74-bodies-by-cases)).
- In `for` loops and declarations, where the pattern must be one that always matches: `for (a, b) in pairs`, `var (q, r) = div_mod(17, 5);`, `fixed Point{x, y} = p;`, `for Point{x, y} in points`.
- After `is`, in a pattern test ([10.4](#104-testing-a-pattern)).

### 10.4 Testing a pattern

`x is P` is `true` when the value `x` matches the pattern `P`. Any pattern can be used, with alternatives.

```
if (shape is Circle(r) && r > 1.0) {
    print("a big circle of radius {r}");
}

while (todo is [next, ..later]) {
    work(next);
    todo = later;
}

float radius(Shape s) {
    if (!(s is Circle(r))) { return 0.0; }
    return r;                         // known: s is a Circle
}

bool small = n is 0 to 10;
```

- The names in `P` are new variables, as in a `case` arm. They hold copies of the parts, taken when the test passes, and cannot be assigned.
- A name can be used only where the test is known to be true: after `&&` in the same condition, in the body of the `if` or `while`, in a comprehension's element after `if x is P`, and after an `if` or `check` that leaves when the test fails. Using it anywhere else is an error that says so.
- So a name is not known after `||`, or in the `else` branch, or inside `!( )`. `if (!(x is P)) { return; }` is the exception that makes it known after the `if`, just as `if (x == none) { return; }` does for `x` ([4.7](#47-maybe-nothing-types)).
- The names must not reuse a visible name ([6.5](#65-no-reuse-of-names)). Two tests that are never true at the same place, such as two `if` statements one after the other, may use the same name.
- With an optional variable, `x is none` and a test that needs a value narrow `x` the same way `x == none` and `x != none` do.
- `x` is worked out once. A test with a guard is written with `&&`: `x is Circle(r) && r > 0.0`.
- In a contract, the names can be used in the rest of the same contract.

---

## 11. Safety

### 11.1 Obligations

Each operation in this table carries an obligation: a condition that must hold for the operation to be safe.

| Operation | Obligation |
|---|---|
| `xs[i]`, `s[i]` | `0 <= i < len(xs)` |
| `a[i]` on an array `T[N]` | `0 <= i < N` |
| `xs[a to b]` | `0 <= a <= b <= len(xs)`; for text, both ends fall between characters |
| `xs[-k]`, `xs.pop()` | The list has at least `k` elements; is not empty |
| `m[k]` when reading | `k in m`; a change through `m[k]` carries none, since a missing `k` gets the empty value ([4.5](#45-maps-and-sets)) |
| `a / b`, `a % b` on whole numbers | `b != 0`, and the result fits the type |
| `+`, `-`, `*`, unary `-` on whole numbers | The result fits the type |
| `a << n`, `a >> n` | `0 <= n` and `n` is less than the number of bits |
| `int(f)`, `i32(n)`, `byte(n)`, `char(n)` | The value fits the target type |
| Converting into a type with a condition ([5.6](#56-named-types-and-types-with-a-condition)) | The value meets the condition |
| `xs * n` | `n >= 0` |
| `s * n`, `s.repeat(n)` on text | `n >= 0` |
| `s.char_at(i)` | `0 <= i < len(s)`, and a character starts at byte `i` |
| `for i in a to b step s` | `s != 0` |
| Calling `f(...)` | `f`'s `requires` |
| `return` | The function's `ensures` |
| A loop with `invariant` | True before the loop and after every pass |
| `decreases` | The amount shrinks on every pass or call and never goes below zero |
| A class `invariant` | True after construction and after every non-private method |
| `assert (c)` | `c` |
| Writes inside `parallel` code | No two tasks write the same place, and none reads what another writes |
| Using a `ptr[T]` | It points at live memory of the right type and size |

The following are not obligations. They are always decided when compiling, and a failure is always an error: types, `fixed`, assigned-before-use ([6.6](#66-assigned-before-use)), complete patterns ([10.2](#102-rules)), the `ref` rules ([7.2](#72-parameters)), and using a `T?` as a `T` ([4.7](#47-maybe-nothing-types)).

### 11.2 Proved, checked or rejected

For each obligation the compiler first tries to prove it. What happens next depends on the kind of obligation and on whether the code is `strict` ([11.4](#114-strict)).

| Obligation | Proved | Not proved, ordinary code | Not proved, `strict` code |
|---|---|---|---|
| Built into an operation (index, divide, overflow, key, conversion, pointer), or the condition of a type | No test at run time | Checked at run time | Error |
| `requires`, `ensures`, `invariant`, `decreases`, class `invariant` | No test at run time | Checked at run time | Error |
| `assert` | No test at run time | Error | Error |
| Parallel writes do not collide | Allowed | Error | Error |

So in ordinary code a program is never rejected for want of a proof, except where you asked for one with `assert`, and for parallel writes, which cannot be tested cheaply while running.

An obligation that the compiler shows is certainly false, such as `fixed Index i = -1;` for `type Index = int where value >= 0`, is an error in any code.

The prover must never claim a proof it does not have. If it runs out of time or cannot decide, the obligation counts as not proved. The same holds for the Z3 solver, which the compiler asks about what the prover cannot settle when Z3 is installed ([11.7](#117-reach-of-the-prover)): only a proof from it counts.

### 11.3 Contracts

Contracts are optional. They state facts for the compiler to prove and then rely on.

```
int find(int[] xs, int target)
    requires len(xs) > 0
    ensures  result == -1 || 0 <= result < len(xs)
{
    for i, x in xs {
        if (x == target) { return i; }
    }
    return -1;
}

int gcd(int a, int b)
    requires a >= 0 && b >= 0
    decreases b
{
    | (_, 0) => return a;
    | (_, _) => tail return gcd(b, a % b);
}

int[] sorted_copy(int[] xs)
    ensures len(result) == len(xs)
    ensures forall (i in 0 to len(result) - 1) result[i] <= result[i + 1]
{ ... }
```

| Clause | Goes on | States |
|---|---|---|
| `requires c` | A function | What callers must make true before calling. Inside the function it is known. |
| `ensures c` | A function | What is true when the function returns. `result` is the returned value. `old(e)` is the value `e` had on entry. Callers then know it. |
| `invariant c` | A `while` or `for` loop, or a class | For a loop: true before it and after every pass. For a class: true whenever no method of the object is running. |
| `decreases e` | A loop or a recursive function | A whole number that shrinks on every pass or call and never goes below zero, which proves the loop or recursion finishes. |

- Conditions in contracts may only use expressions without side effects. The compiler works out which functions qualify; calling any other in a contract is an error.
- `forall (i in a to b) c` is true when `c` holds for every `i` in the range. `exists (i in a to b) c` is true when it holds for at least one. They are allowed only in contracts, `assert` and `check`.
- A contract that is not proved is tested while running ([11.2](#112-proved-checked-or-rejected)). For a `forall` this means running the loop it describes, which can be slow; the compiler warns when it does this.
- `decreases` on a `while` or C-style `for` loop is compared at the end of every pass with its value at the start of the pass. On a function it is compared at each call the function makes to itself: the measure for the new arguments must be smaller than the measure on entry, which must not be negative. A measure that fails the test at run time is a stop, so a loop or recursion with `decreases` cannot run forever. Functions that call each other in a circle are not covered.
- A class `invariant` may use the object's own fields. It is tested when the constructor finishes, and at the start and end of every method. Fields changed from outside between method calls are therefore caught at the next call.
- Inside a method the invariant is known at the start. The test at the start is proved, and left out, when the compiler can show that nothing breaks the invariant while no method is running. That needs four things. The invariant reads only the object's own fields: no fields of other objects, no calls, no `<` that runs a `less` method ([5.8](#58-operators-for-your-own-types)). Those fields are written only by the class's own methods and constructors, directly on the object: not from outside, not through `ref`, not in a lambda, a task or a generator. Wherever a method calls code that could come back into the class, the invariant is shown to hold before the call. Wherever an object is made by naming its fields, the invariant is shown for the values given. For every other class the test stays.
- `old(e)` is worked out when the function starts, before its body, and can be used only in `ensures`.
- A method that overrides another must work for everything the parent's `requires` allows, and must deliver everything the parent's `ensures` promises.

**Most code needs no contracts.** The compiler works out by itself:

- facts about loops, such as "`i` stays between 0 and `len(xs)`",
- what each function needs from its callers, by looking at the obligations in its body. When an index or a calculation in a function depends only on the function's parameters, as in `int get(int[] xs, int i) { return xs[i]; }`, every call is asked to show the need for its own arguments, through chains of calls if necessary. If every call can, the obligation is proved and no test is left; if one cannot, the test stays. This is done for functions all of whose callers are known: not for functions used as values, methods that can be overridden, functions that call themselves, or `strict` functions, which must state their needs with `requires`.

What a function's result is known to satisfy is not worked out in this version; say it with `ensures`.

Written contracts are for three purposes: demanding proof in `strict` code, stating what "correct" means beyond "does not stop", and describing foreign functions.

A condition that many functions would `require` of the same kind of value can be put on a type instead ([5.6](#56-named-types-and-types-with-a-condition)): `int cell(Board board, Coord row, Coord col)` with `type Coord = int where 0 <= value && value < 8;` needs no `requires`, and every caller that hands it a `Coord` has already met it.

### 11.4 `strict`

`strict` before a function means every obligation inside it must be proved. The function then contains no run-time checks at all, apart from any `check` statements you wrote yourself.

```
strict int sum(int[] xs) {
    int total = 0;
    for x in xs { total +%= x; }
    return total;
}
```

The build option `--strict` applies this to the whole program.

### 11.5 What the compiler knows

At each point in the program the compiler holds a set of facts known to be true there. Facts come from:

- the conditions of the enclosing `if`, `while` and `case` arms, and the negation of earlier ones,
- the pattern that matched, in a `case` arm and where `x is P` is known true: a list pattern gives the list's least length, a range its bounds, and the arm's `if` condition holds,
- `check`, `assert`, and the function's own `requires`,
- the `ensures` of functions that were called, and the `requires` of a method about the fields of its own object, which holds for the object it was called on once the call is made,
- a `forall (i in lo to hi) c` known to hold (from a `requires`, `check` or `assert`) about lists that do not change: where an element `xs[j]` is read with `lo <= j < hi` known, `c` holds with `j` for `i`. The lists must be parameters that are not `ref`, or locals given one value and never changed, and `c` may read only numbers, lengths, elements and such variables,
- what the body of a called function gives at every one of its `return`s, when the result is a whole number, a list or text: the numbers the result (or its length) lies between, and how it stands to the parameters as they were given, as in `0 <= result`, `result == n - 1` or `result <= i`. This holds for a call that is known to run that body: not for a call through an interface, a function value or a method that a subclass overrides, and not for a function's call to itself while its own body is being looked at,
- loop invariants, written or worked out, including how two counters stand to each other: where one moves by a known amount on every pass and another by an amount between known bounds, the second has moved by no more and no less than those bounds times the passes made (after `if (xs[i] > 0) { n++; }` in a loop over `i`, `n <= i`; after `k += 2` on every pass, `k == 2 * i`),
- the keys a map holds ([4.5](#45-maps-and-sets)): a key written in the map's literal, a key just given a value with `m[k] = v`, a key that `k in m` or `m.contains(k)` was found true of, a key of the map met in `for k in m` or in a list of its keys (`m.keys()`, `sorted(m.keys())`, a variable given one) while the map does not change, every key of a map that this map is a copy of, and constants that are all known keys. A key is known by the constant written or by the local variable that holds it, so `m[k]` after `if (k in m)` needs no test,
- which text is all ASCII: text written in the program, and text joined, sliced or formatted (`"#{n}"`) from ASCII text, numbers and truth values. Every byte of such text starts a character, so a slice inside it falls between characters,
- the bounds of `for i in a to b`, and `for i, x in xs` giving `0 <= i < len(xs)` and `x == xs[i]`,
- the values of `fixed` variables and literals, including `fixed` global variables whose value is a constant, and the lengths of `fixed` global lists and strings,
- the length of an array, which is the number in its type: `len(a)` is that number, and so is the bound of `for i, x in a`,
- the limits of types: a `byte` is between 0 and 255, a length is never negative,
- the conditions of types ([5.6](#56-named-types-and-types-with-a-condition)): wherever a value of a type with a condition is read, from a variable, a parameter, a field, an element, a pattern or a call, its condition holds,
- how built-in operations behave: `len(xs + ys) == len(xs) + len(ys)`, `len(xs[a to b]) == b - a`, `push` adds one to the length, storing into an element leaves it, and so on,
- a calculation that is tested while running: after the test, its result is known to fit its type,
- the values a struct or an object was created with, and what an `ensures` says about the fields of an object or of a `ref` argument,
- the `invariant` of a class, at the start of its methods and after a call before which it was shown to hold ([11.3](#113-contracts)),
- optionals: whether a variable or field holds a value, and which, after `x = v`, `x = none`, or a test against `none`. An `ensures` of the form `result == none || c` gives `c` to a caller once the caller has found that the result is not `none`.

Where the branches of an `if` meet again, the compiler keeps what holds on both sides: the bounds of each variable that changed, and how two changed variables stand to each other. After `if (c) { lo = mid + 1; } else { hi = mid; }` it still knows `lo <= hi` if that held at the end of each branch, and that `hi - lo` is smaller than it was before, which proves `decreases hi - lo` for a binary search.

The same holds for the two sides of `c ? a : b`, and for `min(a, b)` and `max(a, b)` on whole numbers: the value lies between the lowest and the highest that either side can be. So `v > 100 ? 100 : v < 0 ? 0 : v` and `min(100, max(0, v))` are both known to lie between 0 and 100.

`a || b` is shown by showing `a`, or `b`, or `b` where `a` is false.

### 11.6 When facts are dropped

A fact about a variable is dropped when the variable, or any part of it, is assigned or passed with `ref`.

Because lists, maps, structs and the other values can change only through their own name ([4.10](#410-values-and-shared-objects)), nothing else can invalidate a fact about them.

The condition of a variable's type is never dropped: each new value it is given meets it, and no part of it is changed on its own ([5.6](#56-named-types-and-types-with-a-condition)). Two reads of a changeable global of such a type may give different values, but each meets the condition.

Facts about the fields of a shared object, and about changeable global variables, are dropped whenever code runs that might write them. The compiler works out which functions write what: for a call it knows, which fields of which classes the call and the calls it makes may write. Only facts about those fields are dropped. A call through an interface or a function value, or a method that some class overrides, may write anything. An operator on a type of your own is a call of its method ([5.8](#58-operators-for-your-own-types)) and counts as one, also where `<` goes through a list or a tuple of such values.

What is known about an optional is dropped with the variable or field that holds it.

What is known about the keys of a map is dropped when the map may lose a key: by `remove`, `clear`, a new value for the whole map, or passing it with `ref`. Adding a key (`m[k] = v`) keeps it. A key known by the variable that holds it is forgotten when that variable changes, and a loop drops what its body may change: after `for k in m.keys() { ... m.remove(x); ... }`, `m[k]` is tested.

A class invariant known inside a method is dropped at a call that may change the object, unless it was shown to hold just before the call: then it holds again when the call returns.

### 11.7 Reach of the prover

| Stage | The prover handles |
|---|---|
| 3 | Whole-number arithmetic with `+`, `-`, comparison, and multiplication by constants. Truth values. Lengths. Branch conditions. Loop facts worked out automatically for ranges and simple counters. What functions need and deliver, across the whole program. |
| 6 | `forall` over a range, when its condition can be shown for an arbitrary position. A known `forall` about a list that cannot change (a parameter, a local given one value): where an element `xs[j]` is read and `j` lies in the range, the condition holds for it. `decreases` on loops and on a function that calls itself. Class invariants, known at the start of each method and proved there for classes that only change their own fields ([11.3](#113-contracts)). `old(...)`. Fields of objects one by one: changing one field leaves what is known about the others, and a call that changes no object leaves all of it. What holds on both sides where branches meet, including how two changed variables stand to each other. Optionals: `none` or not, and the value held. Products that share a factor (stage 3 already). Counters that move together through a loop. Keys known to be in a map. Text known to be ASCII, for slices. |

The conditions of types are facts like any other, and are proved with the same reach as the other obligations: whole numbers, lengths of lists and text, and fields of structs. A condition about anything else, such as a `float`, a `bool`, whether an optional is `none`, which case a datatype value is, the parts of a tuple or the length of a map or set literal, is tested at run time when a value is converted into the type. (Converting from a type that already carries the condition is free and tests nothing.)

Not in this version, and so always tested at run time or unavailable: using a known `forall` about a list that can change, or whose condition reads something that can change, `exists` (tested by its loop), termination of functions that call each other in a circle, completeness of `case` arms that have conditions, completeness of `case` arms using the condition of the type that is matched, and pointers ([12.4](#124-pointers-provisional-stage-6)).

**Z3.** When the Z3 solver is installed, an obligation the prover cannot show is put to Z3 as well: the facts known at that point ([11.5](#115-what-the-compiler-knows)) about the values the obligation reads, taken as whole numbers, each product of two unknown values as the product it is, and the negation of the obligation. If Z3 answers that these cannot all hold, the obligation is proved, exactly as if the prover had shown it: no test at run time, no error in `strict` code or for an `assert`, and a need passed to the callers ([11.3](#113-contracts)) is met. Any other answer (values that break it, no answer within its limit, or no Z3) leaves the obligation as it was. Z3 thus settles what holds only of whole numbers, such as `2 * i + 1 != 2 * j`, and facts about products, such as `k * k >= 0`, `i * i < n * n` where `0 <= i < n`, or that `i * w + j` cannot overflow where `i` and `w` are at most 100,000, which the prover's own method misses. It is told nothing the prover does not already hold to be true, so a proof from it rests on the same facts.

- Only obligations are put to Z3, and only those the prover could not show; never the questions the prover asks itself on the way, where branches meet or to find what holds through a loop. A question asked twice in one compile is answered once.
- Each question has a fixed limit of work, so a program gets the same answers on any machine; a limit of time stands behind it for a machine much slower than usual.
- The compiler runs the program named by the environment variable `CSAFE_Z3`, or else `z3` from `PATH`, once per compile. Without it, every obligation is decided as without Z3, and `--explain` says in a line that Z3 was not used. `--no-z3` leaves Z3 out.
- Z3 is optional: what a program does never depends on it. Only how many tests are left at run time does.

No prover can settle every question; that is a mathematical limit. Whatever is not proved is handled as in [11.2](#112-proved-checked-or-rejected).

### 11.8 Stops

A stop happens when a run-time check fails, memory runs out, or the stack runs out.

```
shop.csafe:21:18: stop: index 7 is out of range for a list of length 5
   |
21 |     return prices[i];
   |            ~~~~~~^~~
   = help: build with `--trace` to see the calls that led here
```

- The report goes to the error output. Its first line has the file, line and column and says what happened; under it come the line of source and a marker, drawn as in the compiler's own messages ([17.2](#172-messages)). The program carries these lines with it: it does not read the source file when it stops.
- A condition that fails (`requires`, `ensures`, `check`, `assert`, `invariant`, `decreases`) adds a note with the values in it: `` = note: `lo` is 9, `hi` is 4 ``. Shown are variables, fields, `len` of those, `result` and `old(e)`, when their type is a number, `bool`, `char`, `string`, a datatype without data, or `T?` of those. Nothing is called or indexed again to show a value. Text longer than about 40 bytes is cut and ends in `...`; at most four values are shown, each once, in the order they are written. A `decreases` also says the measure it had before. The values are read only once the condition has failed.
- Output already printed is flushed. The exit status is 70.
- A stop cannot be caught or resumed. In parallel code or in a spawned task it stops the whole program, whatever the other threads are doing, and a thread waiting for the task does not wait any longer. When several tasks stop at the same moment, one of them reports.
- The report is coloured when the error output is a terminal, unless `NO_COLOR` is set.

**A failed `requires`** is the caller's mistake, so its report names the call: the place, line of source and marker are those of the call, and the `requires` follows as a note, with its line of source and the values. This holds for a call of a library function as for any other, and for an operator that is a call of a method ([5.8](#58-operators-for-your-own-types)), such as `m[k]`.

```
shop.csafe:30:17: stop: requires failed
   |
30 |         sum += price_of(prices, n);
   |                ^^^^^^^^~~~~~~~~~~~
shop.csafe:3:14: note: `price_of` requires this
  |
3 |     requires i < len(prices)
  |              ~~^~~~~~~~~~~~~
  = note: `i` is 7, `len(prices)` is 5
  = help: build with `--trace` to see the calls that led here
```

- The `requires` is tested where the function starts, as before. A call whose `requires` the compiler could not prove writes its place down just before the call (one write to memory), with or without `--trace`, and the function takes it on its way in. A call whose `requires` is proved, and a function whose `requires` is proved at every call, cost nothing for this.
- A function called through its value (a lambda, a function declared in a block, a named function passed as a value, a method without a body in its class, or one that is overridden) does not know its call. Its report is at the `requires`, as for any other condition, and `--trace` shows the calls. So is the report of a generator, which tests its `requires` when the first value is asked for ([7.6](#76-generators)).

A program built with `--trace` also lists the calls that led to the stop, the newest first. The first call is shown with its line of source; the others take a line each:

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

- A note with the values of a failed condition comes before the calls, under its line of source.
- After a failed `requires`, the call the report starts with is listed again as the newest call, on one line, since its line of source is shown already.
- Each line names the function the call is written in: `name`, `Type.name` for a method, `Type` for a constructor. A function value is named by the function it is written in.
- A generator's code runs when its `seq` is read, so a stop inside a generator is traced back to the `for` or `next()` that read it. A stop inside a parallel task is traced back through the calls that led to the parallel form. A stop inside a spawned task lists the task's own calls, starting at the function that was spawned, and ends with `` note: spawned from `main` `` at the place of the `spawn`.
- A call made many times in a row, as when a function calls itself, is listed once with the count (`` called from `walk`, 37 times in a row ``). At most twelve lines are listed; the calls before them are counted (`and 19 calls before these`). The program keeps the newest 256 calls.
- A `tail return` leaves no call behind ([7.3](#73-returning)), so it leaves none in the list either.
- With `--trace`, each call writes down where it is made from and takes the note away when it returns. A program that does little besides calling (the `fib` benchmark) takes about twice as long; programs whose time goes into loops are not measurably slower. Without `--trace` a program pays nothing for this; only a call that may fail a `requires` writes its place down, as above.

| Cause | Message after `stop: ` |
|---|---|
| Index | `index 7 is out of range for a list of length 5` (or `a string of length 5`, `an array of length 5`) |
| Slice | `slice 2 to 9 is out of range for a list of length 5` (or `a string of length 5`) |
| Slice inside a character | `slice 1 to 2 splits a character` |
| `pop`, `xs[-k]` | `the list is empty`; `index -3 is out of range for a list of length 2` |
| Map key | `key "x" is not in the map` (the key in its quoted text form); only when `m[k]` is read, since a change adds the key ([4.5](#45-maps-and-sets)) |
| Divide, remainder | `division of 10 by zero`, `remainder of 7 by zero` (the number that was to be divided) |
| Overflow | `whole-number overflow: 3037000500 * 3037000500 does not fit in int` (the operands, then the type); `whole-number overflow: -(-128) does not fit in i8`; `x += y` gives the value of `x` before |
| Shift | `shift by 70 is out of range` |
| Conversion | `300 does not fit in byte` (value, then target type) |
| Type with a condition | ``the value does not meet the condition of `Index`: `value >= 0` ``; the value follows in a note |
| `xs * n` | `cannot repeat a list -1 times` |
| `s * n` on text, `s.repeat(n)` | `cannot repeat text -1 times` |
| `s.char_at(i)` | `byte 2 is inside a character, not at its start` |
| List to array | ``a list of length 2 cannot be converted to `int[3]` `` |
| `check` | `check failed`, or the message given after `else` |
| Foreign code | `Python error: KeyError: 'name'`; `a Python value of type `str` cannot become a whole number`; `C++ exception: ...`; `text with a zero byte in it cannot be passed to C`; `C gave back no text (a null pointer) where a `string` was declared` |
| `assert`, contracts tested at run time | `assert failed`, `requires failed`, `ensures failed`, `invariant failed`, `decreases failed: this loop or recursion is not getting closer to its end`; the values follow in a note |
| Stripe of a parallel loop, when the prover is turned off | `a pass of a parallel loop reached index 9, outside its own part of the list` |
| A `seq` asked from inside its own generator | ``a `seq` was asked for its next value while it was still working out the previous one`` |
| Channel ([13.7](#137-channels)) | `send on a closed channel`; `this channel is closed already`; `a channel needs room for at least one value, but 0 was asked for` |
| Threads that all wait ([13.8](#138-threads-that-wait-for-each-other)) | `every thread is waiting, so none can go on: this one waits for a value from the channel` (or `for room in the channel`, `for the task to finish`); at the end of `main`, without a place, `` ...: `main` has returned and waits for the tasks it spawned `` |
| `spawn` | `the system refused to start another thread` |
| Stack, memory | `out of stack`, `out of memory` (these two are printed without a location; with `--trace`, the calls are listed all the same) |

### 11.9 The proof report

`--explain` prints what happened to every obligation.

```
shop.csafe
  sum       4 obligations   4 proved
  last      1 obligation    0 proved   1 checked   line 14: index
  main      6 obligations   5 proved   1 checked   line 30: overflow
foreign code: none
total: 11 obligations, 9 proved, 2 checked at run time
```

An obligation the Z3 solver settled ([11.7](#117-reach-of-the-prover)) is counted as proved, and how many of the proved ones it settled follows in brackets, for each function and in the totals: `12 proved (3 by z3)`. When Z3 was to be asked and could not be (not installed, or not answering), a line before the total says so: `` z3: not used: no `z3` program was found ``.

The functions of the standard library that the program uses are counted in one line, `standard library used: 263 obligations, 211 proved, 52 checked at run time`, and are not in the total. `--explain-library` lists them as well, after the program's, under `standard library: json` and the like.

A failed proof that is an error says three things, in the words of the program: what could not be shown, values that nothing rules out (when the compiler can find some), and where the missing fact could be stated.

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

The example is found by trying small and extreme values for the variables the missing fact depends on, and keeping the first set that every known fact allows and that breaks it. It is an example of what the compiler cannot exclude, not a claim that the program reaches it. The help line depends on where the values come from: a `requires` when they are all parameters of the function, otherwise a test, a loop `invariant`, or the `ensures` of the function that produced them.

### 11.10 Checking the prover

The build option `--checked` puts a run-time test back on every obligation the compiler claims to have proved. A program that stops under `--checked` where the ordinary build does not has found a bug in the compiler; the stop message is the usual one for that obligation. The test suite runs every program this way.

The two code generators ([17.4](#174-two-code-generators)) must also agree exactly, which cross-checks each against the other.

---

## 12. Memory

### 12.1 Automatic management

Memory is obtained and released automatically. There is no `malloc`, `free`, `new` or `delete`, and no garbage collector that pauses the program.

- A value that does not outlive the function that made it lives on the stack.
- Storage that is shared or outlives its function (list contents, text, map tables, class instances, closures) carries a count of how many places use it, and is released the moment the count reaches zero.
- The compiler removes count updates it can show are unnecessary, which is most of them.
- Running out of memory is a stop.

### 12.2 Cheap copies

Copying a list, map, set or string ([4.10](#410-values-and-shared-objects)) only adds a user to the shared storage. The storage is actually copied when one user changes it while others remain. Where the compiler can show there is only one user, as with a local list that was never copied, a change costs nothing extra.

Text cannot be changed, but `s = s + t` and `s += t` add `t` to the storage of `s` itself when `s` is its only user, as `push` does for a list; the storage keeps room to spare for the next addition. Nothing a program can see differs from making a new string: any other user of the old text (a variable, an element, a task) means it is copied first.

### 12.3 Cycles

If shared objects refer to each other in a loop, their counts never reach zero and they are never released. This is a leak, not a safety problem.

Mark one direction of the loop `weak`. A `weak` field does not keep its target alive, and reading it gives a `T?` that is `none` once the target is gone.

```
class Node {
    Node[] children = [];
    weak Node? parent;
}
```

A `weak` field belongs to a class and has the type `SomeClass?`. Assigning to it and reading it look like any other field.

The build option `--leak-check` reports, when `main` returns, how many class instances are still alive, by class.

### 12.4 Pointers *(provisional, stage 6)*

*Not in this version of the compiler. Foreign code is given memory through lists of numbers and its own types ([15.3](#153-c)).*

A `ptr[T]` is the address of a `T`, or of a run of them. It exists for foreign code and for hand-built data structures.

- Every use of a pointer has the obligation that it points at live memory of the right type and size.
- Like any obligation it is proved, or else checked: an unproved pointer carries its bounds and a liveness tag, and is tested when used.
- There is no unchecked way to use a pointer in CSafe code.

---

## 13. Parallel code

*Stage 4.*

### 13.1 Forms

```
parallel for i, x in xs {              // passes of the loop run as separate tasks
    out[i] = slow(x);
}

parallel for x in xs reduce (total: +) {
    total += weight(x);
}

fixed squares = parallel [x * x for x in xs];

parallel {                             // each statement is a task
    left  = sort(lower);
    right = sort(upper);
}
```

Every form finishes all of its tasks before the program continues past it.

- A parallel loop or comprehension goes through a list, an array or a range. In a comprehension the first `for` runs in parallel and the rest of it runs inside each pass; the result keeps the order of the input.
- `break` and `return` cannot leave a parallel body. `continue` ends the current pass.
- A parallel form met while a task is already running does its work inside that task, in order.

### 13.2 Rules

Inside a parallel body, a task may:

1. read anything that no task changes,
2. change variables declared inside the body,
3. change a variable declared outside, or an element or field of one, **if the compiler proves no other task touches the same place**,
4. update a `reduce` variable,
5. use a `Mutex` or `Atomic` value.

Anything else is an error. This is decided entirely when compiling ([11.2](#112-proved-checked-or-rejected)); there is no run-time race detection.

What counts as proved for rule 3:

- **A pass's own element.** In `parallel for i, x in xs` the position `i` is different in every pass, and so is the value in `parallel for i in a to b`. A pass may read and change `out[i]`, and anything inside it (`rows[i][j]`, `rows[i].push(v)`, `bump(ref out[i])`), and the same through fields of an outer struct (`grid.cells[i]`).
- **A pass's own stripe.** For a table kept in one list, `m[i * w + j]` belongs to pass `i` when `w` is the same in every pass and the prover shows `0 <= j < w`. If it cannot show that, the program is rejected. A `fixed` global is the same in every pass.
- **Arrays.** Both rules hold for an array as they do for a list. With `float[rows][cols] m`, pass `i` of `parallel for i in 0 to rows` may read and change `m[i]` and every `m[i][j]`: a row of a two-dimensional array is the pass's own element. A table kept in one array follows the stripe rule.
- **Different variables.** The statements of a `parallel { }` block may each change variables, or fields of an outer struct, that no other statement of the block uses. A variable that a statement always assigns counts as assigned after the block.
- Reading the length of a list whose elements the passes change is allowed. Reading the list as a whole, or an element at some other position, is not.

The compiler works out what each called function changes, through every call, and applies the rules to the calls too. In particular a task cannot, directly or through a call:

- change a global variable,
- change a field of a class instance. Class instances are shared, and in version 1 the compiler does not try to show that an instance is reachable from only one task. Constructors may fill in the object they are creating.
- take a value from a `seq` that was made outside the task.

### 13.3 `reduce`

`reduce (name: op)` gives each task a private copy of the variable, starting from the operator's neutral value, and combines the copies into the variable at the end. Operators: `+`, `*`, `min`, `max`, `&&`, `||`, and `+` on lists, which keeps the order of the loop. Several variables can be listed: `reduce (total: +, worst: max)`. The variable is a number, a list or a `bool`: a type with its own `add` ([5.8](#58-operators-for-your-own-types)) is refused, because nothing says what its neutral value is or that its parts may be joined in any grouping. Let each pass store its value in a list at its own position, and combine them after the loop.

A loop of *n* passes is cut into chunks, and a task is one chunk. The cut and the combining order depend only on *n*, never on how many processor cores ran the loop, so the result is the same on every run. For floating-point numbers it can differ in the last digits from adding in loop order.

### 13.4 Locks

```
Mutex[int[]] results = Mutex([]);

parallel for x in xs {
    fixed r = slow(x);
    lock (results) as list {
        list.push(r);
    }
}
```

A `Mutex[T]` holds a value that only one task at a time can reach, through `lock`. Inside the body the name stands for the value itself and can be changed. An `Atomic[int]` is a counter: `Atomic(0)`, then `add(n)` (which gives the new value), `get()` and `set(v)`, all safe to call from any task. Both are shared like class instances: copying one gives another name for the same thing.

Locks make collisions impossible. They do not prevent two tasks from waiting on each other forever. `give` is not allowed inside `lock`.

### 13.5 Workers

Tasks run on a pool of worker threads, one per processor core by default. The environment variable `CSAFE_THREADS` overrides the number. While tasks are running, the counts that manage memory are updated atomically; programs without parallel code do not pay for this.

The pool starts when the program reaches its first parallel form. A worker has a stack of 8 MB. A task that runs out of stack stops the program with `out of stack`, as the main thread does ([11.8](#118-stops)).

### 13.6 Threads: `spawn` and `Task`

The parallel forms finish all their tasks before the program goes on. `spawn` starts one call on a thread of its own and goes on at once:

```
int count_primes(int lo, int hi) { ... }

fixed Task[int] low = spawn count_primes(0, 50000);
fixed Task[int] high = spawn count_primes(50000, 100000);
print(low.join() + high.join());
```

- `spawn` is followed by a call: of a function, of a method of a struct or datatype, of a lambda or of a function value, as in `spawn work(x)`, `spawn p.dist()` or `spawn f(3)`. Not of a constructor. Its value is a `Task[T]`, where `T` is what the call gives; a call that gives nothing gives a `Task[void]`. `spawn work(x);` as a statement starts the call and keeps no `Task`.
- The arguments, the value the method is called on, and the function value that is called are worked out on this thread, in the order they are written ([9.2](#92-order-of-evaluation)). The new thread gets copies of them.
- `t.join()` waits until the call has finished and gives a copy of its result. It may be called again, and from any thread that has the `Task`; each call gives the same result. `join()` of a `Task[void]` gives nothing.
- A `Task` is made only by `spawn`. Like a `Mutex`, it is shared: copying it gives another name for the same task.
- When `main` returns, the program waits for every task that is still running. `exit(n)` ends the program at once, whatever its other threads are doing.
- Each task runs on a thread of its own, made for it or left over from a task that has finished. A thread has a stack of 8 MB.
- A spawned call may use the parallel forms. While another thread's parallel form has the workers, the passes run in order on the task's own thread.
- From the first `spawn` to the end of the program, the counts that manage memory are changed atomically ([13.5](#135-workers)). A program that does not spawn does not pay for this.

**What may go to another thread.** A value that goes to the new thread, or comes back from it through `join` or a channel ([13.7](#137-channels)), must not hold an object that can be changed in place by whoever holds it. Such an object stays with the thread that made it.

| May go | Stays with the thread that made it |
|---|---|
| Numbers, `bool`, `char`, `string`, ranges | Class instances |
| Lists, arrays, maps, sets, tuples, optionals, structs and datatypes of these | A `seq`: it runs in the thread that made it |
| Values of a named type or a type with a condition on these ([5.6](#56-named-types-and-types-with-a-condition)) | Python values and types from foreign code |
| `Mutex`, `Atomic`, `Channel` and `Task` of these: they are made to be shared | A value that holds any of the above, at any depth, such as `Account[]` or a struct with a field of a class |

Values are copied on assignment ([4.10](#410-values-and-shared-objects)), so a list given to a task is the task's own: what the task changes, the giver does not see, and the other way round. The storage is shared until one side changes it, as always.

A function value may carry objects with it, in the variables it captured ([7.5](#75-lambdas-and-closures)). As the callee or an argument of `spawn` it is allowed when the compiler can see that it carries none: a named function, a lambda written there, a function declared in a block ([7.9](#79-functions-declared-in-a-block)), or a variable whose type no lambda of the program with captured objects has. A function value is never the result of a `Task` nor carried by a channel.

**What the spawned code may use.** The code a spawned call runs, through every call it makes, may use the globals that are `fixed` and hold no object. A global that can change belongs to the first thread: two threads could use it at the same moment. The compiler follows every call: of functions and methods, through overridden methods and function values (any function that could be the one called), and the `less` and `to_text` that sorting, comparing and printing run ([5.8](#58-operators-for-your-own-types)). Python runs on the first thread only, so spawned code cannot use it.

```
int rounds = 0;

int play(int n) {
    rounds += 1;
    return n * 2;
}

fixed t = spawn play(3);    // error: the spawned code would use the global variable `rounds`, which is not `fixed`
```

**Also refused.**

- A `ref` argument: the new thread would change the variable while this one goes on. Let the function give the new value back, and take it with `join()`.
- A method of a struct that changes the struct it is called on: the new thread has a copy of the struct.
- `spawn` in the starting value of a global, and in a contract ([11.3](#113-contracts)), which must not do anything.

All of this is decided when compiling ([11.2](#112-proved-checked-or-rejected)); nothing about sharing is tested while the program runs.

### 13.7 Channels

A `Channel[T]` is a queue of values between threads, with room for a fixed number of them:

```
void squares(int n, Channel[int] out) {
    for i in 1 to n + 1 { out.send(i * i); }
    out.close();
}

fixed out = Channel[int](4);
spawn squares(10, out);
for x in out { print(x); }      // 1, 4, 9, ... 100, then the loop ends
```

- `Channel[T](n)` makes a channel with room for `n` values; `Channel(n)` where the type is known from where it is used, as in `Channel[string] c = Channel(8);`. `n` is at least 1: a literal below that is an error, and a value below that a stop.
- `c.send(v)` puts a copy of `v` at the end, and waits while the channel is full.
- `c.receive()` takes the value at the front as a `T?`, and waits while the channel is empty. It gives `none` when the channel is closed and empty, and only then.
- `c.try_receive()` does the same without waiting: `none` when the channel is empty at that moment.
- `c.close()` says that nothing more will be sent. Values already sent can still be received. A channel is closed once: by whoever knows that the last value has been sent.
- `for x in c` receives until the channel is closed and empty.
- Values come out in the order they went in. With several senders, the values of each keep their order.
- A channel is shared, like a `Mutex`: copying it gives another name for the same channel, and any number of threads may send and receive.
- What a channel carries must be able to go to another thread ([13.6](#136-threads-spawn-and-task)). This is checked where the type is written and where a channel is made, also in each copy of a function that leaves out its types.

Sending on a closed channel and closing it twice are stops ([11.8](#118-stops)).

Neither a `Task` nor a `Channel` has a `close` that `using` takes ([8.9](#89-using)). A task has nothing to close. Closing a channel is a message to its receivers, which only the last sender can give; a channel shared by several senders must not be closed when one of them leaves a block. A type of the program can have `void close()` and close a channel it holds, where that is the meaning wanted:

```
struct Sender {
    Channel[int] out;
    void close() { out.close(); }
}
```

A type with a condition cannot hold a `Task` or a `Channel` ([5.6](#56-named-types-and-types-with-a-condition)): what is in them changes from elsewhere.

### 13.8 Threads that wait for each other

`join`, `send` and `receive` wait, and so does the end of `main` for the tasks still running. When every thread of the program is waiting in one of these, none of them can ever go on. The program then stops ([11.8](#118-stops)). The first thread reports, at the place where it waits:

```
fixed a = Channel[int](1);
fixed b = Channel[int](1);
spawn relay(a, b);          // receives from `a` until it is closed, and sends to `b`
a.send(1);
print(b.receive());         // 2
print(b.receive());         // stop: every thread is waiting, so none can go on: this one waits for a value from the channel
```

- This holds with one thread too: a `receive` on an empty channel that no other thread can reach stops at once.
- A thread waiting for a `lock` ([13.4](#134-locks)), or for the passes of a parallel form, is not counted as waiting. A program stuck there is not found, and keeps waiting.
- Passes of a parallel form that wait for each other through a channel can be stuck when there are fewer workers than passes that wait: the passes of a form are not promised to run at the same time.


---

## 14. Modules

Each file is a module, named after the file.

```
import geometry;                        // then: geometry.area(s)
import geometry as geo;                 // then: geo.area(s)
import area, Shape from geometry;       // then: area(s)
import net.http;                        // the file net/http.csafe
```

- Everything declared at the top of a file is visible to files that import it, unless marked `private`.
- Modules are looked for next to the importing file, then in the standard library.
- Modules may import each other in a cycle.
- A name brought in with `from` that clashes with another visible name is an error.
- A case of a datatype of an imported module is written `geometry.Circle`, `geometry.Shape.Circle`, or bare where the type wanted is the datatype ([5.2](#52-datatypes)).

---

## 15. Foreign code

*Stage 5.*

### 15.1 Principles

- Foreign code cannot be proved. Whatever is declared about it is **trusted**, not checked.
- Values crossing the boundary are converted, and each conversion that can fail is checked at run time. A value declared with a type that has a condition ([5.6](#56-named-types-and-types-with-a-condition)) is tested against it as it comes back, and a `Py` value as it is converted into such a type. (Inside an `import c` or `import cpp` block, `type Name = c type;` is something else: it names a foreign type.)
- A program with foreign imports no longer has the unconditional guarantee of [1.1](#11-the-guarantee). The guarantee then holds as long as the foreign code behaves as declared and does not itself corrupt memory.
- Every foreign import and every trusted declaration is listed in the proof report.
- Programs that use foreign code are linked with the system's libraries. Programs that do not are fully self-contained.
- Foreign imports are written with the other imports, at the top of the file. What they declare belongs to the importing module like anything else declared there.

### 15.2 Python

```
import python numpy as np;
import python json;

float[] areas = [3.1, 12.5, 6.0];
float mean = np.mean(areas);
Py doc = json.loads(text);
string name = doc["name"];
```

- Any module of the Python that `python3-config` describes can be imported, including every package installed with pip for it, and the packages of an active virtual environment. The interpreter is built into the program.
- A value from Python has the type `Py`. Reading an attribute of it (`m.shape`), calling it (`f(x)`), calling a method (`m.sum()`), indexing it (`doc["name"]`), and `+ - * / %` on it give another `Py`. Comparisons give a `bool`, `len(x)` gives an `int`, and `for x in p` goes through anything Python can loop over. `p[k] = v` and `p.name = v` store into it. `/` here is Python's division.
- Using a `Py` where a CSafe type is wanted converts it and checks it: numbers, `bool`, `string`, `char`, lists, maps, tuples, and `none` for `T?`. A Python list, tuple, array or other sequence becomes a list. A value of the wrong kind is a stop, and so is a whole number that does not fit. As a condition, a `Py` is true or false by Python's own rules. `int(p)`, `float(p)` and `string(p)` convert explicitly.
- CSafe values passed to Python are converted the other way. Lists, maps and tuples are copied in both directions.
- A Python error is a stop that shows the Python error. To handle it instead, `Py.attempt(() => ...)` runs the function and gives a `T or string`: `Ok` with its value, or `Err` with the error's text.
- Calls into Python from parallel code run one at a time, because Python itself allows only one.
- Python functions cannot be given keyword arguments or CSafe functions.

### 15.3 C

```
import c "<sqlite3.h>", "shapes.h" link "sqlite3" {
    type Rect = rect*;
    i32 sqlite3_libversion_number();
    float cos(float x);
    Rect rect_new(float w, float h);
    string? getenv(string name);
    i32 abs(i32 x) requires x > -2147483648 ensures result >= 0;
    int twice(int x) = "2 * $1";
}
```

The block lists the C functions to use, written with CSafe types. A header in `<...>` is a system header; any other is looked for next to the source file. `link` names libraries to link.

| CSafe | C |
|---|---|
| `int`, `i32`, `i16`, `i8`, `byte`, `u16`, `u32`, `u64` | `long`, `int`, `short`, `signed char`, `unsigned char`, ... of the same size |
| `float`, `f32` | `double`, `float` |
| `bool`, `char` | `bool`, a 32-bit code point |
| `string` | Zero-terminated text. Going to C, text with a zero byte inside is a stop. Coming back it is copied, and a null pointer is a stop. |
| `string?` | The same, with `none` for a null pointer |
| a list of numbers, such as `int[]` | A pointer to the first element, for the length of the call. Pass the length as another argument. With `ref`, C may change the elements. |
| `ref` number | A pointer to the caller's variable |
| `type Name = c type;` | The C type itself, usually a pointer. CSafe code can hold and pass such a value but not look inside it. `Name?` is `none` for a null pointer. |

A declaration may end in `= "expression"`: the C expression to use instead of a plain call, with `$1`, `$2`, ... for the arguments.

A foreign declaration may carry `requires` and `ensures`. Calls must meet the `requires` like any other; the `ensures` is trusted. With `--checked` it is tested as well.

### 15.4 C++

```
import cpp "<vector>", "<algorithm>" {
    type IntVec = std::vector<int64_t>;
    void IntVec.push_back(int value);
    int  IntVec.size();
    void sort_desc(IntVec v) = "std::sort($1.begin(), $1.end(), std::greater<int64_t>())";
    int[] to_list(IntVec v) = "$1";
}

fixed v = IntVec();
v.push_back(3);
```

The block names the C++ types, functions and methods to use, written with CSafe types. The compiler writes a small C++ wrapper for exactly those, and builds it with the system C++ compiler.

- `type Name = c++ type;` names a concrete type, such as `std::vector<int64_t>`. `Name()` makes an empty one. A value is shared, like a class instance, and the C++ object is destroyed when its last holder is gone.
- `Name.method(...)` declares a method, called as `v.method(...)`. Any other declaration is a function.
- A declaration may end in `= "expression"`: the C++ expression to use, with `$1`, `$2`, ... for the arguments and `$0` for the object of a method. This is how algorithms, constructors with arguments, operators and anything else that is not a plain call are reached.
- Numbers and `bool` pass as they are. A `string` is copied to and from `std::string`. A list of numbers is copied into a `std::vector` on the way in, and from any C++ container on the way out.
- A C++ exception that reaches the boundary is a stop that shows its message.

Only concrete uses of templates can be named. Arbitrary template code cannot be called.

---

## 16. Standard library *(provisional)*

The standard library is written in CSafe. This list is the planned starting point.

**Always available**

| Name | Does |
|---|---|
| `print(x)`, `write(x)` | Print the text form of `x`, with or without a line end |
| `len(x)` | Length of a list, string, map, set or range |
| `min(a, b)`, `max(a, b)`, `abs(x)` | |
| `zip(xs, ys)` | A `seq` of pairs |
| `reversed(xs)`, `sorted(xs)`, `sorted_by(xs, key)` | New list; `sorted_by` as `sort_by` below |
| `parse_int(s)`, `parse_float(s)` | [4.2](#42-numbers) |
| `read_line()` | One line of input as a `string?` |
| `read_all()` | The rest of the input as a `string`; empty at the end |
| `eprint(x)` | Print the text form of `x` and a line end to standard error |

**List methods**

| Method | Gives | Notes |
|---|---|---|
| `push(v)`, `insert(i, v)`, `clear()` | nothing | Change the list |
| `pop()`, `remove_at(i)` | the removed element | Change the list |
| `sort()`, `reverse()` | nothing | Change the list in place. `sort` needs elements with an order and keeps equal elements in their original order (it is stable). |
| `sort_by(key)` | nothing | Sorts in place by the value `key` gives for each element, as in `people.sort_by(p => p.age)`. The key is any type with an order ([5.8](#58-operators-for-your-own-types)), worked out once for each element. Stable: elements with equal keys keep their order. A key of several parts is a tuple: `p => (p.age, p.name)`. |
| `contains(v)` | `bool` | Same as `v in xs` |
| `index_of(v)` | `int?` | `none` if absent |
| `first()`, `last()`, `min()`, `max()` | `T?` | `none` for an empty list |
| `min_by(key)`, `max_by(key)` | `T?` | The first element whose key is the least, or the largest; `none` for an empty list |
| `map(f)`, `filter(f)` | a new list | |
| `reduce(f, start)` | the folded value | `f` takes the value so far and an element |
| `sum()` | `T` | For lists of numbers |
| `join(sep)` | `string` | For lists of strings; `sep` defaults to `""` |

**String methods**

| Method | Gives | Notes |
|---|---|---|
| `split(sep)` | `string[]` | An empty `sep` splits into characters |
| `trim()` | `string` | Removes spaces, tabs and line ends from both ends |
| `find(part)` | `int?` | Byte position of the first occurrence |
| `contains(part)`, `starts_with(p)`, `ends_with(p)` | `bool` | |
| `replace(a, b)` | `string` | Every occurrence |
| `upper()`, `lower()` | `string` | Change the letters a to z only |
| `chars()` | `char[]` | |
| `bytes()` | `byte[]` | |
| `char_at(i)` | `char` | The character that starts at byte `i` ([4.3](#43-text)) |
| `repeat(n)` | `string` | The same as `s * n` |
| `pad_left(width, fill = ' ')`, `pad_right(width, fill = ' ')` | `string` | Adds `fill` on that side until there are `width` characters. Longer text stays as it is. |
| `lines()` | `string[]` | Splits at `\n` and `\r\n`. A line end at the very end does not start another line. |
| `is_empty()` | `bool` | |

**Map and set methods**

`get(k)`, `remove(k)`, `contains(k)`, `clear()`, `keys()`, `values()`, `items()` on maps; `add(v)`, `remove(v)`, `contains(v)`, `clear()`, `items()` on sets. `keys()`, `values()` and `items()` give lists, in the order of [4.5](#45-maps-and-sets): `items()` of a map gives its pairs `(k, v)`, of a set its elements. (The `items()` of a type of the program that lists `Iterable` gives a `seq` instead, which `for` goes through ([5.8](#58-operators-for-your-own-types)).)

**Modules**

| Module | Holds |
|---|---|
| `math` | `sqrt`, `pow`, `exp`, `log`, `log2`, `log10`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `floor`, `ceil`, `round`, `trunc` (all take and give `float`), and the constants `pi` and `e`. |
| `fs` | `read_file(path)`, `read_lines(path)`, `write_file(path, text)`, `append_file(path, text)`, `list_dir(path)`, `remove(path)`, `make_dir(path)`: each gives a `T or string`, whose error is a message. `read_bytes(path)` and `write_bytes(path, data)` are the same for a whole file of bytes. `file_exists(path)` gives a `bool`. `open(path, mode = "r")` gives a `File or string`; see below. |
| `process` | `run(program, args = [], input = "")` gives an `Output or string`. `start(program, args = [])` gives a `Process or string`. See below. |
| `os` | `args()`: the program's arguments. `env(name)`: an environment variable as a `string?`. `exit(status)`. |
| `time` | `now()`: seconds since 1970. `clock()`: a clock that only moves forward, for measuring. `sleep(seconds)`. |
| `random` | `random()`: a `float` from 0 up to 1. `rand_int(lo, hi)`. `choice(xs)`. `shuffled(xs)`. `seed(n)` makes the sequence repeat. |
| `json` | The datatype `Json` (`Null`, `Bool`, `Int`, `Num`, `Str`, `Arr`, `Obj`). `parse(text)` gives a `Json or string` and reads all of JSON (RFC 8259); an error says the line and column and what was expected. Whole numbers that fit an `int` are `Int`, other numbers `Num`. An object is a map, so it keeps its keys in the order written. Arrays and objects may nest 256 levels deep (`max_depth`); deeper text is an `Err`. `to_text(v)` gives compact text, `pretty(v, indent = 2)` text on several lines; both read back as the same value. `field(v, key)`, `item(v, i)` and `lookup(v, "a[0].b")` give a `Json?`. `as_bool`, `as_int`, `as_float`, `as_string`, `as_list`, `as_map` give an optional. `kind(v)` names the kind. The cases are written `json.Null`, `json.Arr(...)`. |
| `path` | POSIX paths as text; none of them touches the disk. `is_absolute(p)`, `join(a, b)`, `join_all(parts)`, `dir(p)`, `base(p)`, `stem(p)`, `ext(p)`, `split(p)` (the pair `(dir, base)`), `names(p)`, `normalize(p)` (removes `.`, `//` and `x/..`; `..` at the root goes), `relative(target, from)` (a `string?`). |

`Mutex` and `Atomic` ([13.4](#134-locks)), `Task` and `Channel` ([13.6](#136-threads-spawn-and-task), [13.7](#137-channels)) and `Py` ([15.2](#152-python)) are always available, without an import.

**Files**

`fs.open(path, mode)` opens a file. The mode is `"r"` (read), `"w"` (write; the file is emptied first, and made if it is missing), `"a"` (write at the end; made if missing), or one of these with `+` to both read and write. Any other mode is an `Err`. A failure gives the system's reason: `` cannot open `data.txt`: No such file or directory ``. A directory cannot be opened.

A `File` has `void close()` and is meant to be declared in `using` ([8.9](#89-using)). Every method but `close` requires the file to be open.

| Method | Gives | Notes |
|---|---|---|
| `read_line()` | `string?` | The next line without its `"\n"`; `none` at the end |
| `lines()` | `seq[string]` | The lines that are left |
| `read(n)` | `string` | Up to `n` bytes of text; never ends inside a character unless the file does |
| `read_all()` | `string` | Everything that is left |
| `read_bytes(n)` | `byte[]` | Up to `n` bytes; fewer only at the end |
| `read_all_bytes()` | `byte[]` | Everything that is left |
| `write(text)`, `write_bytes(data)` | `int or string` | How many bytes were written |
| `flush()` | `bool or string` | Asks the system to put what was written on the disk |
| `seek(pos)` | `int or string` | Moves to a byte position counted from the start |
| `position()` | `int` | Where the next read or write starts; -1 for a pipe |
| `failure()` | `string?` | Why the last read failed. A failed read ends the reading as the end of the file does |
| `close()` | nothing | Closing again does nothing |

Reading goes through a buffer of the `File`'s own. Writing goes to the system at once, so nothing waits in the program to be written.

**Programs**

`process.run(program, args, input)` starts a program, gives it `input`, waits for it to end, and gives an `Output`: its exit status `status` (128 and the signal's number if a signal ended it), and the text it wrote, `out` and `err`. There is no shell between: each argument reaches the program as it was given, and a name without `/` is looked for in `PATH`. A program that cannot be started is an `Err`; one that ends with a status other than 0 is `Ok`. Input and output go on at the same time, so neither side waits on a full pipe.

`process.start(program, args)` gives a `Process` that runs while this program talks to it. It has `void close()`. `write(text)` gives it input, `close_input()` ends its input, and `read_line()`, `lines()` and `read_all()` read its output. Its error output is this program's own. `wait()` ends its input, closes its output, waits for it to end and gives its exit status. `close()` does what `wait()` does, if that has not happened yet. Every method but `close` requires that neither has happened.

---

## 17. The compilers

### 17.1 Commands

```
csafe build main.csafe -o app      build an executable
csafe run main.csafe               build and run
csafe check main.csafe             check and prove, build nothing
csafe test main.csafe [FILTER]     run the tests of the file (17.6)
csafe doc main.csafe               print the documentation of the file (17.7)
```

| Option | Effect |
|---|---|
| `--backend c` | Generate C and build it with clang at full optimization. The default. |
| `--backend native` | Write an x86-64 Linux executable directly, with no other tools. |
| `--strict` | Treat the whole program as `strict` ([11.4](#114-strict)). |
| `--explain` | Print the proof report ([11.9](#119-the-proof-report)). |
| `--checked` | Re-test proved obligations at run time ([11.10](#1110-checking-the-prover)). |
| `--no-prove` | Turn the prover off: every obligation is tested at run time. |
| `--no-z3` | Do not ask the Z3 solver about what the prover cannot settle ([11.7](#117-reach-of-the-prover)). |
| `--library` | Only with `check`: also check the declarations of the imported standard library modules that the program does not use. (The program's own declarations are always checked, used or not; a function that leaves out its types is checked for each set of types it is called with, and as far as it can be without them when it is never called.) |
| `--leak-check` | Report objects alive at exit ([12.3](#123-cycles)). |
| `--trace` | When the program stops, it also lists the calls that led there ([11.8](#118-stops)). Calls get slower. |
| `--emit-c PATH` | Keep the generated C. |
| `--opt N` | The optimization level given to the C compiler. |
| `--quiet` | Do not print warnings. |
| `--color WHEN` | Colour in messages: `auto` (only when writing to a terminal; the default), `always`, `never`. |
| `--messages HOW` | `text` (the default), or `json`: one JSON object per message ([17.2](#172-messages)). |

Options are written before the file name. With `run`, what follows the file name is passed to the program.

### 17.2 Messages

A message has up to four parts, always in this order:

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

1. **The headline**, on one line: `file:line:column: kind: text`. The kind is `error` or `warning`. Lines and columns start at 1, and columns count characters, not bytes. A tool that reads compiler output needs only this line.
2. **The source line**, with a marker under it: `^` under the whole word, number, text or operator at that place and, when the message is about an expression, `~` under the rest of that expression, as in `~~~~~~^~~` under `maybe + 1`. Only the part of the expression on that line is marked.
3. **`note:` lines**, which give what the compiler knows that explains the message, and **`help:` lines**, which say what to write instead. A message that can name a fix has a help line.
4. **A second place**, when the mistake lies between two: the other declaration, the parameter, the `requires` that was not met. It has a headline of kind `note` and a source line of its own.

What a message must do:

- **Say it in the words of the program.** Types are written as in the source, names are quoted, and the message is about the program, not about the compiler's workings.
- **One mistake, one message.** A mistake is not followed by further errors that it caused, and the same message at the same place is given once.
- **Offer the nearest name.** When a variable, function, type, field, method, datatype case or module is not found and a name in reach is one or two slips away, the message asks `did you mean` it. A name carried over from another language is answered with its name here: `` `println` is called `print` in CSafe ``.
- **Know the habits of other languages.** `=` in a condition, `and`, `not`, `elif`, `enum`, `new`, `let`, `const`, `def`, `switch`, `Result<T, E>`, `x++` used as a value and `for (x in xs)` each get a help line with what CSafe writes instead. So do the spellings CSafe had before: a range `a..b` or `a..b by s`, the slices `xs[a..]` and `xs[..b]`, `stream[T]`, `yield` and `yield from`; the message shows the same code as it is written now ([4.8](#48-ranges), [7.6](#76-generators)). A reserved word with a slip in it, where a statement or declaration starts, gets the word that was meant.
- **Explain a failed proof** as described in [11.9](#119-the-proof-report).

The compiler does not stop at the first syntax error. It reports the error, moves on to where the next statement, arm of a `case`, member of a type or declaration of the file starts, and goes on from there, so that one run reports every syntax error it can tell apart:

- A `;` that is missing where the next line starts something new is reported and read past.
- A function or a type that starts where a statement should be means a `}` is missing above it. This is said once, with the function that is still open, and the rest of the file is read as what it is.
- Statements where a declaration should be mean the function before them has one `}` too many. This is said once, and they are read up to the `}` that was meant to end it.
- An error that follows from one already reported is left out: a second one on the same line, a second one at the end of the file, and one in the declaration after a declaration that could not be read.
- A mistake in the characters themselves (text or a comment that is not closed, a character that is not part of the language, a malformed number) is reported wherever it occurs in the file, and that file is not parsed in that run.

A program with a syntax error is not checked further: its types and proofs are those of a program that could not be read whole. Errors are collected, up to 20, and the run ends with their number (`csafe: 3 errors`). Warnings are printed only when there are no errors, so that a program with errors shows only what must be fixed first; `--quiet` hides them altogether.

With `--messages json` each message is one line holding a JSON object, for editors and other tools:

```
{"kind":"error","file":"shop.csafe","line":10,"column":25,"width":1,"start":25,"end":25,
 "message":"the argument for `label` needs `string`, but this is `int`",
 "lines":["help: convert it with `string(...)`, or put it in text, as in `\"{value}\"`"],
 "notes":[{"file":"shop.csafe","line":4,"column":28,"width":5,"start":28,"end":32,
           "message":"the parameter `label` is declared here"}]}
```

(shown here on five lines; the compiler writes it on one)

`width` is the length of the `^` marker in characters; `start` and `end` are the first and last column, on that line, of the whole expression the message is about, and equal the marker's own columns when it is about one word. `lines` holds the note and help lines in order, and `notes` holds the second places. A message about the program as a whole has an empty `file` and line 0.

[docs/ERRORS.md](docs/ERRORS.md) describes how the messages are written and tested.

### 17.3 Whole-program building

The compiler reads all of a program's CSafe source at once. Build time is not a goal; the speed and safety of the result are.

### 17.4 Two code generators

- **Through C.** The compiler writes one C file and has clang optimize it. This is the path for best speed, and the one that foreign code uses.
- **Native.** The compiler chooses the x86-64 instructions, encodes them, and writes the executable file itself. It needs no other tool when a program is built. The run-time library is the same one, kept as a ready-made image beside the compiler; the executable is that image plus the program's code and data. It exists for independence and for comparison, and makes no attempt at loop optimization.

Both generators give programs that behave the same: the same output and the same stops, with the same reports, locations and lists of calls. Both run parallel code on the same pool of worker threads ([13.5](#135-workers)). One difference: programs with foreign imports need the C path.

A benchmark suite holds the same programs in CSafe and C++, and reports both generators against C++.

### 17.5 Two implementations

The compiler was written twice: once in C, and once in hand-written x86-64 assembly.

- The C implementation is the compiler. It alone is kept up with this document.
- The assembly implementation is frozen. It followed the C one part by part, each part with the same calling convention as the C it replaced, and at its last common point the two produced byte-for-byte identical output for the same input: the generated C, the native executable, and every message. It does not have what was added after that point ([docs/STATUS.md](docs/STATUS.md) says what).

### 17.6 Tests in the language

A test is written next to the code it tests, at the top level of a file:

```
int[] insert(int[] xs, int x) requires is_sorted(xs) { ... }

test "insert in the middle" {
    check (insert([1, 3], 2) == [1, 2, 3]);
}

test "pop on empty" stops "the list is empty" {
    int[] xs = [];
    print(xs.pop());
}

test "insert keeps the order" for (int[] xs, int x) {
    check (is_sorted(insert(xs, x)));
}
```

- A test has a name, written as text. Two tests of one file cannot have the same name.
- A test is checked like a function, used or not: its types, its names and its obligations. A `strict` test must be proved in full. It can use the `private` declarations of its file.
- A test has no name that a program can call, and `build` and `run` leave the tests out of the program.
- The body is ordinary code, and `check (c);` is the assertion: a test fails when it stops. A test may print; what it prints is shown only when it fails.
- **`stops`** marks a test that must stop. With text after it, the message of the stop must contain that text.
- **`for (...)`** gives a test inputs, which are made up for each run: `int` (from −10 × size to 10 × size), `bool`, `float`, `char`, `string`, and lists of these, from size 1 up to 21. The inputs come from a fixed seed, so a run gives the same inputs every time. An input that does not meet the `requires` of a function the test calls is not used, and another is made: the `requires` written for the prover say which inputs make sense. A test with inputs fails at the first input it fails with, and shows it. It cannot be marked `stops`.
- `test` and `stops` are not reserved words ([3.4](#34-reserved-words)).

`csafe test FILE [FILTER]` builds the tests of the file and runs each in a process of its own, so that a stop or a crash in one does not end the others:

```
$ csafe test shop.csafe
ok      insert in the middle
FAILED  average of two
    shop.csafe:35:5: stop: check failed
       |
    35 |     check (average([2, 3]) == 3);
       |     ^^^^^~~~~~~~~~~~~~~~~~~~~~~~
ok      pop on empty
ok      insert keeps the order (100 inputs, 194 more did not meet a `requires`)
3 passed, 1 failed
```

- There is one line per test, in the order of the file. Under a test that failed come, indented, why it failed when the report does not say it (it did not stop, it ran too long, it stopped with another message), what it printed, and the report of its stop. A line of totals ends the run.
- The exit status is 0 when every test passed, and 1 otherwise or when no name contains the filter.
- `FILTER` runs only the tests whose name contains it.
- The output is the same on every run, so that it can be compared with a stored one.
- A test that runs longer than the time limit is ended and fails. What it printed may then be lost.
- Each run is a program whose `main` runs that one test: the file's own `main` is not run. A test with inputs gets the size and the seed as arguments too, and is built with `--trace`, so that its stop says from which call a `requires` failed.

| Option of `test` | Effect |
|---|---|
| `--imports` | Also run the tests of the modules the file imports, but not those of the standard library. Each test is then named with its module. |
| `--timeout N` | The time limit of one run, in seconds (10 when not given). |
| `--times` | Show how long each test took. |
| `--inputs N` | How many inputs a test with `for (...)` is run with (100 when not given). |
| `--seed N` | Where the made-up inputs start from (1 when not given). |

The options of 17.1 apply as well: `--backend native`, `--trace`, `--checked` and the rest. The options of `test` and the filter may come before or after the file name.

### 17.7 Documentation comments

`csafe doc FILE` prints, as Markdown, the public declarations of the file in the order they are written: for each, its signature with its contracts, on one line as written, and its `///` lines ([3.2](#32-comments)). The public fields, constructors and methods of a type follow it under smaller headings. A datatype is shown with its cases. `main` and the tests are left out. The file is read, not checked.

````
$ csafe doc shelf.csafe
# shelf

## `fixed int capacity = 40`

The most books a shelf can hold.

## `class Shelf`

A shelf of books, by title.

### `void add(string title) requires len(titles) < capacity`

Puts a book at the end.
````

### 17.8 The compiler's tests

| Kind | Holds | Passes when |
|---|---|---|
| run | A program and its expected output | The output matches, under both code generators and with `--checked` |
| reject | A program, its expected error, and the whole expected message | The compiler gives that error, and prints exactly that message |
| messages | A program with several mistakes and everything the compiler should say about it, as text and as JSON | The output matches exactly |
| stop | A program and its expected stop; for some, everything the stop prints | It stops with that message on the marked line, and prints exactly the stored report |
| prove | A program and its expected proof report | The report matches |
| test | A file of tests, and everything `csafe test` prints for it with its exit status | The output matches exactly |
| doc | A file, and everything `csafe doc` prints for it | The output matches exactly |

### 17.9 Platform

Version 1 targets x86-64 Linux.

---

## 18. Grammar

This grammar covers the core language. `{ x }` means zero or more, `[ x ]` means optional, `|` separates choices, and text in quotes is written literally. `Name` is a capitalized name and `name` a lowercase one ([3.3](#33-names)).

```
program     = { import | declaration | test } ;

import      = "import" modpath [ "as" name ] ";"
            | "import" anyname { "," anyname } "from" modpath ";" ;
modpath     = name { "." name } ;

declaration = [ "private" ] ( function | struct | class | datatype | named | global ) ;
global      = [ "fixed" ] type name "=" expr ";" ;
named       = "type" Name "=" type [ "where" expr ] ";" ;
test        = [ "strict" ] "test" text ( [ "stops" [ text ] ] | "for" "(" typedparams ")" ) block ;

function    = [ "strict" ] [ type ] name "(" [ params ] ")" { contract } body ;
params      = param { "," param } ;
param       = [ "ref" ] [ type ] name [ "=" expr ] ;      (5.5: a default needs the type)
contract    = ( "requires" | "ensures" | "decreases" ) expr ;
body        = block | "{" arm { arm } "}" ;

struct      = "struct" Name "{" { field | method } "}" [ ";" ] ;
class       = "class" Name [ ":" type ]
              "{" { field | method | nobody | constructor | "invariant" expr ";" } "}" [ ";" ] ;
method      = [ "private" ] [ "strict" ] [ "override" ] type name "(" [ typedparams ] ")" { contract } body ;
nobody      = type name "(" [ typedparams ] ")" ";" ;                  (5.4)
typedparams = [ "ref" ] type name [ "=" expr ] { "," [ "ref" ] type name [ "=" expr ] } ;
field       = [ "private" ] [ "fixed" | "weak" ] type name [ "=" expr ] ";" ;
constructor = Name "(" [ typedparams ] ")" { contract } block ;
datatype    = "datatype" Name
              "{" datacase { "," datacase } [ "," ] { method } "}" [ ";" ] ;
datacase    = Name [ "(" type name { "," type name } ")" ] ;
typelist    = type { "," type } ;

type        = onetype [ "or" onetype ] ;                     (5.7: not a third "or")
onetype     = simpletype { "[]" | "[" size "]" | "?" }
            | "(" functype ")" ;
size        = digits | name ;
functype    = ( onetype | "(" [ typelist ] ")" ) "=>" type ;  (the result reaches to the ")")
simpletype  = "int" | "float" | "bool" | "byte" | "char" | "string" | "void"
            | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64"
            | "map" "[" argtype "," argtype "]"
            | "set" "[" argtype "]"
            | "seq" "[" argtype "]"
            | Name [ typeargs ]
            | "(" type ")"
            | "(" type "," typelist ")" ;
argtype     = onetype ;                                     (5.7: an "or" type here is in parentheses)

block       = "{" { statement } "}" ;
statement   = vardecl | assignment | if | while | for | case | return
            | type name "(" [ typedparams ] ")" { contract } body  (7.9: no "ref", no defaults)
            | "break" ";" | "continue" ";"
            | "assert" "(" expr ")" ";"
            | "check" "(" expr ")" [ "else" expr ] ";"
            | "give" [ "from" ] expr ";"
            | "parallel" ( for | block )
            | "lock" "(" expr ")" "as" name block
            | "using" "(" resource { "," resource } ")" block
            | block
            | expr ";" ;

vardecl     = [ "fixed" ] type name [ "=" expr ] ";"
            | ( "var" | "fixed" ) ( name | pattern ) "=" expr ";" ;
resource    = ( [ "fixed" ] type | "var" | "fixed" ) name "=" expr ;
assignment  = target { "," target } assignop expr { "," expr } ";"
            | target ( "++" | "--" ) ";" ;
assignop    = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "+%=" | "-%=" | "*%="
            | "&=" | "|=" | "^=" | "<<=" | ">>=" ;
target      = name { "." name | "[" expr "]" }
            | "(" target "," target { "," target } ")" ;      (only with "=")

if          = "if" "(" expr ")" block [ "else" ( if | block ) ] ;
while       = "while" "(" expr ")" { loopclause } block ;
for         = "for" [ "ref" ] forvars "in" expr [ reduce ] { loopclause } block
            | "for" "(" [ fordecl ] ";" [ expr ] ";" [ forstep ] ")" { loopclause } block ;
forvars     = name [ "," name ] | pattern ;
reduce      = "reduce" "(" name ":" reduceop ")" ;
loopclause  = ( "invariant" | "decreases" ) expr ;

case        = "case" "(" expr ")" "{" arm { arm } "}" ;
arm         = "|" pattern { "|" pattern } [ "if" "(" expr ")" ] "=>" armbody ;
armbody     = block | statement ;
return      = [ "tail" ] "return" [ expr ] ";" ;

pattern     = primarypat [ "as" name ] ;
primarypat  = "_" | name | literal | "none"
            | rangeend "to" rangeend
            | Name [ "(" [ pattern { "," pattern } ] ")" ]
            | Name "{" [ fieldpat { "," fieldpat } ] "}"
            | Name name
            | "(" pattern "," pattern { "," pattern } ")"
            | "[" [ listpat { "," listpat } ] "]" ;
fieldpat    = name [ ":" pattern ] ;
listpat     = pattern | ".." [ name ] ;

expr        = lambda | conditional ;
lambda      = lambdaparams "=>" ( expr | block ) ;
lambdaparams = name | "(" [ [ type ] name { "," [ type ] name } ] ")" ;
conditional = fallback [ "?" expr ":" expr ] ;
fallback    = or { "??" or } ;
or          = and { "||" and } ;
and         = compare { "&&" compare } ;
compare     = range { ( "==" | "!=" | "<" | "<=" | ">" | ">=" | "in" ) range }
            | range "is" pattern { "|" pattern } ;
range       = bitor [ "to" bitor [ "step" bitor ] ] ;   (a step only where `for` goes through it)
bitor       = bitxor { "|" bitxor } ;
bitxor      = bitand { "^" bitand } ;
bitand      = shift { "&" shift } ;
shift       = sum { ( "<<" | ">>" ) sum } ;
sum         = product { ( "+" | "-" | "+%" | "-%" ) product } ;
product     = unary { ( "*" | "/" | "%" | "*%" ) unary } ;
unary       = ( "-" | "!" | "~" | "try" | "spawn" ) unary | postfix ;   (after "spawn": a call)
postfix     = primary { "(" [ args ] ")" | "[" index "]" | "." name | "." digits
                      | "with" "{" [ name "=" expr { "," name "=" expr } ] "}" } ;
typeargs    = "[" argtype { "," argtype } "]" ;
args        = arg { "," arg } ;
arg         = [ "ref" ] expr ;
index       = expr | "from" expr ;                      (an `expr` that is a range is a slice)
primary     = literal | name | "this" | "none"
            | type "(" expr ")"
            | "(" expr ")"
            | "(" expr "," expr { "," expr } ")"
            | "[" [ expr { "," expr } ] "]"
            | "[" expr comp { comp } "]"
            | "{" [ entry { "," entry } ] "}"
            | "{" entry comp { comp } "}"
            | Name [ typeargs ] "{" [ name ":" expr { "," name ":" expr } ] "}"
            | Name [ typeargs ] [ "(" [ args ] ")" | "." Name [ "(" [ args ] ")" ] ]
            | "parallel" "[" expr comp { comp } "]"
            | ( "forall" | "exists" ) "(" name "in" expr ")" expr
            | "case" "(" expr ")" "{" valuearm { valuearm } "}" ;
valuearm    = "|" pattern { "|" pattern } [ "if" "(" expr ")" ] "=>" ( expr ";" | block | return ) ;
entry       = expr [ ":" expr ] ;
comp        = "for" forvars "in" expr [ "if" expr ] ;

anyname     = name | Name ;
fordecl     = type name "=" expr | "var" name "=" expr ;
forstep     = target assignop expr | target ( "++" | "--" ) ;
reduceop    = "+" | "*" | "min" | "max" | "&&" | "||" ;
rangeend    = [ "-" ] wholenumber | character ;
literal     = wholenumber | decimalnumber | character | text | "true" | "false" ;
digits      = wholenumber ;
```

The forms of `wholenumber`, `decimalnumber`, `character` and `text` are given in [3.5](#35-literals). The name of a method may also be the word `set` or `map` ([3.4](#34-reserved-words)). In short:

```
text        = [ "r" ] '"' { textchar } '"'                 (on one line)
            | [ "r" ] '"""' { textchar } '"""'             (on one line)
            | [ "r" ] '"""' lineend { line } '"""' ;      (on several lines)
```

Eight rules settle what the grammar alone leaves open:

1. A statement that can be read as a declaration is a declaration.
2. A function body or `case` whose first token is `|` consists of arms.
3. Inside an arm, a `|` before the `=>` separates alternative patterns; the first `|` after the arm's statement starts the next arm.
4. A statement that starts with `case` is the `case` statement. A `case` that gives a value is one inside an expression, as in `fixed v = case ...;` or `return case ...;`.
5. In a `case` that gives a value, a `{` after `=>` starts a block, and the `;` after the last arm's value may be left out.
6. After a type, `[` followed by `]` is the list suffix, and `[` followed by a whole number or a lowercase name and then `]` is the length of an array ([4.4.1](#441-arrays)). After a `Name`, `[` followed by a type starts the type arguments of a library type, as in `Channel[int]`. After a lowercase name, `[...]` is an index; `first[int](xs)`, which reads as types followed by `(`, is an error that says a call does not write types ([5.5](#55-types-worked-out)).
7. `type "(" expr ")"` as an expression needs a type that ends in the length of an array, as in `int[3](xs)`: it makes an array from a list ([4.4.1](#441-arrays)). Conversions between numbers, such as `i32(n)`, are calls.
8. `to` and `step` are not reserved: the name `to` right after a `bitor`, and the name `step` right after the end of a range, are the words of `range` (and `to` the word of a range pattern), since no name can stand there; anywhere else they are names. `from` right after the `[` of an index starts `"from" expr` when a name, a number, a text or `this` follows it, except `from to` followed by more than `]`, which is a range from a variable named `from`. The same holds for `from` after `give`. A `..` that is not in a list pattern is the earlier spelling of a range, and is an error that shows the range as it is written now.

---

## 19. Build stages

| Stage | Delivers | Sections |
|---|---|---|
| 1 | Compiler in C for the core language, building through C and clang. Every obligation is checked at run time, including `assert` and contracts, which are only proved from stage 3. | 3 to 10, 11.1, 11.8, 14, 17.1 to 17.3, 18 |
| 2 | Memory management as specified, the standard library, generators. | 7.6, 12.1 to 12.3, 16 |
| 3 | The prover: facts, proofs, removal of proved checks, contracts, `strict`, the report. | 11.2 to 11.7 (stage 3 row), 11.9, 11.10 |
| 4 | Parallel code and collision checking. | 13 |
| 5 | Foreign code: C, then Python, then C++. | 15 |
| 6 | Extended prover reach: list contents, termination, class invariants, pointers, optional Z3. | 11.7 (stage 6 rows), 12.4 |
| 7 | The native x86-64 code generator, and benchmarks against C++. | 17.4 |
| 8 | The compiler written again in assembly, until its output is identical. | 17.5 |

Each stage ends with its tests passing.

---

## 20. Decisions to review

Writing this document required choices that had not been discussed. Each can be changed; the ones nearer the top affect the most code.

1. **Values and shared objects ([4.10](#410-values-and-shared-objects)).** Lists, maps, structs and everything except class instances are copied on assignment, unlike Python, where lists are shared.
2. **Parameters are fixed, and `ref` is written at the call ([7.2](#72-parameters)).** `add_twice(ref nums, 7)`.
3. **Capital letters are enforced ([3.3](#33-names)).** Types and datatype cases start with a capital; everything else does not.
4. **Function bodies by cases keep the parameter names ([7.4](#74-bodies-by-cases)).** Patterns use `_` for arguments they do not take apart. Earlier examples re-named them in the pattern, which the no-reuse rule forbids.
5. **`for a, b in c` means position and element ([8.4](#84-for)).** Taking tuples apart needs parentheses: `for (a, b) in pairs`.
6. **Text ([4.3](#43-text)).** `len` and indexing count bytes; `for` goes through characters.
7. **Assignment and `++` are statements, and conditions must be `bool` ([8.1](#81-assignment), [8.2](#82-if)).**
8. **Whole numbers convert to `float` by themselves; nothing else lossy does ([4.2](#42-numbers)).**
9. **Lambdas copy what they capture and cannot assign to it ([7.5](#75-lambdas-and-closures)).**
10. **Errors are values, `T or E`, with `try`; stops cannot be caught ([5.7](#57-errors-as-values)).**
11. **A generator's return type is `seq[T]` ([7.6](#76-generators)).**
12. **Bit operators bind tighter than comparisons, and comparisons chain ([9.1](#91-operators)).**
13. **No function overloading ([7.1](#71-declaring)).**
14. **Ranges never include their end ([4.8](#48-ranges)).**
15. **A parameter or local cannot share a name with a field of its class ([5.3](#53-classes)).**
16. **A function leaves out types instead of naming placeholders, and each call works them out ([5.5](#55-types-worked-out)).** A program has no `T`, no `where` and no type arguments at calls; the body is checked with the types of each call, and an error there names the calls. The price is that a function's signature does not say what its parameters must be able to do, and that an error can show up in the body rather than at the call. The library's types keep their type arguments, written in `[ ]`; `<` and `>` are comparisons only.
17. **There are no interfaces; abilities come from methods by name ([5.8](#58-operators-for-your-own-types)), and a class may declare a method without a body ([5.4](#54-methods-without-a-body)).** A type has `<` by having `bool less(T other)`, and nothing is listed. Values of several types are called through one class. A method in the wrong form is reported where the operator is used, not at the type.
18. **A type with a condition is the plain type with a promise ([5.6](#56-named-types-and-types-with-a-condition)).** Arithmetic on it gives the plain type, conversions out are free, and conversions in are tested unless proved. A value of it is changed only as a whole, and a list that is not a literal does not convert into a list of it.

---

## 21. Not in version 1

- `callcc` and other first-class continuations. Decided against.
- Function overloading, and operators that depend on the types of both sides. A type gives an operator by one method ([5.8](#58-operators-for-your-own-types)), so the left side decides: `Vec2 * float` and `Vec2 * Vec2` cannot both exist, and `2.0 * v` is not `v * 2.0`.
- Operators for your own types beyond those of 5.8: `==` and hashing written by hand, `!`, `~`, the bit and wrapping operators, slices `m[a to b]`, a call `m(x)`, and a `reduce` over a type with its own `add`.
- `do ... while`, `goto`, and labelled `break`.
- User-written code that runs when an object is released. What must be closed is closed by `using`, where the call can be seen ([8.9](#89-using)).
- Catching a stop. A stop in a spawned task ends the program too; turning it into a value at the task's edge is an idea only (K1 in the design notes).
- For threads ([13.6](#136-threads-spawn-and-task)): waiting on several channels at once (`select`), a `receive` or a `join` with a time limit, a channel with no room in which the sender waits for its receiver, stopping a task from outside, and handing an object to another thread, even one that nothing else can reach any more.
- Named arguments at calls.
- Type placeholders, `where` and type arguments in a program, types of the program with placeholders, and interfaces ([5.5](#55-types-worked-out)). Decided against: types are worked out, and abilities come from methods.
- Building a CSafe library as a package that Python can import.
- Sharing memory with Python without copying.
- Platforms other than x86-64 Linux.

Described in this document but not in the present compiler:

- Pointers, `ptr[T]` ([12.4](#124-pointers-provisional-stage-6)).
- Learning about single elements from a `forall` about a list that can change, and proving `exists`; both are tested at run time.
- Using the condition of a type to decide that a `case` covers every value: `case` arms must cover the plain type ([5.6](#56-named-types-and-types-with-a-condition)).
- Converting a list, map or set that is not a literal into a list, map or set of a type with a condition, testing each element ([5.6](#56-named-types-and-types-with-a-condition)).
- Working out what a function's result satisfies when it has no `ensures`.
- Termination of functions that call each other in a circle.
- Changing a class instance from a parallel task, even one that only that task can reach.
- A guaranteed tail call to a function whose parameter types differ from the caller's; `tail return` reports an error there.
- `char(n)` accepts the surrogate numbers 55296 to 57343, which are not characters.
- Text read from outside the program is not required to be valid UTF-8; bytes that are not a character read as the character U+FFFD when the text is gone through.
