# A tour of CSafe

Every example here is a complete program from `tests/run/`, built and run by the test suite; the output shown is what it prints.
This file is written by `tools/make_tour.py`. The full rules are in [SPEC.md](../SPEC.md).

## Values and variables

A program starts at `main`. Types come before names, statements end with a semicolon, and blocks always have braces. A variable that never changes is declared `fixed`; `var` lets the compiler work out a local's type. Text can hold values in `{...}`.

```
void main() {
    fixed name = "CSafe";
    int count = 3;
    var ratio = 0.75;
    count += 1;
    print("{name} has {count} items, ratio {ratio:.1}");

    // lists, maps and tuples are values: copying one gives an independent copy
    int[] primes = [2, 3, 5];
    int[] more = primes;
    more.push(7);
    print(primes);
    print(more);

    map[string, int] ages = {"ada": 36, "alan": 41};
    ages["grace"] = 85;
    print(ages);

    fixed pair = (1, "one");
    print(pair.1);

    // a value that may be missing has a `?` type and must be tested before use
    int? found = primes.index_of(5);
    if (found != none) {
        print("5 is at position {found}");
    }
    print(primes.index_of(4) ?? -1);
}
```

Output:

```
CSafe has 4 items, ratio 0.8
[2, 3, 5]
[2, 3, 5, 7]
{"ada": 36, "alan": 41, "grace": 85}
one
5 is at position 2
-1
```

## Text

Text is UTF-8 and is never changed in place. `{...}` puts a value in, with a format after `:` where one is wanted. Text between `"""` runs over several lines and loses the indentation its lines share; in `r"..."` a `\` and a `{` mean themselves. `for` goes through the characters; `len` counts bytes.

```
void main() {
    fixed name = "Zoë";
    fixed owed = 12.5;
    fixed letter = """
        Dear {name},
          you owe {owed:.2} EUR.
        """;
    print(letter);

    fixed pattern = r"^\d{3}-\d{4}$";
    print(pattern);

    for line in letter.lines() {
        print("| " + line.trim());
    }
    print("=" * 24);
    for item, price in {"tea": 2.5, "cake": 4.2} {
        print(item.pad_right(16, '.') + "{price:.2}".pad_left(8));
    }

    fixed words = "the quick brown fox".split(" ");
    print(words.map(w => w.upper()).join(" "));
    print("quick" in "the quick brown fox");

    int chars = 0;
    for c in name { chars += 1; }
    print("{name}: {chars} characters in {len(name)} bytes");
}
```

Output:

```
Dear Zoë,
  you owe 12.50 EUR.
^\d{3}-\d{4}$
| Dear Zoë,
| you owe 12.50 EUR.
========================
tea.............    2.50
cake............    4.20
THE QUICK BROWN FOX
true
Zoë: 3 characters in 4 bytes
```

## Functions and cases

A function body can be written as cases, in the style of SML: each `|` arm matches the arguments. `tail return` insists that a call reuses the current stack frame, so the loop below runs in constant space. Lambdas are written with `=>`.

```
int fact(int n) requires 0 <= n <= 20 {
    | 0 => return 1;
    | _ => return n * fact(n - 1);
}

int sum_to(int n, int total) {
    if (n == 0) { return total; }
    tail return sum_to(n - 1, total + n);
}

string describe(int n) {
    | 0 => return "zero";
    | 1 | 2 | 3 => return "small";
    | _ if (n < 0) => return "negative";
    | _ => return "large";
}

int apply_twice((int => int) f, int x) {
    return f(f(x));
}

void main() {
    print(fact(10));
    print(sum_to(1000000, 0));
    for n in [0, 2, -5, 99] { print(describe(n)); }
    fixed add3 = (int x) => x + 3;
    print(apply_twice(add3, 10));
    print([1, 2, 3, 4].map((int x) => x * x).filter((int x) => x > 4));
    print(sorted_by(["kiwi", "fig", "banana"], s => len(s)));
}
```

Output:

```
3628800
500000500000
zero
small
negative
large
16
[9, 16]
["fig", "kiwi", "banana"]
```

## Small things

A range can have a step. A function can be declared inside another and use its fixed locals. Several variables can be given values at once, so a swap needs no third variable. `with` makes a changed copy of a struct.

```
struct Point { int x; int y; }

int fib(int n) requires n >= 0 {
    int a = 0;
    int b = 1;
    for _ in 0 to n {
        (a, b) = (b, a + b);
    }
    return a;
}

string table(int[] xs) {
    fixed width = 6;
    string cell(int v) { return "{v}".pad_left(width); }

    string out = "";
    for x in xs { out += cell(x); }
    return out;
}

void main() {
    for i in 0 to 10 step 3 { print(i); }
    for i in 10 to 0 step -4 { print(i); }

    print(table([fib(10), fib(20), fib(30)]));

    fixed p = Point{x: 1, y: 2};
    fixed q = p with { y = 20 };
    print("{p.x},{p.y} and {q.x},{q.y}");
}
```

Output:

```
0
3
6
9
10
6
2
    55  6765832040
1,2 and 1,20
```

## Your own types

Structs are plain values. Datatypes can carry data, and `case` takes them apart; the compiler checks that every possibility is covered. Classes are shared objects with constructors, methods and inheritance. A method declared with `;` in place of a body is written by each class that extends it, and a class that has one cannot be made. A function can leave out its types, as `largest` does: each call works them out from its arguments, and the body is checked with them.

```
struct Point { float x; float y; }

datatype Shape {
    Circle(Point centre, float radius),
    Rect(Point corner, float w, float h),
    Empty
}

float area(Shape s) {
    | Circle(_, r) => return 3.14159 * r * r;
    | Rect(_, w, h) => return w * h;
    | Empty => return 0.0;
}

class Named {
    string name();
    string label() { return "the {name()}"; }     // each class that extends `Named` has it
}

class Animal : Named {
    string kind;
    Animal(string k) { kind = k; }
    override string name() { return kind; }
    string sound() { return "..."; }
}

class Dog : Animal {
    Dog() { super("dog"); }
    override string sound() { return "woof"; }
}

largest(xs) requires len(xs) > 0 {
    var best = xs[0];
    for x in xs { if (x > best) { best = x; } }
    return best;
}

void main() {
    fixed shapes = [Circle(Point { x: 0.0, y: 0.0 }, 1.0), Rect(Point { x: 1.0, y: 1.0 }, 2.0, 3.0), Empty];
    for s in shapes { print(area(s)); }

    Animal[] zoo = [Animal("fish"), Dog()];
    for a in zoo { print("{a.label()} says {a.sound()}"); }

    print(largest([3, 9, 4]));
    print(largest(["pear", "apple"]));
}
```

Output:

```
3.14159
6.0
0.0
the fish says ...
the dog says woof
9
pear
```

## Arrays of a fixed size

`T[N]` is exactly `N` values stored in place: nothing is allocated, and the length is part of the type. Because the length is known when compiling, an index in a loop over `0 to N` is proved, and an index that is a plain number out of range is an error rather than a stop.

```
fixed int n = 3;

float[n][n] multiply(float[n][n] a, float[n][n] b) {
    float[n][n] c = [[0.0] * n] * n;
    for i in 0 to n {
        for j in 0 to n {
            for k in 0 to n {
                c[i][j] += a[i][k] * b[k][j];
            }
        }
    }
    return c;
}

void main() {
    fixed float[n][n] turn = [[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 1.0]];
    fixed twice = multiply(turn, turn);
    for row in twice { print(row); }

    fixed int[5] squares = [i * i for i in 0 to 5];
    print("{squares[-1]} is the last of {len(squares)}");

    float[n][n] copy = turn;        // an array is a value: this copies nine numbers
    copy[0][0] = 9.0;
    print("{turn[0][0]} {copy[0][0]}");
}
```

Output:

```
[-1.0, 0.0, 0.0]
[0.0, -1.0, 0.0]
[0.0, 0.0, 1.0]
16 is the last of 5
0.0 9.0
```

## Types with a condition

`type Name = T;` gives a type another name. With `where`, it is a new type: the values of `T` that meet the condition. The condition is proved or tested once, where a value goes in; every function that takes the type then knows it holds and needs no `requires`.

```
type Celsius = float;
type Index = int where value >= 0;
type Percent = int where 0 <= value && value <= 100;
type Name = string where len(value) > 0;

struct Player { Name name; Percent health; }

string bar(Percent p) {
    return "#" * (p / 10) + "." * (10 - p / 10);      // both counts are proved not to be negative
}

int at(int[] xs, Index i) {
    return i < len(xs) ? xs[i] : -1;                  // `i >= 0` is known here
}

Percent heal(Percent p, int by) requires -100 <= by && by <= 100 {
    fixed more = p + by;                              // arithmetic gives a plain `int`
    return more > 100 ? 100 : more < 0 ? 0 : more;    // which is proved to fit on the way back
}

void main() {
    fixed Celsius today = 21.5;
    print(today + 1.0);

    var ada = Player{name: "ada", health: 40};
    print("{ada.name} {bar(ada.health)}");
    ada = ada with { health = heal(ada.health, 75) };
    print("{ada.name} {bar(ada.health)}");

    print(at([10, 20, 30], 2));

    print(percent("85"));
    print(percent("250"));
}

// a number from outside: after the test, the compiler knows that it fits
Percent or string percent(string text) {
    fixed n = parse_int(text) ?? -1;
    if (n < 0 || n > 100) { return Err("`{text}` is not a percentage"); }
    return Ok(n);
}
```

Output:

```
22.5
ada ####......
ada ##########
30
Ok(85)
Err("`250` is not a percentage")
```

## Operators for your own types

A type takes part in the operators and built-in functions by having the method they go by. `a + b` is then the call `a.add(b)`, `m[k]` is `m.get(k)`, and `for x in m` goes through `m.items()`. There is no overloading: the left side decides, and a `requires` on the method is checked or proved at each use.

```
struct Money {
    int cents;

    bool less(Money other) { return cents < other.cents; }
    Money add(Money other) { return Money{cents: cents + other.cents}; }
    Money mul(int times) { return Money{cents: cents * times}; }
    string to_text() {
        string part = cents % 100 < 10 ? "0{cents % 100}" : "{cents % 100}";
        return "{cents / 100}.{part} EUR";
    }
}

// a price list that is read and written with [ ], measured with len, and gone through with for
struct Menu {
    string[] dishes;
    Money[] prices;

    Money get(int i) requires 0 <= i && i < len(prices) {
        return prices[i];
    }
    void set(int i, Money price) requires 0 <= i && i < len(prices) {
        prices[i] = price;
    }
    int len() {
        return len(prices);
    }
    seq[(string, Money)] items() requires len(dishes) == len(prices) {
        for i in 0 to len(dishes) {
            give (dishes[i], prices[i]);
        }
    }
}

largest(xs) requires len(xs) > 0 {
    var best = xs[0];
    for x in xs {
        if (x > best) { best = x; }
    }
    return best;
}

int main() {
    Money tea = Money{cents: 250};
    Money cake = Money{cents: 399};

    print(tea < cake);                      // tea.less(cake)
    print(tea + cake * 2);                  // tea.add(cake.mul(2)), printed with to_text
    print(sorted([cake, tea, tea + tea]));  // sort, min and max come with `less`
    print(largest([tea, cake]));            // and so does `x > best` in `largest`

    Menu menu = Menu{dishes: ["tea", "cake"], prices: [tea, cake]};
    menu[1] = Money{cents: 420};            // menu.set(1, ...)
    menu[0] += Money{cents: 5};             // menu.set(0, menu.get(0) + ...)
    for (dish, price) in menu {
        print("{dish}: {price}");
    }
    print(len(menu));
    return 0;
}
```

Output:

```
true
10.48 EUR
[2.50 EUR, 3.99 EUR, 5.00 EUR]
3.99 EUR
tea: 2.55 EUR
cake: 4.20 EUR
2
```

## Patterns as values

`case` also gives a value, and every arm must give one of the same type. A datatype can have methods, written after its cases. `x is P` tests one pattern in a condition; the names it gives can be used where the test is known to be true.

```
datatype Shape {
    Circle(float r),
    Rect(float w, float h)

    float area() {
        return case (this) {
            | Circle(r) => 3.14159 * r * r;
            | Rect(w, h) => w * h;
        };
    }
}

string size(Shape s) {
    if (s is Rect(w, h) && w == h) { return "a square of side {w}"; }
    return case (s.area()) {
        | a if (a > 10.0) => "big";
        | _ => "small";
    };
}

int main() {
    fixed shapes = [Circle(1.0), Rect(2.0, 2.0), Rect(3.0, 4.0)];
    for s in shapes { print("{s.area()}: {size(s)}"); }
    int[] todo = [3, 1, 2];
    while (todo is [first, ..rest]) {
        print("{first} left {len(rest)}");
        todo = rest;
    }
    return 0;
}
```

Output:

```
3.14159: small
4.0: a square of side 2.0
12.0: big
3 left 2
1 left 1
2 left 0
```

## Errors as values

There are no exceptions. A function that can fail returns `T or E`, a value or an error, and `try` passes a failure up to the caller. A run-time check that fails is a *stop*: the program ends with a message and a location, and never continues in a broken state. `ok_or` turns an optional into a `T or E`; `value_or`, `map` and `map_err` work on one without taking it apart.

```
import fs;

int or string parse_positive(string text) {
    fixed n = try parse_int(text.trim()).ok_or("`{text}` is not a number");
    if (n <= 0) { return Err("{n} is not positive"); }
    return Ok(n);
}

int or string total(string[] items) {
    int sum = 0;
    for item in items {
        sum += try parse_positive(item);
    }
    return Ok(sum);
}

void main() {
    print(total(["4", " 10 ", "7"]));
    print(total(["4", "x", "7"]));
    print(total(["4", "-1"]).map_err(why => "bad input: {why}"));
    print(parse_positive("12").value_or(1) * parse_positive("x").value_or(1));
    case (fs.read_file("/no/such/file")) {
        | Ok(text) => print(len(text));
        | Err(why) => print(why);
    }
}
```

Output:

```
Ok(21)
Err("`x` is not a number")
Err("bad input: -1 is not positive")
12
cannot read `/no/such/file`
```

## Things that must be closed

`using` declares a value that must be closed, and closes it on every way out of its block: its end, a `return`, a `break`, a `try` that passes an error up. The calls are written into the program where the block is left; nothing runs behind the scenes. A type takes part by having the method `void close()`, as the library's `File` does.

```
import fs;
import random;

class Step {
    string name;
    Step(string what) {
        name = what;
        print("begin {name}");
    }
    void close() { print("end {name}"); }
}

int or string save(string path, string[] lines) {
    using (fs.File f = try fs.open(path, "w")) {
        for line in lines { try f.write(line + "\n"); }
    }
    return Ok(len(lines));
}

int or string longest(string path) {
    using (Step s = Step("reading"), fs.File f = try fs.open(path)) {
        int best = 0;
        for line in f.lines() {
            if (len(line) > best) { best = len(line); }
        }
        return Ok(best);        // worked out first; then the file is closed, then the step
    }
}

void main() {
    fixed path = "/tmp/csafe-tour-{random.rand_int(0, 1_000_000_000)}.txt";
    print(save(path, ["one", "three", "five"]));
    print(longest(path));
    print(fs.remove(path));
    case (longest(path)) {      // the file is gone: `try` leaves the block, and the step is still closed
        | Ok(n) => print(n);
        | Err(_) => print("could not open it");
    }
}
```

Output:

```
Ok(3)
begin reading
end reading
Ok(5)
Ok(true)
begin reading
end reading
could not open it
```

## Proved or checked

Every operation that could go wrong (an index, a division, an overflow) is an *obligation*. The compiler tries to prove each one; a proved obligation costs nothing at run time, and an unproved one becomes a run-time check. Contracts let a function say what it needs and what it gives back, and `strict` code must be fully proved. Build with `--explain` to see what was proved.

```
// every index here is proved: no check is left in the loop
int sum(int[] xs) {
    int total = 0;
    for i in 0 to len(xs) { total = total +% xs[i]; }
    return total;
}

// callers must prove the requirement, and may then rely on the promise
int middle(int[] xs)
    requires len(xs) > 0
    ensures 0 <= result < len(xs)
{
    return len(xs) / 2;
}

// `strict`: the compiler refuses to build this unless every obligation is proved
strict int last(int[] xs) requires len(xs) > 0 {
    return xs[len(xs) - 1];
}

// a loop with `decreases` cannot run forever
int halvings(int from) requires from >= 0 {
    int n = from;
    int steps = 0;
    while (n > 0) decreases n {
        n = n / 2;
        steps = steps +% 1;
    }
    return steps;
}

void main() {
    fixed data = [4, 8, 15, 16, 23, 42];
    print(sum(data));
    print(data[middle(data)]);
    print(last(data));
    print(halvings(1000));
}
```

Output:

```
108
16
42
10
```

The proof report for this program (`csafe check --explain`):

```
tour_05_safety.csafe
  sum                        1 obligation    1 proved
  middle                     2 obligations   2 proved
  last                       2 obligations   2 proved
  halvings                   2 obligations   2 proved
  main                       4 obligations   4 proved
foreign code: none
total: 11 obligations, 11 proved, 0 checked at run time
```

## Tests next to the code

A `test` is written in the file it tests and is checked like any function, but left out of the program that `build` and `run` make. `check` is its assertion. `stops` marks a test that must stop, and `for (...)` runs a test on made-up inputs: those that do not meet a `requires` of what the test calls are not used.

```
bool is_sorted(int[] xs) {
    for i in 1 to len(xs) {
        if (xs[i - 1] > xs[i]) { return false; }
    }
    return true;
}

int[] insert(int[] xs, int x) requires is_sorted(xs) {
    int at = 0;
    while (at < len(xs) && xs[at] < x) { at += 1; }
    return xs[0 to at] + [x] + xs[from at];
}

int average(int[] xs) requires len(xs) > 0 {
    return xs.sum() / len(xs);
}

test "insert in the middle" {
    check (insert([1, 3], 2) == [1, 2, 3]);
}

test "insert keeps the order" for (int[] xs, int x) {
    check (is_sorted(insert(xs, x)));
}

test "average of nothing" stops "requires" {
    print(average([]));
}

void main() {
    print(insert([1, 2, 5, 8], 4));
    print(average([2, 4, 9]));
}
```

Output:

```
[1, 2, 4, 5, 8]
5
```

`csafe test` runs each test in a process of its own:

```
ok      insert in the middle
ok      insert keeps the order (100 inputs, 194 more did not meet a `requires`)
ok      average of nothing
3 passed, 0 failed
```

## Generators

A function that returns `seq[T]` hands back values one at a time with `give`. Its body runs only as far as each value is asked for, so a `seq` can be endless. `give from` hands on every value of another `seq` or list.

```
seq[int] naturals() {
    int n = 0;
    while (true) {
        give n;
        n++;
    }
}

seq[int] primes() {
    for n in naturals() {
        if (n < 2) { continue; }
        bool prime = true;
        int d = 2;
        while (d * d <= n) {
            if (n % d == 0) { prime = false; break; }
            d++;
        }
        if (prime) { give n; }
    }
}

take(s, int count) {
    if (count <= 0) { return; }
    for i, x in s {
        give x;
        if (i + 1 >= count) { return; }
    }
}

datatype Tree { Leaf, Node(Tree left, string word, Tree right) }

seq[string] in_order(Tree t) {
    if (t is Node(left, word, right)) {
        give from in_order(left);
        give word;
        give from in_order(right);
    }
}

void main() {
    print([p for p in take(primes(), 10)]);
    fixed t = Node(Node(Leaf, "ant", Leaf), "bee", Node(Leaf, "cat", Leaf));
    print([w for w in in_order(t)]);
    for (n, word) in zip([1, 2, 3], ["one", "two", "three"]) { print("{n} = {word}"); }
}
```

Output:

```
[2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
["ant", "bee", "cat"]
1 = one
2 = two
3 = three
```

## Parallel code

The passes of a `parallel for` run on all processor cores. The compiler decides, when compiling, that no two passes can touch the same place: each pass may change only its own element of an outer list, results are combined with `reduce`, and anything else shared needs a `Mutex` or an `Atomic`. A program that could have a data race does not compile.

```
int collatz_steps(int start) {
    int n = start;
    int steps = 0;
    while (n != 1 && steps < 1000) {
        if (n % 2 == 0) { n = n / 2; } else { n = 3 * n + 1; }
        steps++;
    }
    return steps;
}

void main() {
    fixed starts = [n for n in 1 to 2000];

    // each pass writes its own element
    int[] steps = [0] * len(starts);
    parallel for i, n in starts {
        steps[i] = collatz_steps(n);
    }

    // results combined in a fixed order: the same answer on every run
    int longest = 0;
    int total = 0;
    parallel for s in steps reduce (longest: max, total: +) {
        longest = max(longest, s);
        total += s;
    }
    print("longest {longest}, total {total}");

    // a comprehension whose first loop runs in parallel keeps the order of its input
    fixed long_ones = parallel [n for n in starts if collatz_steps(n) > 170];
    print(long_ones);

    fixed hits = Atomic(0);
    parallel for n in starts {
        if (collatz_steps(n) % 10 == 0) { hits.add(1); }
    }
    print(hits.get());
}
```

Output:

```
longest 181, total 133988
[871, 937, 1161, 1249, 1263, 1307, 1406, 1407, 1471, 1665, 1695, 1742, 1743, 1874, 1875, 1895, 1915, 1951, ...
211
```

## Tasks and channels

`spawn f(x)` runs a call on a thread of its own and gives a `Task`; `join()` waits for its result. A `Channel` carries values from one thread to another: `send` waits while it is full, `receive` while it is empty, and `for x in ch` ends when it is closed and empty. What goes to another thread is copied, or is made to be shared (`Mutex`, `Atomic`, `Channel`). A class instance stays with the thread that made it, and the spawned code may use only `fixed` globals; the compiler checks both. When every thread is waiting for another, the program stops and says where.

```
bool is_prime(int n) {
    if (n < 2) { return false; }
    for (int d = 2; d * d <= n; d++) {
        if (n % d == 0) { return false; }
    }
    return true;
}

int count_primes(int lo, int hi) {
    int n = 0;
    for k in lo to hi {
        if (is_prime(k)) { n++; }
    }
    return n;
}

void squares(int n, Channel[int] out) {
    for i in 1 to n + 1 { out.send(i * i); }
    out.close();
}

void main() {
    // four calls at once, each on a thread of its own
    fixed parts = [spawn count_primes(k * 25000, (k + 1) * 25000) for k in 0 to 4];
    int total = 0;
    for t in parts { total += t.join(); }
    print("primes below 100000: {total}");

    // room for four values: `squares` waits whenever the channel is full
    fixed out = Channel[int](4);
    spawn squares(10, out);
    int sum = 0;
    for x in out { sum += x; }
    print("sum of the first ten squares: {sum}");
}
```

Output:

```
primes below 100000: 9592
sum of the first ten squares: 385
```

## Foreign code

C functions are declared with CSafe types and called directly. C++ is reached through a wrapper the compiler writes, which makes the standard library usable. Python modules, including anything installed with pip, are imported whole; their values have the type `Py` and are converted, with a test, wherever a CSafe type is wanted. Foreign code cannot be proved: what is declared about it is trusted, and the proof report lists it.

```
import c "<string.h>", "<stdlib.h>" {
    int strlen(string s);
    i32 abs(i32 x) requires x > -2147483648 ensures result >= 0;
}
import cpp "<vector>", "<algorithm>", "<numeric>" {
    type IntVec = std::vector<int64_t>;
    void IntVec.push_back(int value);
    int IntVec.size();
    void sort_desc(IntVec v) = "std::sort($1.begin(), $1.end(), std::greater<int64_t>())";
    int[] to_list(IntVec v) = "$1";
    int total(int[] xs) = "std::accumulate($1.begin(), $1.end(), (int64_t)0)";
}
import python json;
import python statistics as stats;

void main() {
    print(strlen("hello"));
    print(abs(i32(-12)));

    fixed v = IntVec();
    for x in [3, 9, 4, 1] { v.push_back(x); }
    sort_desc(v);
    print(to_list(v));
    print(total([1, 2, 3, 4]));

    Py doc = json.loads("\{\"scores\": [7, 9, 8], \"name\": \"ada\"}");
    int[] scores = doc["scores"];
    string name = doc["name"];
    float mean = stats.mean(scores);
    print("{name}: {scores}, mean {mean}");
    print(Py.attempt(() => int(json.loads("oops"))));
}
```

Output:

```
5
12
[9, 4, 3, 1]
10
ada: [7, 9, 8], mean 8.0
Err("JSONDecodeError: Expecting value: line 1 column 1 (char 0)")
```

## What the compiler refuses

Safety checks that cannot be proved are done at run time, so ordinary code is never rejected for want of a proof.
Three things are rejected: an unproved obligation in `strict` code, an `assert` that is not proved, and parallel code whose tasks could collide. For example:

```
int main() {
    int total = 0;
    parallel for x in 0 to 10 {
        total += x;
    }
    print(total);
    return 0;
}
```

```
sum.csafe:4:9: error: every pass of this parallel loop would change `total`
  |
4 |         total += x;
  |         ^^^^^
  = note: the passes run at the same time, so they cannot share a variable that changes
  = help: give each pass its own variable inside the loop, or combine results with `reduce (total: ...)`
sum.csafe:2:9: note: `total` is declared outside the loop, here
  |
2 |     int total = 0;
  |         ^^^^^
```

Every message has this shape: what is wrong and where, what the compiler knows about it (`note`), what to write instead (`help`), and the other place involved when there is one. A misspelled name gets a `did you mean`, and a proof that fails says what could not be shown, with values that nothing rules out. [ERRORS.md](ERRORS.md) describes them.
