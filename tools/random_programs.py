#!/usr/bin/env python3
"""Random small CSafe programs that exercise the prover. Usage: random_programs.py SEED (the program is written to standard output)

Besides random statements, a program may hold shapes the prover has rules for: a search by
halves, two variables that move together through branches that meet again, a class whose
invariant ties a position to a list, and a function that gives an optional index."""
import random, sys

R = random.Random(int(sys.argv[1]))
INTS = ["int", "i32", "i16", "i8", "u8", "u16", "u32", "u64"]
RANGE = {"int": (-2**63, 2**63 - 1), "i32": (-2**31, 2**31 - 1), "i16": (-2**15, 2**15 - 1),
         "i8": (-128, 127), "u8": (0, 255), "u16": (0, 65535), "u32": (0, 2**32 - 1), "u64": (0, 2**64 - 1)}

def pick(*xs):
    return R.choice(xs)

def lit(t, nonzero=False):
    lo, hi = RANGE[t]
    if t == "u64": hi = 2**63 - 1
    r = R.random()
    if r < 0.4: v = R.randint(0, 10)
    elif r < 0.55: v = R.randint(-10, 10)
    elif r < 0.7: v = pick(lo, hi, lo + 1, hi - 1, hi // 2, lo // 2, 0, 1)
    elif r < 0.8: v = pick(2**31, 2**31 - 1, -2**31, 2**32, 2**48, 2**62, 1000, 1000000)
    else: v = R.randint(-1000, 1000)
    v = max(lo, min(hi, v))
    if nonzero and v == 0: v = 3
    if v < 0: s = "(%d)" % v if v != -2**63 else "(-9223372036854775807 - 1)"
    else: s = str(v)
    return s if t == "int" else "%s(%s)" % (t, s)

class Fn:
    def __init__(self, name, params, ret, gen=False):
        self.name, self.params, self.ret, self.gen = name, params, ret, gen

class Ctx:
    def __init__(self, fns, cls):
        self.vars = []          # (name, type, mutable)
        self.loop = 0
        self.fns = fns
        self.cls = cls
        self.n = 0
        self.ret = "int"
        self.in_gen = False
        self.pure = False
        self.cur = False        # the program has the class K
        self.opt = False        # the program has the function fnd
    def fresh(self):
        self.n += 1
        return "v%d" % self.n
    def ofs(self, t, mutable=False):
        return [v for v in self.vars if v[1] == t and (v[2] or not mutable)]

def leaf(c, t, nonzero=False):
    vs = c.ofs(t)
    if vs and R.random() < 0.75: return R.choice(vs)[0]
    return lit(t, nonzero)

def int_expr(c, t, d=0):
    vs = c.ofs(t)
    r = R.random()
    if d > 3 or r < 0.2:
        return leaf(c, t)
    if r < 0.3 and vs: return R.choice(vs)[0]
    lists = c.ofs("int[]")
    if t == "int" and r < 0.42 and lists:
        l = R.choice(lists)[0]
        k = R.random()
        if k < 0.4: return "len(%s)" % l
        if k < 0.8: return "%s[%s]" % (l, int_expr(c, "int", d + 1))
        return "len(%s[%s to %s])" % (l, int_expr(c, "int", d + 2), int_expr(c, "int", d + 2))
    if r < 0.55:
        src = R.choice(INTS)
        svs = c.ofs(src)
        if svs and src != t:
            return "%s(%s)" % (t, R.choice(svs)[0])
    if r < 0.62 and not c.pure:
        fs = [f for f in c.fns if f.ret == t and not f.gen]
        if fs:
            f = R.choice(fs)
            a = call_args(c, f, d + 1)
            if a is not None: return "%s(%s)" % (f.name, a)
    if r < 0.66 and t == "int" and vs:
        return "%s(%s, %s)" % (pick("min", "max"), R.choice(vs)[0], int_expr(c, t, d + 1))
    if r < 0.69 and t in ("int", "i32", "i8") and vs:
        return "abs(%s)" % R.choice(vs)[0]
    if r < 0.72:
        return "(%s ? %s : %s)" % (cond(c, d + 1), int_expr(c, t, d + 1), int_expr(c, t, d + 1))
    if r < 0.75 and t not in ("u8", "u16", "u32", "u64") and vs:
        return "-%s" % R.choice(vs)[0]
    if r < 0.78 and c.cls and t == "int":
        objs = c.ofs("C")
        if objs: return "%s.f" % R.choice(objs)[0]
    if not vs: return lit(t)
    op = R.choice(["+", "+", "-", "-", "*", "*", "/", "%", "&", "|", "^", "<<", ">>", "+%", "*%", "-%"])
    if op in ("/", "%"):
        return "(%s %s %s)" % (int_expr(c, t, d + 1), op, leaf(c, t, nonzero=True))
    if op in ("<<", ">>"):
        b = R.choice(vs)[0] if R.random() < 0.5 else lit(t).replace(lit(t), "%s(%d)" % (t, R.randint(0, 7)) if t != "int" else str(R.randint(0, 7)))
        return "(%s %s %s)" % (int_expr(c, t, d + 1), op, b)
    a, b = R.choice(vs)[0], int_expr(c, t, d + 1)
    if R.random() < 0.5: a, b = b, a
    return "(%s %s %s)" % (a, op, b)

def cond(c, d=0, quant=False):
    t = R.choice(["int", "int", "int"] + INTS)
    r = R.random()
    if d < 3 and r < 0.15:
        return "(%s %s %s)" % (cond(c, d + 1, quant), pick("&&", "||"), cond(c, d + 1, quant))
    if d < 3 and r < 0.2:
        return "!(%s)" % cond(c, d + 1, quant)
    if quant and r < 0.3 and c.ofs("int[]") and d < 2:
        l = R.choice(c.ofs("int[]"))[0]
        q = pick("forall", "exists")
        return "(%s (q%d in 0 to len(%s)) %s[q%d] %s %s)" % (q, d, l, l, d, pick("<", ">=", "!="), lit("int"))
    if r < 0.5:
        return "%s %s %s %s %s" % (int_expr(c, t, d + 2), pick("<", "<="), int_expr(c, t, d + 2), pick("<", "<="), int_expr(c, t, d + 2))
    return "%s %s %s" % (int_expr(c, t, d + 1), pick("<", "<=", ">", ">=", "==", "!="), int_expr(c, t, d + 1))

def call_args(c, f, d):
    refs = {}
    used = set()
    for (n, t, isref) in f.params:
        if isref:
            vs = [v for v in c.ofs(t, mutable=True) if v[0] not in used]
            if not vs: return None
            v = R.choice(vs)[0]
            used.add(v)
            refs[n] = v
    saved = c.vars
    c.vars = [v for v in c.vars if v[0] not in used]
    out = []
    for (n, t, isref) in f.params:
        if isref: out.append("ref " + refs[n])
        else: out.append(val_of(c, t, d))
    c.vars = saved
    return ", ".join(out)

def val_of(c, t, d=0):
    if t == "int[]":
        vs = c.ofs("int[]")
        if vs and R.random() < 0.7: return R.choice(vs)[0]
        k = R.random()
        if k < 0.4: return "[%s]" % ", ".join(int_expr(c, "int", d + 2) for _ in range(R.randint(0, 5)))
        if k < 0.6: return "[0] * %s" % int_expr(c, "int", d + 2)
        if vs: return "%s[%s to %s]" % (R.choice(vs)[0], int_expr(c, "int", d + 2), int_expr(c, "int", d + 2))
        return "[1, 2, 3]"
    if t == "C":
        return "C{f: %s}" % int_expr(c, "int", d + 1)
    return int_expr(c, t, d)

# Shapes the prover has rules for. Each comes with variants that are wrong, so that a rule
# applied too widely shows up as a difference between a build with `--checked` and one without
# (tests/fuzz_checked.sh).
def shaped(c, depth):
    k = R.random()
    lists = c.ofs("int[]")
    if k < 0.2 and lists:
        # a search by halves: two bounds that change in branches that meet again
        l = R.choice(lists)[0]
        lo, hi, mid, fuel = c.fresh(), c.fresh(), c.fresh(), c.fresh()
        key = int_expr(c, "int", 3)
        skip = pick("", "", "if (%s[%s] == %s) { %s = %s; continue; } " % (l, mid, key, hi, mid))
        return ["int %s = %s;" % (lo, pick("0", "0", "0", "1")),
                "int %s = len(%s)%s;" % (hi, l, pick("", "", "", " - 1", " + 1")),
                "int %s = 70;" % fuel,
                "while (%s %s %s && %s > 0) {" % (lo, pick("<", "<", "<="), hi, fuel),
                "    %s--;" % fuel,
                "    int %s = %s + (%s - %s) / 2%s;" % (mid, lo, hi, lo, pick("", "", "", " + 1")),
                "    " + skip + "if (%s[%s] < %s) { %s = %s + %s; } else { %s = %s%s; }" % (l, mid, key, lo, mid, pick("1", "1", "1", "0", "2"), hi, mid, pick("", "", "", " - 1", " + 1")),
                "}",
                "print(%s);" % lo]
    if k < 0.4 and lists:
        # two variables that keep their distance through an `if` / `else`
        l = R.choice(lists)[0]
        a, b = c.fresh(), c.fresh()
        d = R.randint(0, 3)
        s1, s2 = R.randint(-3, 3), R.randint(-3, 3)
        return ["int %s = %s;" % (a, int_expr(c, "int", 3)),
                "if (%s < -1000 || %s > 1000) { %s = 0; }" % (a, a, a),
                "int %s = %s + %d;" % (b, a, d),
                "if (%s) { %s = %s + %d; %s = %s + %d; } else { %s = %s + %d; %s = %s + %d; }" % (
                    cond(c, 2), a, a, s1, b, b, pick(s1, s1, s1, s1 + 1, s1 - 1), a, a, s2, b, b, pick(s2, s2, s2, s2 + 1)),
                "if (len(%s) > %d) { print(%s[%s - %s]); }" % (l, d, l, b, a)]
    if k < 0.65 and c.cur and c.ofs("K"):
        o = R.choice(c.ofs("K"))[0]
        j = R.random()
        if j < 0.3: return ["print(%s.next());" % o]
        if j < 0.45: return ["print(%s.peek());" % o]
        if j < 0.6: return ["%s.back();" % o]
        if j < 0.7: return ["%s.skip(%s);" % (o, int_expr(c, "int", 3))]
        if j < 0.8: return ["%s.cut();" % o]
        if j < 0.9 and len(c.ofs("K")) > 1: return ["%s.via(%s);" % (o, R.choice(c.ofs("K"))[0])]
        if j < 0.95: return ["%s.pos = %s;" % (o, int_expr(c, "int", 3))]
        return ["print(%s.pos);" % o]
    if k < 0.75 and c.cur:
        name = c.fresh()
        c.vars.append((name, "K", False))
        return ["fixed %s = K{%s};" % (name, pick("", "", "", "pos: %s" % int_expr(c, "int", 3)))]
    if c.opt and lists:
        l = R.choice(lists)[0]
        os = c.ofs("int?")
        j = R.random()
        if j < 0.3 or not os:
            name = c.fresh()
            c.vars.append((name, "int?", True))
            return ["int? %s = %s;" % (name, pick("fnd(%s, %s)" % (l, int_expr(c, "int", 3)), "fnd(%s, %s)" % (l, int_expr(c, "int", 3)), "none", int_expr(c, "int", 3)))]
        o = R.choice(os)[0]
        l2 = R.choice(lists)[0]
        if j < 0.5: return ["if (%s != none) { print(%s[%s%s]); }" % (o, l2, o, pick("", "", "", " + 1", " - 1"))]
        if j < 0.6: return ["if (%s == none) { print(-1); } else { print(%s[%s]); }" % (o, l2, o)]
        if j < 0.7: return ["if (%s != none && %s < len(%s)) { print(%s[%s]); }" % (o, o, l2, l2, o)]
        if j < 0.8: return ["%s = fnd(%s, %s);" % (o, l2, int_expr(c, "int", 3))]
        if j < 0.9: return ["%s = %s;" % (o, pick("none", int_expr(c, "int", 3)))]
        return ["print(%s ?? -7);" % o]
    return []

# A class whose invariant ties a position to a list, with methods that keep it and
# (in some programs) methods that do not.
def cursor_class():
    inv = pick("0 <= pos && pos <= len(data)", "0 <= pos && pos <= len(data)", "0 <= pos && pos < len(data)", "pos >= 0", "pos <= len(data)")
    out = ["class K {", "    int pos = 0;", "    int[] data = [3, 1, 4, 1, 5];", "    invariant %s;" % inv,
           "    int next() { if (pos %s len(data)) { pos++; return data[pos - 1]; } return -1; }" % pick("<", "<", "<", "<="),
           "    int peek() { return data[pos%s]; }" % pick("", "", " - 1"),
           "    void back() { if (%s) { pos--; } }" % pick("pos > 0", "pos > 0", "pos >= 0", "pos > -9"),
           "    void skip(int by) { if (%s) { pos = pos + by; } }" % pick("by >= 0 && by <= len(data) - pos", "by >= 0 && by <= len(data) - pos", "-9 < by && by < 9", "by >= 0 && by < 9"),
           "    void cut() { if (%s) { data.pop(); } }" % pick("pos < len(data)", "pos < len(data)", "len(data) > 0")]
    out.append("    void via(K other) { %s }" % pick("print(other.peek());", "other.back();", "other.pos = other.pos + 1;", "pos = 0; print(other.next());",
                                                     "pos = pos - 1; print(other.next()); pos = pos + 1;"))
    out.append("}")
    return out

def block(c, depth, n=None):
    saved = list(c.vars)
    out = []
    for _ in range(n if n is not None else R.randint(1, 5)):
        out += stmt(c, depth)
    c.vars = saved
    return out

def ind(lines):
    return ["    " + l for l in lines]

def stmt(c, depth):
    if not c.pure and not c.in_gen and R.random() < 0.14:
        out = shaped(c, depth)
        if out: return out
    r = R.random()
    if r < 0.18 or depth > 2:
        t = R.choice(["int", "int", "int", "int[]", "int[]"] + INTS + (["C"] if c.cls else []))
        name = c.fresh()
        mut = R.random() < 0.8
        line = "%s%s %s = %s;" % ("" if mut else "fixed ", t, name, val_of(c, t))
        c.vars.append((name, t, mut))
        return [line]
    if r < 0.32:
        vs = [v for v in c.vars if v[2] and v[1] not in ("C", "K", "int?")]
        if not vs: return stmt(c, depth + 1)
        n, t, _ = R.choice(vs)
        if t == "int[]":
            k = R.random()
            if k < 0.3: return ["%s.push(%s);" % (n, int_expr(c, "int"))]
            if k < 0.45: return ["%s.pop();" % n]
            if k < 0.55: return ["%s.insert(%s, %s);" % (n, int_expr(c, "int"), int_expr(c, "int"))]
            if k < 0.65: return ["%s.remove_at(%s);" % (n, int_expr(c, "int"))]
            if k < 0.7: return ["%s.clear();" % n]
            if k < 0.85: return ["%s[%s] = %s;" % (n, int_expr(c, "int"), int_expr(c, "int"))]
            return ["%s = %s;" % (n, val_of(c, t))]
        k = R.random()
        if k < 0.25: return ["%s%s;" % (n, pick("++", "--"))]
        if k < 0.5: return ["%s %s= %s;" % (n, pick("+", "-", "*", "/", "%"), int_expr(c, t))]
        return ["%s = %s;" % (n, int_expr(c, t))]
    if r < 0.4 and c.cls:
        objs = c.ofs("C")
        if objs:
            o = R.choice(objs)[0]
            k = R.random()
            if k < 0.4: return ["%s.f = %s;" % (o, int_expr(c, "int"))]
            if k < 0.7: return ["%s.bump(%s);" % (o, int_expr(c, "int"))]
            return ["%s.xs.push(%s);" % (o, int_expr(c, "int"))]
    if r < 0.52:
        out = ["if (%s) {" % cond(c)] + ind(block(c, depth + 1)) + ["}"]
        if R.random() < 0.5: out += ["else {"] + ind(block(c, depth + 1)) + ["}"]
        return out
    if r < 0.68:
        k = R.random()
        c.loop += 1
        if k < 0.3:
            i = c.fresh()
            hi = int_expr(c, "int")
            c.vars.append((i, "int", False))
            body = block(c, depth + 1)
            c.vars.pop()
            out = ["for %s in %s to %s {" % (i, pick("0", "1", int_expr(c, "int")), hi)] + ind(body) + ["}"]
        elif k < 0.5:
            i = c.fresh()
            c.vars.append((i, "int", True))
            body = block(c, depth + 1)
            c.vars.pop()
            out = ["for (int %s = %s; %s %s %s; %s) {" % (i, pick("0", "1", lit("int")), i, pick("<", "<=", ">", "!="), int_expr(c, "int"), pick(i + "++", i + "--", i + " += 2", i + " *= 2"))] + ind(body) + ["}"]
        elif k < 0.6 and c.ofs("int[]"):
            x = c.fresh()
            l = R.choice(c.ofs("int[]"))[0]
            c.vars.append((x, "int", False))
            body = block(c, depth + 1)
            c.vars.pop()
            out = ["for %s in %s {" % (x, l)] + ind(body) + ["}"]
        else:
            body = block(c, depth + 1)
            c.pure = True
            dec = " decreases %s" % int_expr(c, "int") if R.random() < 0.05 else ""
            c.pure = False
            out = ["while (%s)%s {" % (cond(c), dec)] + ind(body) + ["}"]
        c.loop -= 1
        return out
    if r < 0.74 and c.loop:
        return ["if (%s) { %s; }" % (cond(c), pick("break", "continue"))]
    if r < 0.8:
        k = R.random()
        c.pure = True
        if k < 0.65: out = ["check (%s);" % cond(c, 0, True)]
        elif k < 0.75: out = ["assert (%s);" % cond(c, 0, True)]
        else: out = ["check (%s) else \"no\";" % cond(c, 0, True)]
        c.pure = False
        return out
    if r < 0.86:
        fs = [f for f in c.fns if not f.gen]
        if fs:
            f = R.choice(fs)
            a = call_args(c, f, 0)
            if a is not None: return ["%s(%s);" % (f.name, a)]
        return []
    if r < 0.9 and c.in_gen:
        return ["give %s;" % int_expr(c, "int")]
    if r < 0.93:
        gs = [f for f in c.fns if f.gen]
        if gs:
            g = R.choice(gs)
            x = c.fresh()
            c.vars.append((x, "int", False))
            c.loop += 1
            body = block(c, depth + 1)
            c.loop -= 1
            c.vars.pop()
            a = call_args(c, g, 0)
            if a is None: return []
            return ["for %s in %s(%s) {" % (x, g.name, a)] + ind(body) + ["}"]
    if r < 0.96:
        if c.in_gen: return ["return;"] if R.random() < 0.3 else []
        if c.ret == "void": return ["return;"]
        return ["return %s;" % val_of(c, c.ret)]
    return ["print(%s);" % int_expr(c, "int")]

def contract(c, f):
    out = []
    ints = [p for p in f.params if p[1] in INTS and not p[2]]
    lists = [p for p in f.params if p[1] == "int[]"]
    for _ in range(R.randint(0, 2)):
        k = R.random()
        if k < 0.4 and ints and lists:
            out.append("requires 0 <= %s < len(%s)" % (R.choice(ints)[0], R.choice(lists)[0]))
        elif k < 0.7 and ints:
            p = R.choice(ints)
            out.append("requires %s %s %s" % (p[0], pick("<", ">=", "<=", ">"), lit(p[1])))
        elif lists:
            out.append("requires len(%s) %s %s" % (R.choice(lists)[0], pick(">", ">=", "<"), R.randint(0, 5)))
    if f.ret in INTS and not f.gen and R.random() < 0.3:
        out.append("ensures result %s %s" % (pick(">=", "<=", ">"), lit(f.ret)))
    for p in f.params:
        if p[2] and p[1] == "int[]" and R.random() < 0.3:
            out.append("ensures len(%s) >= old(len(%s))" % (p[0], p[0]))
    return out

def program():
    fns = []
    cls = R.random() < 0.4
    out = []
    if cls:
        c = Ctx(fns, False)
        out += ["class C {", "    int f;", "    int[] xs = [];"]
        if R.random() < 0.3: out.append("    invariant f >= 0;")
        out += ["    void bump(int by) {"]
        c.vars = [("f", "int", True), ("xs", "int[]", True), ("by", "int", False)]
        c.ret = "void"
        out += ind(ind(block(c, 2, 2)))
        out += ["    }", "}"]
    cur = R.random() < 0.45
    if cur: out += cursor_class()
    opt = R.random() < 0.5
    if opt:
        out += ["int? fnd(int[] l, int key)", "    ensures result == none || (0 <= result && result %s len(l))" % pick("<", "<", "<", "<="), "{",
                "    for i, x in l { if (x == key) { return i%s; } }" % pick("", "", "", "", " + 1", " - 1"), "    return none;", "}", ""]
    nf = R.randint(1, 4)
    for i in range(nf):
        params = []
        gen = R.random() < 0.12
        for k in range(R.randint(0, 3)):
            t = R.choice(["int", "int", "int[]", "int[]"] + INTS)
            isref = R.random() < 0.15 and not gen
            params.append(("p%d" % k, t, isref))
        ret = "int" if gen else R.choice(["int", "int", "void"] + INTS)
        fns.append(Fn("f%d" % i, params, ret, gen))
    bodies = []
    for f in fns:
        c = Ctx(fns, cls)
        c.cur, c.opt = cur, opt
        c.vars = [(p[0], p[1], p[2]) for p in f.params]
        c.ret = f.ret
        c.in_gen = f.gen
        strict = "strict " if R.random() < 0.08 else ""
        head = "%s%s %s(%s)" % (strict, "seq[int]" if f.gen else f.ret, f.name,
                               ", ".join(("ref " if p[2] else "") + p[1] + " " + p[0] for p in f.params))
        c.pure = True
        cs = contract(c, f)
        c.pure = False
        body = block(c, 0, R.randint(2, 7))
        if not f.gen and f.ret != "void": body.append("return %s;" % val_of(c, f.ret))
        bodies += [head] + ["    " + x for x in cs] + ["{"] + ind(body) + ["}", ""]
    out += bodies
    c = Ctx(fns, cls)
    c.cur, c.opt = cur, opt
    c.ret = "int"
    out += ["int main() {"] + ind(block(c, 0, R.randint(2, 8))) + ["    return 0;", "}"]
    return "\n".join(out) + "\n"

print(program())
