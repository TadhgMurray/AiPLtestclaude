#!/usr/bin/env python3
"""Writes docs/TOUR.md from the programs tests/run/tour_*.csafe.
Each program starts with `//# Title` and `//| text` lines; the rest is shown as
code, followed by what the program prints (its .out file, which the test suite
checks). So every example in the tour is a program that builds and runs.
A line `//> COMMAND` adds what `csafe COMMAND FILE` prints for the program
(`//> check --explain`, `//> test`), with `//>| text` as the sentence before it.

    python3 tools/make_tour.py           write docs/TOUR.md
    python3 tools/make_tour.py --check   fail if docs/TOUR.md is out of date
"""
import glob, os, subprocess, sys, tempfile

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
exe = os.path.abspath(os.path.join(root, "build", "csafe"))

REFUSED = """int main() {
    int total = 0;
    parallel for x in 0 to 10 {
        total += x;
    }
    print(total);
    return 0;
}
"""

def csafe(args, cwd):
    r = subprocess.run([exe, *args], cwd=cwd, capture_output=True, text=True)
    return r.stdout, r.stderr

out = ["# A tour of CSafe", "",
       "Every example here is a complete program from `tests/run/`, built and run by the test suite; the output shown is what it prints.",
       "This file is written by `tools/make_tour.py`. The full rules are in [SPEC.md](../SPEC.md).", ""]
for path in sorted(glob.glob(os.path.join(root, "tests", "run", "tour_*.csafe"))):
    title, prose, code, command, before = "", [], [], None, []
    for line in open(path).read().split("\n"):
        if line.startswith("//# "): title = line[4:]
        elif line.startswith("//| "): prose.append(line[4:])
        elif line.startswith("//>| "): before.append(line[5:])
        elif line.startswith("//> "): command = line[4:].split()
        else: code.append(line)
    if not title: sys.exit(f"make_tour: {os.path.basename(path)} has no `//# Title` line")
    while code and not code[0].strip(): code.pop(0)
    while code and not code[-1].strip(): code.pop()
    result = open(path[:-6] + ".out").read().rstrip("\n")
    lines = result.split("\n")
    lines = [l if len(l) <= 110 else l[:107] + "..." for l in lines]
    out += [f"## {title}", "", " ".join(prose), "", "```", *code, "```", "", "Output:", "", "```", *lines, "```", ""]
    if command:
        # (the prover alone, so that the tour reads the same whether Z3 is installed or not)
        rep, _ = csafe([command[0], "--quiet", "--color", "never", "--no-z3", *command[1:], os.path.basename(path)], os.path.dirname(path))
        out += [" ".join(before), "", "```", rep.rstrip("\n"), "```", ""]

with tempfile.TemporaryDirectory() as tmp:
    open(os.path.join(tmp, "sum.csafe"), "w").write(REFUSED)
    _, message = csafe(["check", "--color", "never", "sum.csafe"], tmp)
message = [l for l in message.rstrip("\n").split("\n") if not l.startswith("csafe: ")]
while message and not message[-1].strip(): message.pop()
out += ["## What the compiler refuses", "",
        "Safety checks that cannot be proved are done at run time, so ordinary code is never rejected for want of a proof.",
        "Three things are rejected: an unproved obligation in `strict` code, an `assert` that is not proved, and parallel code whose tasks could collide. For example:", "",
        "```", *REFUSED.rstrip("\n").split("\n"), "```", "",
        "```", *message, "```", "",
        "Every message has this shape: what is wrong and where, what the compiler knows about it (`note`), what to write instead (`help`), and the other place involved when there is one. A misspelled name gets a `did you mean`, and a proof that fails says what could not be shown, with values that nothing rules out. [ERRORS.md](ERRORS.md) describes them.", ""]
text = "\n".join(out)
target = os.path.join(root, "docs", "TOUR.md")
if "--check" in sys.argv[1:]:
    if open(target).read() != text:
        sys.exit("docs/TOUR.md is out of date: run python3 tools/make_tour.py")
    print("docs/TOUR.md matches the programs tests/run/tour_*.csafe")
else:
    open(target, "w").write(text)
