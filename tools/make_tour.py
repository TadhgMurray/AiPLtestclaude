#!/usr/bin/env python3
"""Writes docs/TOUR.md from the programs tests/run/tour_*.csafe.
Each program starts with `//# Title` and `//| text` lines; the rest is shown as
code, followed by what the program prints (its .out file, which the test suite
checks). So every example in the tour is a program that builds and runs."""
import glob, os, subprocess

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
out = ["# A tour of CSafe", "",
       "Every example here is a complete program from `tests/run/`, built and run by the test suite; the output shown is what it prints.",
       "This file is written by `tools/make_tour.py`. The full rules are in [SPEC.md](../SPEC.md).", ""]
for path in sorted(glob.glob(os.path.join(root, "tests", "run", "tour_*.csafe"))):
    title, prose, code = "", [], []
    for line in open(path).read().split("\n"):
        if line.startswith("//# "): title = line[4:]
        elif line.startswith("//| "): prose.append(line[4:])
        else: code.append(line)
    while code and not code[0].strip(): code.pop(0)
    while code and not code[-1].strip(): code.pop()
    result = open(path[:-6] + ".out").read().rstrip("\n")
    lines = result.split("\n")
    lines = [l if len(l) <= 110 else l[:107] + "..." for l in lines]
    out += [f"## {title}", "", " ".join(prose), "", "```", *code, "```", "", "Output:", "", "```", *lines, "```", ""]
    if "tour_05" in path:
        exe = os.path.join(root, "build", "csafe")
        rep = subprocess.run([exe, "check", "--quiet", "--explain", os.path.basename(path)], cwd=os.path.dirname(path), capture_output=True, text=True).stdout.rstrip("\n")
        out += ["The proof report for this program (`csafe check --explain`):", "", "```", rep, "```", ""]
out += ["## What the compiler refuses", "",
        "Safety checks that cannot be proved are done at run time, so ordinary code is never rejected for want of a proof.",
        "Three things are rejected: an unproved obligation in `strict` code, an `assert` that is not proved, and parallel code whose tasks could collide. For example:", "",
        "```", "int total = 0;", "parallel for x in 0..10 {", "    total += x;", "}", "```", "",
        "```", "error: every pass of this parallel loop would change `total`; give each pass its own variable inside the loop, or combine results with `reduce (total: ...)`", "```", ""]
open(os.path.join(root, "docs", "TOUR.md"), "w").write("\n".join(out))
