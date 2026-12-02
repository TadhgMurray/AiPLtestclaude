#!/usr/bin/env python3
"""Writes asm/gen_layouts.c: a C program that prints, as NASM definitions, the
offset of every field of every structure in the compiler's headers, the size of
each structure, and the value of every enumeration constant. Its output is
asm/layouts.inc, which the assembly sources include. `make asm-check` runs it
again and compares, so the assembly can never silently disagree with the C."""
import re, sys, os

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
headers = ["util.h", "lexer.h", "ast.h", "core.h", "check.h"]

def strip_comments(t):
    t = re.sub(r"/\*.*?\*/", "", t, flags=re.S)
    return re.sub(r"//[^\n]*", "", t)

def fields_of(body):
    names = []
    depth = 0
    cur = ""
    for ch in body:
        if ch in "{(": depth += 1
        if ch in "})": depth -= 1
        if ch == ";" and depth == 0:
            decl = cur.strip()
            cur = ""
            if not decl: continue
            # several declarators can share one type: `Expr *a, *b, *c`
            parts = []
            d = 0
            piece = ""
            for c in decl:
                if c in "([": d += 1
                if c in ")]": d -= 1
                if c == "," and d == 0:
                    parts.append(piece); piece = ""
                else:
                    piece += c
            parts.append(piece)
            for p in parts:
                m = re.search(r"\(\s*\*\s*(\w+)\s*\)\s*\(", p)          # function pointer
                if not m: m = re.search(r"(\w+)\s*(\[[^\]]*\])*\s*(:\s*\d+)?\s*$", p)
                if m and not (len(m.groups()) >= 3 and m.group(3)): names.append(m.group(1))
        else:
            cur += ch
    return names

structs, enums = [], []
for h in headers:
    text = strip_comments(open(os.path.join(root, "src", h)).read())
    for m in re.finditer(r"typedef\s+struct\s*(\w*)\s*\{", text):
        start = m.end()
        depth, i = 1, start
        while depth:
            if text[i] == "{": depth += 1
            if text[i] == "}": depth -= 1
            i += 1
        body = text[start:i - 1]
        tail = re.match(r"\s*(\w+)\s*;", text[i:])
        if tail and "VEC(" not in body: structs.append((tail.group(1), fields_of(body)))
    for m in re.finditer(r"struct\s+(\w+)\s*\{", text):
        if text[max(0, m.start() - 8):m.start()].strip().endswith("typedef"): continue
        start = m.end()
        depth, i = 1, start
        while depth:
            if text[i] == "{": depth += 1
            if text[i] == "}": depth -= 1
            i += 1
        structs.append((m.group(1), fields_of(text[start:i - 1])))
    for m in re.finditer(r"(?:typedef\s+)?enum\s*\w*\s*\{([^}]*)\}", text):
        for item in m.group(1).split(","):
            name = item.split("=")[0].strip()
            if name: enums.append(name)

seen = set()
out = ['// Written by tools/gen_layouts.py. Prints asm/layouts.inc.', '#include <stddef.h>', '#include <stdio.h>', '#include "check.h"', '',
       'int main(void) {',
       '    puts("; Layouts of the compiler\'s structures and the values of its enumerations,");',
       '    puts("; taken from the C headers by tools/gen_layouts.py. Do not edit: run `make asm-layouts`.");']
for name, fields in structs:
    if name in seen or not fields: continue
    seen.add(name)
    out.append(f'    printf("\\n%%define {name}_size %zu\\n", sizeof({name}));')
    for f in fields:
        out.append(f'    printf("%%define {name}.{f} %zu\\n", offsetof({name}, {f}));')
out.append('    puts("");')
for e in enums:
    if e in seen: continue
    seen.add(e)
    out.append(f'    printf("%%define {e} %d\\n", (int){e});')
out += ['    return 0;', '}', '']
open(os.path.join(root, "asm", "gen_layouts.c"), "w").write("\n".join(out))
