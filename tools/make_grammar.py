#!/usr/bin/env python3
"""Writes the editor colouring files under editor/ from the compiler's own table
of reserved words (src/lexer.c), so that the two cannot drift apart.

    python3 tools/make_grammar.py           write the files
    python3 tools/make_grammar.py --check   fail if a file on disk is out of date

A reserved word that is in none of the groups below stops the tool: put it in one.
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

GROUPS = {
    # what runs: branches, loops, jumps, and the words that go with them
    "control": """as assert break case check continue else for give if in is lock parallel reduce
                  return spawn tail try using while""",
    # what declares
    "declaration": """class datatype fixed import interface override private ref strict struct
                      var weak where""",
    # conditions for the prover
    "contract": "decreases ensures exists forall invariant requires",
    # built-in types
    "type": """bool byte char float int map ptr seq set string void
               i8 i16 i32 i64 u8 u16 u32 u64 f32 f64""",
    # values with a name
    "constant": "false none super this true",
}
# Words that are special only in some places (SPEC 3.4). Coloured where the place
# can be told from the words around them.
CONTEXTUAL = {
    "control": ["to", "step", "with", "from"],
    "contract": ["old", "result", "stops"],
    "declaration": ["test", "type"],
}


def reserved_words():
    src = open(os.path.join(ROOT, "src", "lexer.c")).read()
    m = re.search(r"static const char \*kw_names\[\] = \{(.*?)\};", src, re.S)
    if not m:
        sys.exit("make_grammar: cannot find kw_names in src/lexer.c")
    return re.findall(r'"([a-z0-9_]+)"', m.group(1))


def grouped():
    words = reserved_words()
    groups = {k: v.split() for k, v in GROUPS.items()}
    placed = [w for ws in groups.values() for w in ws]
    missing = [w for w in words if w not in placed]
    extra = [w for w in placed if w not in words]
    if missing:
        sys.exit("make_grammar: reserved words in no group: " + " ".join(missing))
    if extra:
        sys.exit("make_grammar: words in a group that are not reserved: " + " ".join(extra))
    return groups


def alt(words):
    return "\\b(?:" + "|".join(sorted(words)) + ")\\b"


ESCAPE = r"\\(?:[ntr0\\\"'{}]|x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f]{1,6}\})"


def textmate(groups):
    string_parts = [
        {"name": "constant.character.escape.csafe", "match": ESCAPE},
        {"name": "invalid.illegal.escape.csafe", "match": r"\\."},
        {
            "name": "meta.embedded.expression.csafe",
            "begin": r"\{", "end": r"\}",
            "beginCaptures": {"0": {"name": "punctuation.section.embedded.begin.csafe"}},
            "endCaptures": {"0": {"name": "punctuation.section.embedded.end.csafe"}},
            "patterns": [{"include": "#code"}],
        },
    ]
    code = [
        {"name": "comment.block.documentation.csafe", "match": r"///(?!/).*$"},
        {"name": "comment.line.double-slash.csafe", "match": r"//.*$"},
        {"include": "#block-comment"},
        {"name": "string.quoted.triple.raw.csafe", "begin": r'\br"""', "end": '"""'},
        {"name": "string.quoted.double.raw.csafe", "begin": r'\br"', "end": '"|$'},
        {"name": "string.quoted.triple.csafe", "begin": '"""', "end": '"""', "patterns": string_parts},
        {"name": "string.quoted.double.csafe", "begin": '"', "end": '"|$', "patterns": string_parts},
        {"name": "constant.character.csafe", "match": "'(?:" + ESCAPE + "|[^'\\\\])'"},
        {"name": "constant.numeric.csafe",
         "match": r"\b(?:0x[0-9A-Fa-f_]+|0b[01_]+|[0-9][0-9_]*(?:\.[0-9][0-9_]*)?(?:[eE][+-]?[0-9]+)?)\b"},
        # `test "name" {` at the start of a line, `type Name =`
        {"match": r'^\s*(test)\b(?=\s*")', "captures": {"1": {"name": "keyword.other.csafe"}}},
        {"match": r"^\s*(type)\b(?=\s+[A-Z])", "captures": {"1": {"name": "keyword.other.csafe"}}},
        {"match": r"\b(give)\s+(from)\b",
         "captures": {"1": {"name": "keyword.control.csafe"}, "2": {"name": "keyword.control.csafe"}}},
        {"match": r"\b(import)\s+(?:(python|c|cpp)\b)?",
         "captures": {"1": {"name": "keyword.other.csafe"}, "2": {"name": "keyword.other.csafe"}}},
        {"name": "keyword.control.csafe", "match": alt(groups["control"])},
        {"name": "keyword.other.csafe", "match": alt(groups["declaration"])},
        {"name": "keyword.other.contract.csafe", "match": alt(groups["contract"] + ["stops"])},
        {"name": "keyword.control.csafe", "match": r"\b(?:to|step|with)\b(?=\s*[\w({\[-])"},
        {"match": r"\[\s*(from)\s+(?=[\w\"])", "captures": {"1": {"name": "keyword.control.csafe"}}},
        {"name": "variable.language.csafe", "match": r"\b(?:old|result)\b"},
        {"name": "storage.type.csafe", "match": alt(groups["type"])},
        {"name": "constant.language.csafe", "match": alt(groups["constant"])},
        {"name": "entity.name.type.csafe", "match": r"\b[A-Z][A-Za-z0-9_]*\b"},
        {"name": "entity.name.function.csafe", "match": r"\b[a-z_][A-Za-z0-9_]*(?=\s*\()"},
        {"name": "keyword.operator.csafe", "match": r"=>|\.\.|\?\?|&&|\|\||[-+*/%<>=!&|^~?]=?"},
    ]
    return {
        "$schema": "https://raw.githubusercontent.com/martinring/tmlanguage/master/tmlanguage.json",
        "name": "CSafe",
        "scopeName": "source.csafe",
        "fileTypes": ["csafe"],
        "patterns": [{"include": "#code"}],
        "repository": {
            "code": {"patterns": code},
            "block-comment": {
                "name": "comment.block.csafe",
                "begin": r"/\*", "end": r"\*/",
                "patterns": [{"include": "#block-comment"}],
            },
        },
    }


def vim(groups):
    def kw(name, words):
        return "syn keyword %s %s" % (name, " ".join(sorted(words)))
    lines = [
        '" Vim syntax file for CSafe. Written by tools/make_grammar.py from the',
        '" reserved words in src/lexer.c: change that tool, not this file.',
        'if exists("b:current_syntax")',
        "  finish",
        "endif",
        "",
        kw("csafeControl", groups["control"]),
        kw("csafeDeclaration", groups["declaration"]),
        kw("csafeContract", groups["contract"] + ["stops"]),
        kw("csafeType", groups["type"]),
        kw("csafeConstant", groups["constant"]),
        "syn keyword csafeSpecial old result",
        r'syn match csafeControl "\<\(to\|step\|with\)\>\ze\s*[A-Za-z0-9_({\[-]"',
        r'syn match csafeControl "\<give\s\+from\>"',
        r'syn match csafeControl "\[\s*\zsfrom\ze\s\+[A-Za-z0-9_\"]"',
        r'syn match csafeDeclaration "^\s*\zstest\ze\s*\""',
        r'syn match csafeDeclaration "^\s*\zstype\ze\s\+[A-Z]"',
        r'syn match csafeDeclaration "\<import\s\+\zs\(python\|cpp\|c\)\>"',
        "",
        r'syn match csafeTypeName "\<[A-Z][A-Za-z0-9_]*\>"',
        r'syn match csafeFunction "\<[a-z_][A-Za-z0-9_]*\ze\s*("',
        r'syn match csafeNumber "\<\(0x[0-9A-Fa-f_]\+\|0b[01_]\+\|[0-9][0-9_]*\(\.[0-9][0-9_]*\)\=\([eE][+-]\=[0-9]\+\)\=\)\>"',
        r'''syn match csafeEscape contained "\\\([ntr0\\\"'{}]\|x[0-9A-Fa-f]\{2}\|u{[0-9A-Fa-f]\{1,6}}\)"''',
        r'syn region csafeInsert contained matchgroup=csafeEscape start="{" end="}" contains=TOP',
        r'''syn match csafeChar "'\(\\.\|\\x[0-9A-Fa-f]\{2}\|\\u{[0-9A-Fa-f]\{1,6}}\|[^'\\]\)'" contains=csafeEscape''',
        r'syn region csafeString start=+"+ skip=+\\.+ end=+"+ end=+$+ contains=csafeEscape,csafeInsert',
        r'syn region csafeString start=+"""+ end=+"""+ contains=csafeEscape,csafeInsert',
        r'syn region csafeRawString start=+\<r"+ end=+"+ end=+$+',
        r'syn region csafeRawString start=+\<r"""+ end=+"""+',
        "",
        "syn keyword csafeTodo contained TODO FIXME NOTE",
        r'syn region csafeBlockComment start="/\*" end="\*/" contains=csafeBlockComment,csafeTodo',
        r'syn match csafeComment "//.*$" contains=csafeTodo',
        r'syn match csafeDocComment "///\(/\)\@!.*$" contains=csafeTodo',
        "",
        "hi def link csafeControl Conditional",
        "hi def link csafeDeclaration Keyword",
        "hi def link csafeContract PreProc",
        "hi def link csafeType Type",
        "hi def link csafeTypeName Type",
        "hi def link csafeConstant Constant",
        "hi def link csafeSpecial Special",
        "hi def link csafeFunction Function",
        "hi def link csafeNumber Number",
        "hi def link csafeChar Character",
        "hi def link csafeString String",
        "hi def link csafeRawString String",
        "hi def link csafeEscape SpecialChar",
        "hi def link csafeComment Comment",
        "hi def link csafeBlockComment Comment",
        "hi def link csafeDocComment SpecialComment",
        "hi def link csafeTodo Todo",
        "",
        'let b:current_syntax = "csafe"',
    ]
    return "\n".join(lines) + "\n"


def main():
    groups = grouped()
    files = {
        "editor/vscode/syntaxes/csafe.tmLanguage.json": json.dumps(textmate(groups), indent=2) + "\n",
        "editor/vim/syntax/csafe.vim": vim(groups),
    }
    check = "--check" in sys.argv[1:]
    stale = []
    for rel, text in files.items():
        path = os.path.join(ROOT, rel)
        if check:
            if not os.path.exists(path) or open(path).read() != text:
                stale.append(rel)
            continue
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(text)
        print("wrote " + rel)
    if stale:
        sys.exit("out of date (run python3 tools/make_grammar.py): " + " ".join(stale))
    if check:
        print("the editor files match the reserved words in src/lexer.c")


if __name__ == "__main__":
    main()
