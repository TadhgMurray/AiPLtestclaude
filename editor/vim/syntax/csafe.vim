" Vim syntax file for CSafe. Written by tools/make_grammar.py from the
" reserved words in src/lexer.c: change that tool, not this file.
if exists("b:current_syntax")
  finish
endif

syn keyword csafeControl as assert break case check continue else for give if in is lock parallel reduce return spawn tail try using while
syn keyword csafeDeclaration class datatype fixed import interface override private ref strict struct var weak where
syn keyword csafeContract decreases ensures exists forall invariant requires stops
syn keyword csafeType bool byte char f32 f64 float i16 i32 i64 i8 int map ptr seq set string u16 u32 u64 u8 void
syn keyword csafeConstant false none super this true
syn keyword csafeSpecial old result
syn match csafeControl "\<\(to\|step\|with\)\>\ze\s*[A-Za-z0-9_({\[-]"
syn match csafeControl "\<give\s\+from\>"
syn match csafeControl "\[\s*\zsfrom\ze\s\+[A-Za-z0-9_\"]"
syn match csafeDeclaration "^\s*\zstest\ze\s*\""
syn match csafeDeclaration "^\s*\zstype\ze\s\+[A-Z]"
syn match csafeDeclaration "\<import\s\+\zs\(python\|cpp\|c\)\>"

syn match csafeTypeName "\<[A-Z][A-Za-z0-9_]*\>"
syn match csafeFunction "\<[a-z_][A-Za-z0-9_]*\ze\s*("
syn match csafeNumber "\<\(0x[0-9A-Fa-f_]\+\|0b[01_]\+\|[0-9][0-9_]*\(\.[0-9][0-9_]*\)\=\([eE][+-]\=[0-9]\+\)\=\)\>"
syn match csafeEscape contained "\\\([ntr0\\\"'{}]\|x[0-9A-Fa-f]\{2}\|u{[0-9A-Fa-f]\{1,6}}\)"
syn region csafeInsert contained matchgroup=csafeEscape start="{" end="}" contains=TOP
syn match csafeChar "'\(\\.\|\\x[0-9A-Fa-f]\{2}\|\\u{[0-9A-Fa-f]\{1,6}}\|[^'\\]\)'" contains=csafeEscape
syn region csafeString start=+"+ skip=+\\.+ end=+"+ end=+$+ contains=csafeEscape,csafeInsert
syn region csafeString start=+"""+ end=+"""+ contains=csafeEscape,csafeInsert
syn region csafeRawString start=+\<r"+ end=+"+ end=+$+
syn region csafeRawString start=+\<r"""+ end=+"""+

syn keyword csafeTodo contained TODO FIXME NOTE
syn region csafeBlockComment start="/\*" end="\*/" contains=csafeBlockComment,csafeTodo
syn match csafeComment "//.*$" contains=csafeTodo
syn match csafeDocComment "///\(/\)\@!.*$" contains=csafeTodo

hi def link csafeControl Conditional
hi def link csafeDeclaration Keyword
hi def link csafeContract PreProc
hi def link csafeType Type
hi def link csafeTypeName Type
hi def link csafeConstant Constant
hi def link csafeSpecial Special
hi def link csafeFunction Function
hi def link csafeNumber Number
hi def link csafeChar Character
hi def link csafeString String
hi def link csafeRawString String
hi def link csafeEscape SpecialChar
hi def link csafeComment Comment
hi def link csafeBlockComment Comment
hi def link csafeDocComment SpecialComment
hi def link csafeTodo Todo

let b:current_syntax = "csafe"
