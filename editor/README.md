# Editor support

Colouring for `.csafe` files. Both files are written by `tools/make_grammar.py`
from the reserved words in `src/lexer.c`; `python3 tools/make_grammar.py --check`
fails when they are out of date.

## Vim and Neovim

    mkdir -p ~/.vim/syntax ~/.vim/ftdetect
    cp editor/vim/syntax/csafe.vim ~/.vim/syntax/
    cp editor/vim/ftdetect/csafe.vim ~/.vim/ftdetect/

For Neovim the directory is `~/.config/nvim` in place of `~/.vim`.

## VS Code

    cp -r editor/vscode ~/.vscode/extensions/csafe

and start VS Code again. `editor/vscode/syntaxes/csafe.tmLanguage.json` is a
TextMate grammar, which other editors read too (Sublime Text, the JetBrains
editors through their TextMate bundles, `bat`).

## Messages in the editor

`csafe check --messages json FILE.csafe` prints one JSON object per message, with
its kind, file, line, column, width, text, help lines and notes, for an editor to
show in place.
