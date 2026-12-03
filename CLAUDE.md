# CSafe

A C-looking, memory-safe language with a prover. `docs/STATUS.md` lists what
exists today, what is planned, and the decisions that are waiting.

## Commits

- Author and committer are the repository owner, never Claude. Before the first
  commit of a session, run:

      git config user.name "TadhgMurray"
      git config user.email "260946494+TadhgMurray@users.noreply.github.com"
      git config commit.gpgsign false

- Commit messages carry no `Co-Authored-By: Claude ...` line and no
  `Claude-Session:` line. Pull request descriptions carry no "Generated with
  Claude Code" text and no session link. `.claude/settings.json` turns these
  lines off; this rule holds also where that file is not read.
- No model name anywhere in the repository.

## Working here

- Build with `make`. Test with `./tests/run_tests.sh`; repeat with
  `CSAFE_FLAGS="--backend native"`, `"--trace"` and `"--checked"` after a change
  to the compiler or the run-time library. `make leaks` runs the tests under a
  leak check.
- The compiler is in `src/`, the run-time library in `runtime/`, the standard
  library in `lib/`. `asm/` is frozen: do not port changes to it.
