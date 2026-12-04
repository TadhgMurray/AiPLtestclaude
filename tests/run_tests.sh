#!/bin/bash
# Runs the conformance tests. Usage: tests/run_tests.sh [name-filter]
#   CSAFE_TEST_SKIP=pattern leaves out tests whose path matches (for example `python` where Python is not installed)
#   CSAFE_FLAGS="--backend native" runs them through the native code generator (programs with foreign imports are left out)
#   tests/run/NAME.csafe + NAME.out            must build, and print exactly NAME.out
#   tests/reject/NAME.csafe [+ NAME.err]       must be refused, with the error on the line marked `// ERROR`;
#                                              with NAME.err, `csafe check` must print exactly that
#   tests/messages/NAME.csafe + NAME.txt       `csafe check` must print exactly NAME.txt (and, with NAME.json,
#                                              exactly that under `--messages json`). tests/update_messages.sh rewrites these.
#   tests/prove/NAME.csafe + NAME.report       `csafe check --explain` must print exactly NAME.report; a line
#                                              `// FLAGS: --explain-library` in the program asks for that report instead.
#                                              These reports are of the prover alone (`--no-z3`), unless the program
#                                              has a line `// NEEDS: z3`: then Z3 is asked too, and the test is
#                                              skipped where the compiler finds no Z3 (CSAFE_Z3, or `z3` on PATH)
#   tests/stop/NAME.csafe + .out + .stop       must build, print .out, then stop with the message in .stop
#                                              on the line marked `// STOP`; with NAME.err, everything the stop
#                                              prints must be exactly that. A line `// FLAGS: --trace` in the
#                                              program adds options to its build.
#   tests/test/NAME.csafe + NAME.out           `csafe test --quiet NAME.csafe` must print exactly NAME.out. A line
#                                              `// TEST: ...` gives more options and a filter; `// EXIT: N` the
#                                              exit status (default 0). Other files there are modules they import.
#   tests/doc/NAME.csafe + NAME.md             `csafe doc NAME.csafe` must print exactly NAME.md
ROOT=$(cd "$(dirname "$0")/.." && pwd)
export CS="${CSAFE:-$ROOT/build/csafe}"
export TMP=$(mktemp -d)
export OPT="${CSAFE_TEST_OPT:-1}"
# is there a Z3 for the prover to ask? (`csafe --version` says which one it would use)
if "$CS" --version 2>/dev/null | grep -q '^z3: not used'; then export Z3_FOUND=; else export Z3_FOUND=1; fi
FILTER="${1:-}"
trap 'rm -rf "$TMP"' EXIT

one() {
    f="$1"; kind=$(basename "$(dirname "$f")"); name=$(basename "$f" .csafe); dir=$(dirname "$f"); expected="$dir/$name.out"
    if [ "$name" = main ] && [ "$kind" != run ]; then      # a test made of several files: DIR/main.csafe + DIR/expected.out
        name="$kind"; kind=$(basename "$(dirname "$dir")"); expected="$dir/expected.out"
    fi
    exe="$TMP/$kind-$name"
    # the native code generator cannot link foreign code: those programs are left out when it is asked for
    case " $CSAFE_FLAGS " in *" native "*) if grep -q -E '^import (c|cpp|python) ' "$f"; then echo "SKIP $kind/$name"; return; fi;; esac
    case "$kind" in
    run)
        if ! "$CS" build $CSAFE_FLAGS --quiet --opt "$OPT" "$f" -o "$exe" 2>"$exe.err"; then echo "FAIL $kind/$name (does not build: $(head -1 "$exe.err"))"; return; fi
        timeout 20 "$exe" >"$exe.out" 2>"$exe.err2" </dev/null; rc=$?
        if ! cmp -s "$exe.out" "$expected"; then echo "FAIL $kind/$name (wrong output)"; return; fi
        if [ $rc -ge 70 ] || { [ -n "$CSAFE_TEST_STRICT" ] && [ $rc -ne 0 ]; }; then echo "FAIL $kind/$name (exit status $rc: $(grep -m1 -E "ERROR|SUMMARY|runtime error" "$exe.err2" || head -1 "$exe.err2"))"; return; fi
        echo "PASS $kind/$name";;
    reject)
        want=$(grep -n '// ERROR' "$f" | head -1 | cut -d: -f1)
        if "$CS" build $CSAFE_FLAGS --quiet --opt 0 "$f" -o "$exe" 2>"$exe.err"; then echo "FAIL $kind/$name (was accepted)"; return; fi
        got=$(grep -m1 -E '^[^ ]+:[0-9]+:[0-9]+: error:' "$exe.err" | cut -d: -f2)
        if [ -z "$got" ]; then echo "FAIL $kind/$name (no error message: $(head -1 "$exe.err"))"; return; fi
        if [ "$got" != "$want" ]; then echo "FAIL $kind/$name (error on line $got, expected line $want: $(grep -m1 'error:' "$exe.err" | cut -d: -f4-))"; return; fi
        if [ -f "$dir/$name.err" ]; then
            ( cd "$dir" && "$CS" check --quiet "$name.csafe" ) >/dev/null 2>"$exe.msg"
            if ! cmp -s "$exe.msg" "$dir/$name.err"; then echo "FAIL $kind/$name (the message changed: see tests/update_messages.sh)"; return; fi
        fi
        echo "PASS $kind/$name";;
    messages)
        ( cd "$dir" && "$CS" check "$name.csafe" ) >/dev/null 2>"$exe.msg"
        if ! cmp -s "$exe.msg" "$dir/$name.txt"; then echo "FAIL $kind/$name (the messages changed: see tests/update_messages.sh)"; return; fi
        if [ -f "$dir/$name.json" ]; then
            ( cd "$dir" && "$CS" check --messages json "$name.csafe" ) >/dev/null 2>"$exe.msg"
            if ! cmp -s "$exe.msg" "$dir/$name.json"; then echo "FAIL $kind/$name (the JSON messages changed: see tests/update_messages.sh)"; return; fi
        fi
        echo "PASS $kind/$name";;
    prove)
        flags=$(sed -n 's|^// FLAGS: ||p' "$f" | head -1)
        z3=--no-z3
        if grep -q '^// NEEDS: z3' "$f"; then
            if [ -z "$Z3_FOUND" ]; then echo "SKIP $kind/$name (no z3)"; return; fi
            z3=
        fi
        ( cd "$dir" && "$CS" check --quiet ${flags:---explain} $z3 "$name.csafe" ) >"$exe.out" 2>"$exe.err"
        if ! cmp -s "$exe.out" "$dir/$name.report"; then echo "FAIL $kind/$name (the proof report changed)"; return; fi
        echo "PASS $kind/$name";;
    stop)
        want=$(grep -n '// STOP' "$f" | head -1 | cut -d: -f1)
        flags=$(sed -n 's|^// FLAGS: ||p' "$f" | head -1)
        if ! ( cd "$dir" && "$CS" build $CSAFE_FLAGS $flags --quiet --opt "$OPT" "$name.csafe" -o "$exe" ) 2>"$exe.err"; then echo "FAIL $kind/$name (does not build: $(head -1 "$exe.err"))"; return; fi
        timeout 20 "$exe" >"$exe.out" 2>"$exe.err2" </dev/null; rc=$?
        if [ $rc -ne 70 ]; then echo "FAIL $kind/$name (exit status $rc, expected 70)"; return; fi
        if ! cmp -s "$exe.out" "$dir/$name.out"; then echo "FAIL $kind/$name (wrong output before the stop)"; return; fi
        msg=$(cat "$dir/$name.stop")
        line=$(head -1 "$exe.err2")
        case "$line" in
        "stop: $msg") ;;
        *":$want:"*": stop: $msg") ;;
        *) echo "FAIL $kind/$name (got: $line)"; return;;
        esac
        # (with `--trace` given for every test, a report has the calls in it and is not the stored one)
        case " $CSAFE_FLAGS " in *" --trace "*) ;; *)
            if [ -f "$dir/$name.err" ] && ! cmp -s "$exe.err2" "$dir/$name.err"; then echo "FAIL $kind/$name (the report of the stop changed: see tests/update_messages.sh)"; return; fi;;
        esac
        echo "PASS $kind/$name";;
    test)
        args=$(sed -n 's|^// TEST: ||p' "$f" | head -1)
        want=$(sed -n 's|^// EXIT: ||p' "$f" | head -1)
        ( cd "$dir" && "$CS" test $CSAFE_FLAGS --quiet "$name.csafe" $args ) >"$exe.out" 2>&1; rc=$?
        if [ "$rc" != "${want:-0}" ]; then echo "FAIL $kind/$name (exit status $rc, expected ${want:-0})"; return; fi
        # (with `--trace` given for every test, a report has the calls in it: only the lines that are not indented are compared)
        case " $CSAFE_FLAGS " in *" --trace "*)
            if ! cmp -s <(grep -v '^    ' "$exe.out") <(grep -v '^    ' "$dir/$name.out"); then echo "FAIL $kind/$name (wrong output)"; return; fi;;
        *)
            if ! cmp -s "$exe.out" "$dir/$name.out"; then echo "FAIL $kind/$name (wrong output)"; return; fi;;
        esac
        echo "PASS $kind/$name";;
    doc)
        ( cd "$dir" && "$CS" doc "$name.csafe" ) >"$exe.out" 2>&1
        if ! cmp -s "$exe.out" "$dir/$name.md"; then echo "FAIL $kind/$name (wrong output)"; return; fi
        echo "PASS $kind/$name";;
    esac
}
export -f one

{ find "$ROOT/tests/run" "$ROOT/tests/reject" "$ROOT/tests/stop" "$ROOT/tests/prove" -maxdepth 1 -name '*.csafe' 2>/dev/null
  for t in "$ROOT"/tests/messages/*.txt; do [ -f "$t" ] && echo "${t%.txt}.csafe"; done
  for t in "$ROOT"/tests/test/*.out; do [ -f "$t" ] && echo "${t%.out}.csafe"; done
  for t in "$ROOT"/tests/doc/*.md; do [ -f "$t" ] && echo "${t%.md}.csafe"; done
  find "$ROOT/tests/run" -mindepth 2 -maxdepth 2 -name main.csafe 2>/dev/null; } | grep -- "$FILTER" | grep -v -E -- "${CSAFE_TEST_SKIP:-^$}" | sort |
    xargs -P "${CSAFE_TEST_JOBS:-6}" -I{} bash -c 'one "$@"' _ {} >"$TMP/results"
sort "$TMP/results" | grep '^FAIL' || true
p=$(grep -c '^PASS' "$TMP/results"); n=$(grep -c -v '^SKIP' "$TMP/results")
s=$(grep -c '^SKIP.*(no z3)' "$TMP/results")
[ "$s" = 0 ] || echo "skipped: no z3 ($s test$([ "$s" = 1 ] || echo s) that need the Z3 solver; set CSAFE_Z3 or put z3 on PATH)"
echo "$p of $n tests pass"
[ "$p" = "$n" ]
