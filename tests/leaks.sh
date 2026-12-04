#!/bin/bash
# Checks that programs give back all their memory. Every program in tests/run is built twice:
#   through C with `--leak-check`, which must end with "leak check: every object was released";
#   natively against the checking run-time image (build/csafe_rt_debug.bin), which must report
#   no blocks alive at exit.
#   tests/leaks.sh [name-filter]
# Programs with foreign imports are only built through C (the native generator cannot link them).
ROOT=$(cd "$(dirname "$0")/.." && pwd)
export CS="${CSAFE:-$ROOT/build/csafe}" ROOT
export TMP=$(mktemp -d)
FILTER="${1:-}"
trap 'rm -rf "$TMP"' EXIT
# Global variables are alive until the program ends, so natively these programs report their globals.
export GLOBALS_ALIVE="run/s04_map_change_order run/s06_globals run/s06_global_element_called run/x_spawn_globals"

one() {
    f="$1"; name="${f#$ROOT/tests/}"; name="${name%.csafe}"; exe="$TMP/$(echo "$name" | tr '/' '_')"
    if ! "$CS" build --quiet --leak-check "$f" -o "$exe" 2>"$exe.err"; then echo "FAIL $name (does not build: $(head -1 "$exe.err"))"; return; fi
    r=$(timeout 120 "$exe" 2>&1 </dev/null | grep '^leak check:' | tail -1)
    rm -f "$exe"
    if [ "$r" != "leak check: every object was released" ]; then echo "FAIL $name (through C: ${r:-no report})"; return; fi
    if grep -q -E '^import (c|cpp|python) ' "$f"; then echo "PASS $name"; return; fi
    if ! CSAFE_NATIVE_RT="$ROOT/build/csafe_rt_debug.bin" "$CS" build --quiet --backend native "$f" -o "$exe" 2>"$exe.err"; then
        echo "FAIL $name (does not build natively: $(head -1 "$exe.err"))"; return
    fi
    r=$(CSN_ALLOC_REPORT=1 timeout 120 "$exe" 2>&1 </dev/null | grep '^csn:' | tail -1)
    rm -f "$exe"
    case " $GLOBALS_ALIVE " in *" $name "*) echo "PASS $name"; return;; esac
    if [ "$r" = "csn: 0 blocks alive at exit" ]; then echo "PASS $name"; else echo "FAIL $name (native: ${r:-no report})"; fi
}
export -f one

{ find "$ROOT/tests/run" -maxdepth 1 -name '*.csafe'; find "$ROOT/tests/run" -mindepth 2 -maxdepth 2 -name main.csafe; } |
    grep -- "$FILTER" | sort | xargs -P "${CSAFE_TEST_JOBS:-6}" -I{} bash -c 'one "$@"' _ {} >"$TMP/results"
sort "$TMP/results" | grep '^FAIL' || true
p=$(grep -c '^PASS' "$TMP/results"); n=$(wc -l <"$TMP/results")
echo "$p of $n programs release all their memory"
[ "$p" = "$n" ]
