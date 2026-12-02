#!/bin/bash
# Checks that natively built programs give back all their memory: builds every program in
# tests/run with `--backend native` against the checking run-time image
# (build/csafe_rt_debug.bin, from `make build/csafe_rt_debug.bin`) and reads its count of
# blocks still alive at exit.
#   tests/native_leaks.sh [name-filter]
# Programs with foreign imports are left out (the native code generator cannot link them).
ROOT=$(cd "$(dirname "$0")/.." && pwd)
export CS="${CSAFE:-$ROOT/build/csafe}" ROOT
export TMP=$(mktemp -d)
FILTER="${1:-}"
trap 'rm -rf "$TMP"' EXIT
# Global variables are alive until the program ends, so these programs report their globals.
export EXPECTED_ALIVE="run/s06_globals"

one() {
    f="$1"; name="${f#$ROOT/tests/}"; name="${name%.csafe}"; exe="$TMP/$(echo "$name" | tr '/' '_')"
    if grep -q -E '^import (c|cpp|python) ' "$f"; then echo "SKIP $name"; return; fi
    if ! CSAFE_NATIVE_RT="$ROOT/build/csafe_rt_debug.bin" "$CS" build --quiet --backend native "$f" -o "$exe" 2>"$exe.err"; then
        echo "FAIL $name (does not build: $(head -1 "$exe.err"))"; return
    fi
    r=$(CSN_ALLOC_REPORT=1 timeout 120 "$exe" 2>&1 </dev/null | grep '^csn:' | tail -1)
    rm -f "$exe"
    case " $EXPECTED_ALIVE " in *" $name "*) echo "PASS $name (globals: $r)"; return;; esac
    if [ "$r" = "csn: 0 blocks alive at exit" ]; then echo "PASS $name"; else echo "FAIL $name (${r:-no report})"; fi
}
export -f one

{ find "$ROOT/tests/run" -maxdepth 1 -name '*.csafe'; find "$ROOT/tests/run" -mindepth 2 -maxdepth 2 -name main.csafe; } |
    grep -- "$FILTER" | sort | xargs -P "${CSAFE_TEST_JOBS:-6}" -I{} bash -c 'one "$@"' _ {} >"$TMP/results"
sort "$TMP/results" | grep '^FAIL' || true
p=$(grep -c '^PASS' "$TMP/results"); n=$(grep -c -v '^SKIP' "$TMP/results")
echo "$p of $n natively built programs release all their memory"
[ "$p" = "$n" ]
