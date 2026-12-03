#!/bin/bash
# Builds and runs every example and compares its output with examples/expected/NAME.out.
#   examples/run.sh [name-filter]        both back ends (native is skipped for foreign imports)
#   BACKENDS="c" examples/run.sh         only one
#   examples/args/NAME                   optional: the program's arguments, one per line
# Run from anywhere; programs run with the repository root as working directory.
ROOT=$(cd "$(dirname "$0")/.." && pwd)
CS="${CSAFE:-$ROOT/build/csafe}"
BACKENDS="${BACKENDS:-c native}"
FILTER="${1:-}"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT" || exit 1
pass=0; fail=0
for f in examples/*.csafe; do
    name=$(basename "$f" .csafe)
    case "$name" in *"$FILTER"*) ;; *) continue;; esac
    args=()
    if [ -f "examples/args/$name" ]; then mapfile -t args < "examples/args/$name"; fi
    for be in $BACKENDS; do
        if [ "$be" = native ] && grep -q -E '^import (c|cpp|python) ' "$f"; then
            printf 'SKIP %-12s %-7s (foreign code needs --backend c)\n' "$name" "$be"; continue
        fi
        exe="$TMP/$name-$be"
        if ! "$CS" build --quiet --backend "$be" "$f" -o "$exe" 2>"$exe.err"; then
            printf 'FAIL %-12s %-7s does not build: %s\n' "$name" "$be" "$(head -1 "$exe.err")"; fail=$((fail+1)); continue
        fi
        timeout 60 "$exe" "${args[@]}" >"$exe.out" 2>"$exe.err" </dev/null; rc=$?
        if [ $rc -ne 0 ]; then
            printf 'FAIL %-12s %-7s exit status %d: %s\n' "$name" "$be" "$rc" "$(head -1 "$exe.err")"; fail=$((fail+1))
        elif ! cmp -s "$exe.out" "examples/expected/$name.out"; then
            printf 'FAIL %-12s %-7s wrong output (diff expected actual: %s)\n' "$name" "$be" "$(diff "examples/expected/$name.out" "$exe.out" | head -3 | tr '\n' ' ')"; fail=$((fail+1))
        else
            printf 'PASS %-12s %-7s\n' "$name" "$be"; pass=$((pass+1))
        fi
    done
done
echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
