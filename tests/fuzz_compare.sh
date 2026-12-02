#!/bin/bash
# Compares the two implementations of the compiler on random programs.
#   tests/fuzz_compare.sh [COUNT] [FIRST-SEED]        (default: 200 programs from seed 1)
# tools/random_programs.py writes small programs that lean on the prover: loops, counters,
# every whole-number width near its limits, slices, contracts, `forall`, classes with
# invariants, generators. Many are refused on purpose, so messages are compared too.
ROOT=$(cd "$(dirname "$0")/.." && pwd)
COUNT="${1:-200}"; FIRST="${2:-1}"
DIR=$(mktemp -d)
trap 'rm -rf "$DIR"' EXIT
for ((s = FIRST; s < FIRST + COUNT; s++)); do
    python3 "$ROOT/tools/random_programs.py" "$s" >"$DIR/r$s.csafe"
    echo "$DIR/r$s.csafe"
done >"$DIR/list"
CSAFE_COMPARE_LIST="$DIR/list" "$ROOT/tests/compare_compilers.sh"
