#!/bin/bash
# Looks for mistakes of the prover with random programs.
#   tests/fuzz_checked.sh [COUNT] [FIRST-SEED]        (default: 300 programs from seed 1)
# A proved obligation has no test in the program. `--checked` keeps the test anyway, so a
# program built both ways must behave the same: the same output, the same stop, the same
# exit status. Each program from tools/random_programs.py is built with and without
# `--checked`, by both code generators, and run. A difference means the prover claimed
# something false (or the two builds differ for another reason): the program is kept.
ROOT=$(cd "$(dirname "$0")/.." && pwd)
CS="${CSAFE:-$ROOT/build/csafe}"
COUNT="${1:-300}"; FIRST="${2:-1}"
DIR=$(mktemp -d)
KEEP="${FUZZ_KEEP:-$ROOT/build/fuzz_checked}"
refused=0; ran=0; same=0; stopped=0; slow=0; diff=0; proved=0; total=0
for ((s = FIRST; s < FIRST + COUNT; s++)); do
    f="$DIR/r$s.csafe"
    python3 "$ROOT/tools/random_programs.py" "$s" >"$f"
    bad=""
    if ! "$CS" check --quiet --explain "$f" >"$DIR/report" 2>"$DIR/msgs"; then refused=$((refused + 1)); continue; fi
    t=$(grep '^total:' "$DIR/report" | tail -1)
    total=$((total + $(echo "$t" | sed 's/^total: \([0-9]*\) .*/\1/')))
    proved=$((proved + $(echo "$t" | sed 's/.*, \([0-9]*\) proved.*/\1/')))
    for be in c native; do
        for mode in plain checked; do
            flag=""; [ "$mode" = checked ] && flag="--checked"
            if ! "$CS" build --quiet --backend "$be" $flag "$f" -o "$DIR/$be.$mode" >/dev/null 2>"$DIR/$be.$mode.build"; then
                echo "build-failed" >"$DIR/$be.$mode.res"
                continue
            fi
            timeout 5 "$DIR/$be.$mode" 2>"$DIR/$be.$mode.err" </dev/null | head -c 4000000 >"$DIR/$be.$mode.out"
            rc=${PIPESTATUS[0]}
            # where the program stopped is said with the file's own name, the same in both builds
            stop=$(grep -m1 'stop:' "$DIR/$be.$mode.err")
            if [ "$rc" = 124 ] || [ "$rc" = 141 ] || [[ "$stop" == *"out of stack"* ]]; then
                # cut off, or out of stack: how far the program got depends on the build, so only
                # the start of what it printed is compared
                { echo "no end: $([ -n "$stop" ] && echo "out of stack" || echo "cut off")"; head -n 40 "$DIR/$be.$mode.out"; } >"$DIR/$be.$mode.res"
            else
                { echo "exit $rc"; cat "$DIR/$be.$mode.out"; echo "$stop"; } >"$DIR/$be.$mode.res"
            fi
        done
        ran=$((ran + 1))
        if cmp -s "$DIR/$be.plain.res" "$DIR/$be.checked.res"; then
            same=$((same + 1))
            rc=$(head -1 "$DIR/$be.plain.res")
            [ "$rc" = "exit 70" ] && stopped=$((stopped + 1))
            [[ "$rc" == "no end:"* ]] && slow=$((slow + 1))
        else
            diff=$((diff + 1)); bad="$bad $be"
        fi
    done
    if [ -n "$bad" ]; then
        mkdir -p "$KEEP"
        cp "$f" "$KEEP/seed$s.csafe"
        echo "DIFFERENT (seed $s,$bad): kept as $KEEP/seed$s.csafe"
        diff "$DIR/${bad##* }.plain.res" "$DIR/${bad##* }.checked.res" | head -6
    fi
done
rm -rf "$DIR"
echo "$COUNT programs: $refused refused by the compiler, $((COUNT - refused)) built"
echo "$ran pairs of runs (with and without --checked, both code generators): $same the same ($stopped ending in a stop, $slow cut off after 5 s or out of stack), $diff different"
echo "obligations in the programs built: $proved of $total proved"
[ "$diff" -eq 0 ]
