#!/bin/bash
# Rewrites the expected messages of the tests from what the compiler prints now:
#   tests/reject/NAME.err, tests/messages/NAME.txt and tests/messages/NAME.json (where one exists),
#   and tests/stop/NAME.err (where one exists): what the program prints when it stops.
# Read the difference (`git diff tests`) before committing it: these files are what a
# programmer will see. A new test in tests/messages needs an empty NAME.txt to start with.
ROOT=$(cd "$(dirname "$0")/.." && pwd)
CS="${CSAFE:-$ROOT/build/csafe}"
cd "$ROOT/tests/reject" || exit 1
for f in *.csafe; do "$CS" check --quiet "$f" >/dev/null 2>"${f%.csafe}.err"; done
cd "$ROOT/tests/messages" || exit 1
for t in *.txt; do
    n="${t%.txt}"
    "$CS" check "$n.csafe" >/dev/null 2>"$n.txt"
    if [ -f "$n.json" ]; then "$CS" check --messages json "$n.csafe" >/dev/null 2>"$n.json"; fi
done
cd "$ROOT/tests/stop" || exit 1
tmp=$(mktemp)
for t in *.err; do
    n="${t%.err}"
    "$CS" build --quiet $(sed -n 's|^// FLAGS: ||p' "$n.csafe" | head -1) "$n.csafe" -o "$tmp" && "$tmp" >/dev/null 2>"$n.err" </dev/null
done
rm -f "$tmp"
echo "updated: $(ls "$ROOT"/tests/reject/*.err | wc -l) reject messages, $(ls "$ROOT"/tests/messages/*.txt | wc -l) message tests, $(ls "$ROOT"/tests/stop/*.err | wc -l) stop reports"
