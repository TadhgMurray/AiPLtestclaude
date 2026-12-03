#!/bin/bash
# Rewrites the expected messages of the tests from what the compiler prints now:
#   tests/reject/NAME.err, tests/messages/NAME.txt and tests/messages/NAME.json (where one exists).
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
echo "updated: $(ls "$ROOT"/tests/reject/*.err | wc -l) reject messages, $(ls "$ROOT"/tests/messages/*.txt | wc -l) message tests"
