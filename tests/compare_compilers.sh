#!/bin/bash
# Checks that the two implementations of the compiler behave identically:
# for every test program, the same messages, the same exit status, the same
# proof report, the same generated C and the same native executable, byte for byte.
#   tests/compare_compilers.sh [name-filter]
#   CSAFE_COMPARE_LIST=FILE compares the programs listed in FILE (one path a line)
#   instead of those in tests/ and bench/.
ROOT=$(cd "$(dirname "$0")/.." && pwd)
A="${CSAFE_A:-$ROOT/build/csafe}"
B="${CSAFE_B:-$ROOT/build/csafe-asm}"
FILTER="${1:-}"
export A B TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

one() {
    f="$1"; dir=$(dirname "$f"); name=$(echo "$f" | tr '/' '_')
    for flags in "" "--checked" "--no-prove"; do
        ( cd "$dir" && "$A" check --explain $flags "$(basename "$f")" >"$TMP/$name.a.out" 2>"$TMP/$name.a.err"; echo $? >"$TMP/$name.a.rc" )
        ( cd "$dir" && "$B" check --explain $flags "$(basename "$f")" >"$TMP/$name.b.out" 2>"$TMP/$name.b.err"; echo $? >"$TMP/$name.b.rc" )
        for part in out err rc; do
            if ! cmp -s "$TMP/$name.a.$part" "$TMP/$name.b.$part"; then echo "DIFF $f ($part${flags:+, $flags})"; return; fi
        done
        if [ "$(cat "$TMP/$name.a.rc")" = 0 ]; then
            # the generated C; the program is not built (`--emit-c` with `check` writes the file and stops)
            ( cd "$dir" && "$A" check --quiet $flags --emit-c "$TMP/$name.a.c" "$(basename "$f")" >/dev/null 2>&1 )
            ( cd "$dir" && "$B" check --quiet $flags --emit-c "$TMP/$name.b.c" "$(basename "$f")" >/dev/null 2>&1 )
            if ! cmp -s "$TMP/$name.a.c" "$TMP/$name.b.c"; then echo "DIFF $f (generated C${flags:+, $flags})"; return; fi
            # the executable the native code generator writes (programs with foreign imports have none)
            if [ -z "$flags" ]; then
                ( cd "$dir" && "$A" build --quiet --backend native "$(basename "$f")" -o "$TMP/$name.a.exe" >/dev/null 2>"$TMP/$name.a.nerr"; echo $? >"$TMP/$name.a.nrc" )
                ( cd "$dir" && "$B" build --quiet --backend native "$(basename "$f")" -o "$TMP/$name.b.exe" >/dev/null 2>"$TMP/$name.b.nerr"; echo $? >"$TMP/$name.b.nrc" )
                if ! cmp -s "$TMP/$name.a.nrc" "$TMP/$name.b.nrc" || ! cmp -s "$TMP/$name.a.nerr" "$TMP/$name.b.nerr"; then echo "DIFF $f (native build messages)"; return; fi
                if [ -f "$TMP/$name.a.exe" ] && ! cmp -s "$TMP/$name.a.exe" "$TMP/$name.b.exe"; then echo "DIFF $f (native executable)"; return; fi
                rm -f "$TMP/$name.a.exe" "$TMP/$name.b.exe"
            fi
        fi
    done
    echo "SAME $f"
}
export -f one

{ if [ -n "$CSAFE_COMPARE_LIST" ]; then cat "$CSAFE_COMPARE_LIST"; else find "$ROOT/tests" "$ROOT/bench" -name '*.csafe' 2>/dev/null; fi; } | grep -- "$FILTER" | sort |
    xargs -P "${CSAFE_TEST_JOBS:-6}" -I{} bash -c 'one "$@"' _ {} >"$TMP/results"
grep '^DIFF' "$TMP/results" | sort || true
same=$(grep -c '^SAME' "$TMP/results"); n=$(wc -l <"$TMP/results")
echo "$same of $n programs: the two compilers agree"
[ "$same" = "$n" ]
