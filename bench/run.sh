#!/bin/bash
# Builds each benchmark in CSafe and C++ and prints the best of three run times.
cd "$(dirname "$0")"
CS=../build/csafe
best() {   # best of 3 wall-clock seconds for a command
    local b=999999
    for _ in 1 2 3; do
        local s=$(date +%s%N); "$@" >/dev/null; local e=$(date +%s%N)
        local t=$(( (e - s) / 1000000 )); [ $t -lt $b ] && b=$t
    done
    echo $b
}
printf "%-12s %10s %10s %8s   %s\n" benchmark "CSafe ms" "C++ ms" "speed" "obligations"
for src in *.csafe; do
    name=${src%.csafe}
    [ -f "$name.cpp" ] || continue
    report=$($CS build --quiet --opt 3 --explain "$src" -o "/tmp/bench_$name.cs" | tail -1)
    clang++ -O3 "$name.cpp" -o "/tmp/bench_$name.cpp" || continue
    a=$(/tmp/bench_$name.cs); b=$(/tmp/bench_$name.cpp)
    cs=$(best /tmp/bench_$name.cs); cpp=$(best /tmp/bench_$name.cpp)
    pct=$(( cpp * 100 / (cs > 0 ? cs : 1) ))
    printf "%-12s %10s %10s %7s%%   %s\n" "$name" "$cs" "$cpp" "$pct" "${report#total: }"
    [ "$a" = "$b" ] || echo "   note: outputs differ: CSafe '$a' vs C++ '$b'"
done
