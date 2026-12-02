#!/bin/bash
# Builds each benchmark in C++ and in CSafe (through C, and with the native code
# generator) and prints the best of three run times.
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
printf "%-12s %8s %10s %10s %8s %8s   %s\n" benchmark "C++ ms" "CSafe-C ms" "native ms" "C speed" "native" "obligations"
for src in *.csafe; do
    name=${src%.csafe}
    [ -f "$name.cpp" ] || continue
    report=$($CS build --quiet --opt 3 --explain "$src" -o "/tmp/bench_$name.cs" | tail -1)
    $CS build --quiet --backend native "$src" -o "/tmp/bench_$name.nat" || continue
    clang++ -O3 "$name.cpp" -o "/tmp/bench_$name.cpp" || continue
    a=$(/tmp/bench_$name.cs); b=$(/tmp/bench_$name.cpp); c=$(/tmp/bench_$name.nat)
    cs=$(best /tmp/bench_$name.cs); cpp=$(best /tmp/bench_$name.cpp); nat=$(best /tmp/bench_$name.nat)
    pct=$(( cpp * 100 / (cs > 0 ? cs : 1) ))
    npct=$(( cpp * 100 / (nat > 0 ? nat : 1) ))
    printf "%-12s %8s %10s %10s %7s%% %7s%%   %s\n" "$name" "$cpp" "$cs" "$nat" "$pct" "$npct" "${report#total: }"
    [ "$a" = "$b" ] || echo "   note: outputs differ: CSafe '$a' vs C++ '$b'"
    [ "$c" = "$b" ] || echo "   note: outputs differ: CSafe native '$c' vs C++ '$b'"
done
