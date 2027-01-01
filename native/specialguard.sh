#!/bin/bash
set -euo pipefail
export ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0}
d=$(mktemp -d work/guard.XXXXXXXX)
trap 'rm -rf "$d"' EXIT
g++ -std=c++17 -O0 labs/specialguard.cpp -lcrypto -o "$d/emit"
"$d/emit" >"$d/inline.c"
flags=(-O3 -march=native -fwrapv -fsanitize=address,undefined -fno-sanitize-recover=all -fno-pie -no-pie)
gcc "${flags[@]}" "$d/inline.c" -o "$d/ops"
"$d/ops"
gcc "${flags[@]}" -Dmain=op_test -c "$d/inline.c" -o "$d/inline.o"
gcc "${flags[@]}" labs/guard.c "$d/inline.o" -o "$d/guards"
"$d/guards"
