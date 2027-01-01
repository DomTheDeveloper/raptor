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
gcc "${flags[@]}" labs/widecopy.c -lz -o "$d/copy"
"$d/copy"
gcc "${flags[@]}" -pthread -DRP_WIDE_MATCH -DHAVE_HIDDEN -fvisibility=hidden \
    labs/tokens.c upstream/zlib/zutil.c raptor/verified/io/queue_trees.c -lz -o "$d/tokens"
python3 -c 'import sys,tokencheck; tokencheck.check(sys.argv[1])' "$d/tokens"
