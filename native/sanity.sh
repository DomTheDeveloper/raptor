#!/bin/bash
set -euo pipefail
export ASAN_OPTIONS=detect_leaks=0
mkdir -p work
flags=(-pthread -std=gnu11 -march=native -O2 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -fno-pie -no-pie)
av=(-ldl -lcrypto -l:libdeflate.so.0)
gcc "${flags[@]}" -ffunction-sections -fdata-sections -Wl,--gc-sections labs/rows.c -o work/rows
work/rows
gcc "${flags[@]}" labs/joins.c -lz -o work/joins
work/joins
for i in 2 3 4 5; do
    if [[ "$i" == 2 ]];then
        app=video
        adapter=av
        inputs=(work/test.mkv work/fresh.mkv)
        if [[ -e work/long.mkv ]];then inputs+=(work/long.mkv); fi
        libs=("${av[@]}")
    else
        app=fastgzip
        adapter=fastgz
        inputs=(work/input.gz work/fresh.gz)
        libs=(-lz -l:libdeflate.so.0)
        if [[ "$i" == 3 ]]; then app=gzip; adapter=strict; libs=(-DHAVE_HIDDEN upstream/zlib/zutil.c raptor/verified/io/queue_trees.c -lz); fi
        if [[ "$i" == 4 ]]; then app=members; adapter=members; fi
    fi
    gcc "${flags[@]}" -DAPP=$i labs/manual.c raptor/verified/io/$adapter.c "${libs[@]}" -o work/safe
    for input in "${inputs[@]}";do
        work/safe "$input" >work/safe.out
        "bin/$app-native" "$input" | cmp - work/safe.out
        echo PASS "$app" "$input" ASan UBSan
    done
    gcc "${flags[@]}" -DAPP=$i labs/manual.c labs/no_threads.c -Wl,--wrap=pthread_create \
        raptor/verified/io/$adapter.c "${libs[@]}" -o work/serial
    work/serial "${inputs[-1]}" >work/serial.out
    cmp work/safe.out work/serial.out
    echo PASS "$app" failed thread launch
    for k in 1 2 3; do
        RAPTOR_TEST_FAIL_AT=$k timeout 30 work/serial "${inputs[0]}" >work/serial.out
        "bin/$app-native" "${inputs[0]}" | cmp - work/serial.out
    done
    echo PASS "$app" selective worker launch failures
done
gcc "${flags[@]}" -Iupstream -DAPP=1 labs/manual.c raptor/verified/io/sql.c raptor/verified/io/sqlite3.o -lm -ldl -pthread -o work/safe
for input in work/tiles.db work/fresh.db; do
    work/safe "$input" >work/safe.out
    bin/sqlite-native "$input" | cmp - work/safe.out
    echo PASS sqlite "$input" ASan UBSan
done
# Force the raw queue under instrumentation, including tiny and partial feeds.
if (( $(python3 -c 'import os;print(len(os.sched_getaffinity(0)))') >= 3 )); then
    gcc "${flags[@]}" -DHAVE_HIDDEN -fvisibility=hidden labs/tokens.c \
        upstream/zlib/zutil.c raptor/verified/io/queue_trees.c -lz -o work/test-tokens
    python3 -c 'from tokencheck import check; check("work/test-tokens")'
fi
gcc "${flags[@]}" -DHAVE_HIDDEN -fvisibility=hidden labs/packcheck.c -o work/packcheck
work/packcheck
