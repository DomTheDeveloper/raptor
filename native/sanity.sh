#!/bin/bash
set -euo pipefail
export ASAN_OPTIONS=detect_leaks=0
mkdir -p work
flags=(-std=gnu11 -march=native -O2 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -fno-pie -no-pie)
av=(-l:libavformat.so.61 -l:libavcodec.so.61 -l:libavutil.so.59 -lcrypto -l:libdeflate.so.0)
gcc "${flags[@]}" -ffunction-sections -fdata-sections -Wl,--gc-sections labs/rows.c -o work/rows
work/rows
for i in 2 5; do
    if [[ "$i" == 2 ]];then
        app=video
        adapter=av
        inputs=(work/test.mkv work/fresh.mkv)
        libs=("${av[@]}")
    else
        app=fastgzip
        adapter=fastgz
        inputs=(work/input.gz work/fresh.gz)
        libs=(-lz -l:libdeflate.so.0)
    fi
    gcc "${flags[@]}" -DAPP=$i labs/manual.c raptor/verified/io/$adapter.c "${libs[@]}" -o work/safe
    for input in "${inputs[@]}";do
        work/safe "$input" >work/safe.out
        "bin/$app-native" "$input" | cmp - work/safe.out
        echo PASS "$app" "$input" ASan UBSan
    done
done
gcc "${flags[@]}" -Iupstream -DAPP=1 labs/manual.c raptor/verified/io/sql.c raptor/verified/io/sqlite3.o -lm -ldl -pthread -o work/safe
for input in work/tiles.db work/fresh.db; do
    work/safe "$input" >work/safe.out
    bin/sqlite-native "$input" | cmp - work/safe.out
    echo PASS sqlite "$input" ASan UBSan
done
