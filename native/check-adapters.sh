#!/bin/bash
# Exercise production compression adapters on machines without AVX-512.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p work
tmp=$(mktemp -d "$PWD/work/check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp"/{bin,reference,work}
for path in bin reference; do
    tree=raptor
    if [[ "$path" == reference ]]; then tree=locked; fi
    for spec in 'gzip gz 3' 'fastgzip fastgz 5' 'members members 4'; do
        read -r app adapter id <<< "$spec"
        extra=()
        if [[ $app == gzip && $tree == raptor ]]; then
            adapter=strict
            extra=(-DHAVE_HIDDEN upstream/zlib/{zutil,trees}.c)
        elif [[ $app == gzip ]]; then
            extra=(-DHAVE_HIDDEN upstream/zlib/{zutil,trees,deflate}.c)
        fi
        gcc -std=gnu11 -Wall -Wextra -O2 -pthread -DAPP="$id" labs/portable.c "${extra[@]}" \
            "$tree/verified/io/$adapter.c" -lz -l:libdeflate.so.0 -o "$tmp/$path/$app-native"
    done
done
cp segmentcheck.py "$tmp/"
(cd "$tmp" && python3 segmentcheck.py)
