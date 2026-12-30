#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# Usage: link.sh executable layout [compute.o] [REVERSE] [SIGN_MODE]
layout=$2
flags=(-std=c17 -O3 -march=native -mprefer-vector-width=128 -ffreestanding -fno-pie -mno-red-zone -fomit-frame-pointer
       -fno-stack-protector -fno-stack-clash-protection -fno-jump-tables -fno-optimize-sibling-calls -fno-unwind-tables
       -fno-asynchronous-unwind-tables -fno-tree-loop-distribute-patterns -I. -Wall -Wextra -Werror)
objs=()
case "$layout" in
    external) flags+=(-DRAPTOR=0 -DCOMPACT=0);objs+=("$3");;
    matched) flags+=(-DRAPTOR=1 -DCOMPACT=0);;
    compact) flags+=(-DRAPTOR=1 -DCOMPACT=1);;
    *) exit 2;;
esac
as --64 -o "$tmp/start.o" src/start.s
gcc "${flags[@]}" "-DREVERSE=${4:-0}" "-DSIGN_MODE=${5:-0}" -c src/driver.c -o "$tmp/driver.o"
ld -static -z noexecstack --build-id=none -o "$1" "$tmp/start.o" "$tmp/driver.o" "${objs[@]}"
