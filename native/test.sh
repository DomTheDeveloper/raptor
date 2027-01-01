#!/bin/bash
set -euo pipefail
mkdir -p bin work results
unset RAPTOR_KERNEL_CACHE
for k in bounded stream fold;do
    raptor/raptorc labs/$k.rap --kernel work/test-$k.o
    ref=$k
    if [[ "$k" == bounded ]]; then ref=before;fi
    cmp work/$ref.o work/test-$k.o
done
gcc -O2 -c labs/guard.c -o work/guard.o
(
for v in '' c-;do
    gcc work/guard.o work/"$v"fold.o work/"$v"stream.o -o bin/"$v"guard
    bin/"$v"guard
done
gcc -O2 labs/verify.c work/test-bounded.o -o bin/verify
bin/verify
) | tee results/guard.txt
python3 checks.py | tee results/checks.txt
python3 compat.py | tee results/compat.txt
python3 regress.py | tee results/legacy.txt
