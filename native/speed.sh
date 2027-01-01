#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p work results bin reference
unset RAPTOR_SPECIALIZE RAPTOR_THREADS RAPTOR_SMALL RAPTOR_STREAM RAPTOR_KERNEL_CACHE RAPTOR_AV_LINK RAPTOR_FULL_LINK
export RAPTOR_BENCH_BLOCKS=${RAPTOR_BENCH_BLOCKS:-20}
export FIXCPU=$(python3 -c 'import os;print(min(os.sched_getaffinity(0)))')
python3 baseline.py
for tree in wide raptor; do
    make -C "$tree" -j2
    make -C "$tree/verified" images -j2
done
gcc -O2 probe.c -o bin/probe
python3 fixtures.py
python3 fresh.py
python3 speedbench.py build
python3 speedbench.py check
python3 policycheck.py
python3 previewcheck.py
python3 loweringcheck.py
python3 tokencheck.py
python3 layoutcheck.py
python3 membercheck.py
python3 segmentcheck.py
bash sanity.sh
python3 kernelrace.py
python3 loopstats.py
python3 speedbench.py specialize
python3 previewcheck.py
python3 segmentcheck.py
python3 speedbench.py check
python3 specialcheck.py
bash specialguard.sh
python3 speedbench.py run
python3 speedreport.py
python3 changed.py
python3 loopcost.py
if [[ $RAPTOR_BENCH_BLOCKS == 20 ]]; then
    python3 confirm.py
    python3 repeatcheck.py
fi
