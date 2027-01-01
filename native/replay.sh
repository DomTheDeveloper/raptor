#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p work results bin
unset ONLY RAPTOR_KERNEL_CACHE RAPTOR_AV_LINK RAPTOR_FULL_LINK RAPTOR_SMALL EXTRA_TREE
export CPU=${CPU:-$(python3 -c 'import os;print(min(os.sched_getaffinity(0)))')}
export FIXCPU="$CPU"
python3 baseline.py
make -C before -j2
make -C raptor -j2
gcc -O2 probe.c -o bin/probe
bin/probe results/sqlite-build.txt make -C raptor/verified io/sqlite3.o
bin/probe results/old-sqlite-build.txt make -C before/verified io/sqlite3.o
make -C before/verified images
make -C raptor/verified pipelines
rm -f raptor/verified/io/*.rti
taskset -c "$CPU" bin/probe results/setup.txt make -C raptor/verified images
before/raptorc labs/bounded.rap --kernel work/before.o
for k in stream fold;do
    before/raptorc labs/$k.rap --kernel work/$k.o
    extra=()
    if [[ "$k" == fold ]]; then extra=(-DFOLD);fi
    gcc -O3 -march=native -fPIC -fwrapv -ffunction-sections -fdata-sections "${extra[@]}" -c labs/tuned.c -o work/c-$k.o
done
python3 fixtures.py
python3 fresh.py
bash measure.sh
bash validate.sh
python3 report.py
