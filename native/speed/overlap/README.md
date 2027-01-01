# Native pipeline scheduling and cold-start overlap

[End-to-end results](results.md) · [Independent rerun](confirm.md) · [Change isolation](isolate.md) · [RAPTOR and C loops](loops.md) · [Loop intervals](intervals.md) · [Validation](checks.txt)

## Findings

RAPTOR used **5.17% less elapsed time** overall than the preceding version, with a paired 95% interval of 2.57% to 8.80% less. The base, fresh and repeated video cases improved by 12.0%, 16.4% and 17.7%. Their median peak RSS fell by 13–16%, while CPU time rose and the executable grew from 21,000 to 29,040 bytes. The extra 18-distinct-frame test had medians of 85.02 ms for prior RAPTOR, 89.60 ms for prior C, 57.91 ms for current RAPTOR and 57.12 ms for current C. This separate clip has 20 launches per build.

The SQLite base case improved by 5.9% and fresh by 4.6%. Only the base SQLite interval excluded zero. Timing shifts for all six compression cases were inconclusive, including the 5.5% higher fresh Fast gzip median. All output digests matched the previous experiment.

Against updated C, RAPTOR had **7 lower medians in the primary test and 5 in the second**. Overall it took 0.93% less time in the first and 1.32% more in the second. No input established a repeatable lead for either language. Updated C gained 3.69% versus its previous build. Both builds use the new startup and SQLite code.

The isolated RAPTOR loops had lower medians than C in all six cases. Four cleared the two-half and interval checks. The [direct comparison with the prior compiler](isolate.md) was mixed. Members and Fast gzip improved by 26.3% and 10.9%, while the 3,840-byte video loop took 7.4% longer. The two compression cases share the same transform, so their different gains illustrate measurement variability. Switching only the video lookahead policy on the current C adapter saved 29.3–32.6% across the three clips. The whole-process video improvement comes primarily from scheduling.

## How the compiler uses independent work

The [x86-64 emitter](../../raptor/verified/kernel_elf.h) can now issue a checked graph across two or four banks of eight ZMM registers. It loads independent inputs together, issues each operation across banks and delays stores until all results are ready. This relies on full-width, nonoverlapping in-place spans. The null, length, divisibility and overlap guards are unchanged. The public map and general in-place entry points retain their existing code.

Short reductions need at most three arithmetic nodes besides the two input registers. That leaves one local register per bank for the absolute differences and two for the independent sums. The masked tail accumulates into one sum before the final horizontal reduction. Larger reduction graphs retain their prior two-vector loop. The [before and after loop experiment](isolate.md) links the actual 448-byte code regions from both RAPTOR builds on the same buffers.

### Cold video

The [compiler](../../raptor/verified/kernel.cpp) allows speculative frame processing for a pure checked map with independent grayscale inputs and per-plane digest outputs. [The adapter](../../raptor/verified/io/lookahead.h) takes a bounded snapshot of a small regular file and locates candidate PNGs. While the main thread loads FFmpeg and demuxes the file, spare workers decode private copies, apply the compiled map and compute the digests with OpenSSL. Identical ordered pairs can share a result after a byte comparison within this invocation.

The candidates have no authority over the output. The FFmpeg 7 ABI checks, selected PNG stream, packet flags, packet size, bytes, ordering and exact end of stream must agree. Any disagreement discards the work and reopens the same file descriptor for normal processing. The workers validate PNG chunks, CRCs, filters and lengths. An invalid container cannot produce a result merely by containing PNG data.

Only the first file in a process is eligible. The snapshot is capped at 8 MiB and 32 candidates, with at most 48 MiB of decoded buffers and 384 MiB of total unique decoded work. Compressed packet copies, temporary allocations and library memory are additional. Missing workers, unsupported formats and large files retain a conventional path. The dynamic loader now resolves FFmpeg at execution time. The shared libraries remain required.

### SQLite and gzip

The [pinned SQLite adapter](../../raptor/verified/io/sqlite_unix.c) uses SQLite's loaded schema for rowid partition eligibility and borrows already materialized integer and blob values until the next step. Conversion cases use the public column API. It keeps the pager, ordinary statements, read transactions, Unix inode checks and serial fallback. The private API depends on the pinned amalgamation and needs review when that version changes.

The gzip workloads receive the new register scheduling. The production match finders and output formats remain unchanged. The tested alternative with the fastest pilot times enlarged the two Fast gzip files by about 17% and 28%, so it was discarded.

## Method

These are five [native pipelines](../../programs/) on eleven inputs, including a longer video made by repeating six frames three times. They use real SQLite, FFmpeg and gzip libraries. They do not represent full application ports. All four variants ran on one shared AMD EPYC 9V74 host with affinity to logical CPUs 1, 3, 5 and 7. The two prior builds came from [445787f](https://github.com/DomTheDeveloper/raptor/tree/445787f086f9a1ee45383e337f273252a18cd870/native). Their ten executable hashes and the seven input hashes were checked against the [prior manifest](../stages/machine.json). Times were collected anew. Current C uses the same runtime objects, policies, hardware, inputs and thread limits, with its own [hand-tuned AVX-512 loop](../../labs/tuned.c) compiled by GCC 14.2.0 with `-O3 -march=native`.

The primary experiment uses 20 shuffled blocks of four rounds per input, balancing every variant across all launch positions. The second experiment runs only current RAPTOR and current C with a different order, again with 80 rounds per input. Each process reads input and writes stdout on tmpfs. Timing covers launch through exit. Output verification, compilation and storage durability are outside the timer. CPU time sums all threads. Peak RSS is measured by wait4. Executable sizes exclude shared libraries.

Every timed result must match a validated output digest. Validation uses independently calculated SQL groups, ordered frame hashes and decoded payload digests. All builds must agree byte for byte except that Fast gzip permits a different valid single-member encoding between generations. The two current builds must match exactly for every case.

Each experiment requires a lower median in both halves and a 95% interval for time saved above zero to credit a lead. The reverse rule applies to losses. Intervals use 5,000 paired resamples of complete blocks, without a multiple-comparison correction. Whole-suite comparisons give equal weight to each case and resample the same block IDs across cases. The stricter cross-run count credits only leads that pass independently in both experiments.

### Reproduction

Use a clean native/ directory and the [documented dependencies](../../README.md). Select four available CPUs. The scripts verify the baseline source manifests. Regenerated containers may have different metadata.

```sh
python3 baseline.py
taskset -c 1,3,5,7 bash check-adapters.sh
RAPTOR_BENCH_BLOCKS=20 taskset -c 1,3,5,7 bash speed.sh
taskset -c 1,3,5,7 python3 confirm.py
taskset -c 1,3,5,7 python3 uniquecheck.py
taskset -c 1,3,5,7 python3 isolate.py
```

Additional checks include full linking, alternate graphs, sparse and invalid SQL rows, WAL, guard pages, unsupported frames, selective worker failures and failed writes. ASan and UBSan cover the native adapter test builds with leak detection disabled. They do not instrument generated instructions, the prebuilt SQLite object or installed libraries.

Raw evidence includes the [machine manifest](machine.json), [primary launches](runs.csv), [confirmation launches](confirm.csv), [isolated loop batches](kernels.csv), [change isolation](isolate.csv), [distinct-frame control](unique.csv) and [summary](summary.json). Copy those CSV files to work/ in a disposable checkout to recompute the reports without benchmarking.

```sh
python3 speedreport.py
python3 -c 'import confirm, isolate, kernelrace; confirm.report(); isolate.report(); kernelrace.report()'
python3 loopstats.py
```
