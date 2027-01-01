# Native pipelines against hand-tuned C

[Process comparisons](results.md) · [Isolated loops](loops.md) · [Run data](runs.csv) · [Loop data](kernels.csv) · [Inputs, programs and output sizes](machine.json) · [Checks](checks.txt) · [Distinct frames](unique.csv)

This run compares [479e811](https://github.com/DomTheDeveloper/raptor/tree/479e8117d10e06f332cb66b48e5f676504583515/native) with the current native compiler. The original ten binary hashes and all seven input hashes match the prior [paired experiment](../paired/machine.json). All four variants were timed again in the same run. The eleven inputs exercise five [programs](../../programs/) using SQLite, FFmpeg and gzip libraries. They do not measure entire upstream applications or general language performance.

## Results

Median elapsed times fell by 7.7% on a geometric-mean basis against prior RAPTOR. Both SQLite scans and the repeated video had clear gains. The two SQLite runs used roughly 12 MiB peak RSS each, up from 5.5 MiB. The three gains also held against frozen C. Across all eleven, current RAPTOR took 8.0% less time than frozen C and 1.0% more than C with the same scheduling policies. Current RAPTOR had six lower medians against current C. No difference against current C met the repeatability threshold. The previous seven-to-four median split changed to six-to-five even for the untouched binaries on this rerun.

The separate 18-frame [distinct video check](../../uniquecheck.py) had 18 unique output digests verified against an independent computation. Across 20 runs per build, prior RAPTOR took 108.95 ms, prior C 105.16 ms, current RAPTOR 104.53 ms and current C 106.43 ms. The two halves disagreed about the lead against current C. The 38.9% decrease on the repeated clip should not be extrapolated to unique video.

## What changed

The compiler first validates a two-plane byte transform, checks the ordinary RAPTOR source and determines which outputs the sink observes. It emits the loop directly and selects scheduling policies in read-only image data. The public kernel entry points remain general. Rebuild old images for format RIMAGE03.

| Case | Compiler decision | Runtime work and limits |
|---|---|---|
| All in-place transforms | Prove divisibility from both the plane width and tile size | Emit four 64-byte AVX-512 operations per loop iteration when the step is 256. Smaller steps and masked tails remain available. The entry checks length, overlap and divisibility. |
| SQLite | Two-vector reduction with a masked remainder. Partition only a checked nonnegative reduction with at most 4,096 groups. | For databases of at least 16 MiB, split an ordinary rowid table into disjoint ranges. Hold a read transaction on a rollback-journal database and require the same locked Unix inode on each reader. Merge thread-local counts and sums with overflow checks. Unsupported cases and failed speculation use a serial scan. Extra readers cost CPU time and memory. |
| FFmpeg | Allow reuse for the pure ordered frame-pair transform ending at the frame digest | Each worker keeps one validated pair of PNG key packets and two digests within one file. Each packet is capped at 512 KiB for reuse. Compare every compressed byte and both lengths before a hit. A change in either packet requires fresh work. The 18-frame long case repeats the six-frame input three times. |
| Fast gzip | Allow independent contiguous jobs only for the single-member sink that permits alternate encodings | Schedule roughly 1 MiB per job at level 1 on eligible blocks. Each lane reuses its compressor. Validate deflate block boundaries before publishing. Output grew by 7,277 bytes on base and 246 bytes on fresh. |
| Gzip members | Enable early publication when plane placement permits disjoint in-place batches | Workers publish lengths after compression. One writer drains the contiguous ready prefix while other workers continue. A final ordered drain checks completion. The ordinary single-stream gzip sink keeps its ordered zlib writer. |

The hand-tuned C comparison uses [manual bindings](../../labs/manual.c) and [AVX-512 intrinsics](../../labs/tuned.c) compiled by GCC with `-O3 -march=native`. Within each generation both programs share adapter objects, worker limits and libraries. Comparing with prior C measures progress against the frozen target. Comparing with current C gives C all the new scheduling policies too. The latter is the primary comparison. The [loop harness](../../kernelrace.py) separately extracts the generated code from the executable, links it alongside C and checks equal results on the same warm buffers over 40 matched rounds per length.

## Method

A shared AMD EPYC 9V74 Linux 6.18.64 VM ran the programs with affinity to logical CPUs 1, 3, 5 and 7, using GCC 14.2.0 and FFmpeg 7.1.6. The files were on tmpfs. Elapsed time covers process launch through exit including library startup, input and writing stdout. Compilation, output verification and durable storage are outside the timer. CPU time sums all threads. Executable sizes exclude installed dependencies. Peak RSS comes from wait4.

Each input and variant had an untimed validation run. All 3,520 timed runs are included. Each of 20 shuffled blocks has four rounds in balanced order. Each variant runs once at each position in each block. Every launch must finish successfully and match the validated output hash. Independent oracles check SQL rows, frame digests and gzip payloads. Strict gzip and members require identical bytes across generations. Fast gzip permits different compressed bytes between generations but must match C exactly within a generation, contain a single member and produce the expected bytes after decompression.

A repeatable lead requires lower median elapsed time in **both** disjoint groups of 40 rounds and a 95% interval for median time saved that excludes zero in the same direction. Intervals resample complete blocks 5,000 times with replacement. They describe individual inputs without a multiple-comparison correction. Unresolved cases can include small real differences. Additional runs on other hosts may change the ordering.

## Reproduce

From a clean native directory with the [build dependencies](../../README.md), choose four available CPUs. The first command reconstructs prior source trees from patches and verifies their manifests. Generated files stay in work/. Container metadata such as Matroska identifiers can change on regeneration.

```sh
python3 baseline.py
taskset -c 1,3,5,7 bash check-adapters.sh
RAPTOR_BENCH_BLOCKS=20 taskset -c 1,3,5,7 bash speed.sh
taskset -c 1,3,5,7 python3 uniquecheck.py
```

To recompute the reports from the archived observations, copy runs.csv and kernels.csv into work/ in a disposable checkout and run `python3 speedreport.py` and `python3 -c 'import kernelrace; kernelrace.report()'`. The full checks also included the earlier compiler regression suite and cross-generation comparisons. Sanitizers cover the C adapter code with leak detection disabled. They do not instrument external libraries or the generated instructions.
