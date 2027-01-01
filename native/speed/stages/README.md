# End-to-end timing with shared runtime improvements

[Results and resource costs](results.md) · [Process launches](runs.csv) · [Machine code](loops.md) · [Loop intervals](intervals.md) · [Loop batches](kernels.csv) · [Checks](checks.txt) · [Executable and input hashes](machine.json) · [Distinct-frame control](unique.csv)

Five [RAPTOR programs](../../programs/) process eleven inputs. These are native application pipelines using SQLite, FFmpeg and gzip libraries. They do not measure complete rewrites of the upstream CLIs. Each comparison starts a new process, reads a file, writes the result to a file on tmpfs and exits. The timer excludes compiler time, durability and subsequent verification.

## Findings

Across 3,520 launches, current RAPTOR used **6.06% less time than prior RAPTOR** on the geometric mean of case medians. The paired 95% interval was 2.31% to 8.39%. Nine medians improved. Strict gzip improved by 18.3% and 18.5% and fresh Fast gzip improved by 14.8%. The base and repeated long video medians rose 2.1% and 5.5%, with both intervals including zero. On the extra 18-distinct-frame control, the medians were 84.09 ms for prior RAPTOR, 85.38 ms for prior C, 90.68 ms for RAPTOR and 98.20 ms for C.

The updated C build improved by 5.49% overall. Against it RAPTOR used 0.39% less time, with a 95% interval from 2.17% more to 3.89% less. The direction reversed between halves. RAPTOR had five lower medians and C had six. Only SQLite base cleared the per-case repeatability test in the four-build run. The isolated loops also split five medians to one, with all six intervals including zero.

The [second run](confirm.md) added [1,760 launches](confirm.csv) with a different order and only the two current builds. RAPTOR had seven lower medians to C’s four. Its overall time saving was 0.83% with a 95% interval from 0.85% more to 2.95% less. **No case cleared the repeatability rule in both experiments.** SQLite base moved from a 12.8% lead to a 0.88% deficit. The data support a speedup over the prior compiler and runtime, while the comparison with equally updated C remains unresolved.

There are costs to these changes. For strict gzip the executable grew from 53,480 to 57,576 bytes and median peak RSS rose by 256 KiB on both inputs. Fast gzip grew from 33,136 to 45,440 bytes. Its fresh input used 832 KiB more peak RSS. The gzip member binary grew by 4,096 bytes. All timed gzip outputs, including Fast gzip, were identical across the four builds on their respective inputs.

## What changed

- **SQLite.** The [x86-64 code generator](../../raptor/verified/kernel_elf.h) schedules two independent vector sums. Short graphs fit four vectors per iteration in the existing 448-byte code slot. Even a full 262,144-byte input contributes at most 66,846,720, so regrouping these nonnegative contributions is exact. The compiler retains bounds checks and the masked tail. The SQLite pager, transactions and partitioning are unchanged. The [manual C kernel](../../labs/tuned.c) now uses the absolute-difference shortcut from the previous round and requests four-way unrolling. This lets C use the same arithmetic as RAPTOR.
- **Video.** The [compiler](../../raptor/verified/kernel.cpp) enables independent plane processing for large frame pairs. The [PNG adapter](../../raptor/verified/io/png.h) uses spare workers on short clips. It decodes the two inputs separately, synchronizes before the transform, then computes the two output digests with separate OpenSSL contexts. Longer clips switch back to the pair schedule. FFmpeg still opens and demuxes each clip. The long input repeats six frames three times. A separate control uses eighteen distinct output frames.
- **Strict gzip.** For eligible level-one pipelines, the [matcher](../../raptor/verified/io/strict_match.h) loads the eight-byte prefix once across candidate probes and skips a redundant comparison. With at least three lanes, [the encoder](../../raptor/verified/io/strict.c) queues completed blocks with their frequencies, tokens and optional stored bytes. One writer owns the Huffman and bitstream state. This costs three bounded queue slots plus another encoder. All other levels keep their existing path.
- **Fast gzip.** The compiler allows [segment workers](../../raptor/verified/io/segments.h) to start before a bounded member finishes inflating. The [decoder](../../raptor/verified/io/early.h) calculates the original CRC before handing over a range. Only complete ranges at least 32 KiB behind the decoder can change. A failed decode cancels the batch and releases waiters. Output requires validated length, checksum and successful compression.
- **Gzip members.** Workers can [drain a completed prefix](../../raptor/verified/io/members.c) as soon as the source trailer validates. The writer serializes publication in input order. A failure after output starts cannot trigger a second attempt.

Both current builds use identical runtime objects and the same thread limits. The updated C reference uses GCC with `-O3 -march=native` and hand-written AVX-512 operations. The compiler supplies the RAPTOR loop and schedule. The [C binding](../../labs/manual.c) specifies its schedule manually. Shared runtime gains benefit both languages.

## Measurement

The four builds ran together on a shared Linux AMD EPYC 9V74 host, pinned to logical CPUs 1, 3, 5 and 7 with GCC 14.2.0 and FFmpeg 7.1.6. The prior RAPTOR and C builds are from [1a0233c](https://github.com/DomTheDeveloper/raptor/tree/1a0233cb4803628bfc42ed238efa3b80388ef8c5/native). All ten prior executable hashes and all seven input hashes match the [previous manifest](../lowering/machine.json). Earlier elapsed times are excluded. CPU time sums all threads. Peak RSS comes from wait4 and executable sizes exclude shared libraries.

Each build and input combination has one untimed validation followed by 80 timed runs. Twenty shuffled blocks contain four rounds per input, balanced over all four launch positions. Every timed output must match its validated hash. The checks use independent grouped rows, ordered frame digests and decoded payload digests. All builds must match byte for byte except Fast gzip, which permits another single-member encoding between generations. Current RAPTOR and C must agree exactly in every case.

A repeatable lead requires a lower median in both 40-round halves and a paired 95% bootstrap interval for time saved strictly above zero. The reverse rule applies to losses. The [report](../../speedreport.py) resamples full blocks 5,000 times. The eleven individual intervals have no multiple-comparison adjustment. For the whole-suite estimate each case has equal weight and each resampled block contains all cases. The [isolated test](../../kernelrace.py) measures 40 matched batches per loop on CPU 1 using the same buffer addresses. Its measurements exclude startup, reading, codecs and output.

## Reproduction

From a clean native/ directory with the [documented dependencies](../../README.md), choose four available logical CPUs. The source reconstruction uses verified manifests. Regenerated containers may have different metadata.

```sh
python3 baseline.py
taskset -c 1,3,5,7 bash check-adapters.sh
RAPTOR_BENCH_BLOCKS=20 taskset -c 1,3,5,7 bash speed.sh
taskset -c 1,3,5,7 python3 uniquecheck.py
taskset -c 1,3,5,7 python3 confirm.py
```

To regenerate just the archived tables, copy runs.csv and kernels.csv into work/ in a disposable checkout. Run `python3 speedreport.py`, `python3 -c 'import kernelrace; kernelrace.report()'` and `python3 loopstats.py`. For the separate confirmation table, also copy confirm.csv and run `python3 -c 'import confirm; confirm.report()'`. Additional validation included the public-kernel regression suite, full linking, selective worker launch failures and guard pages. ASan and UBSan exercised the native adapter test builds with leak detection disabled. The sanitizers do not instrument the emitted instructions, prebuilt SQLite object or external shared libraries.
