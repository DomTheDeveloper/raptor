# Whole-pair gzip and direct token queues

[Eleven cases](results.md) · [Independent rerun](confirm.md) · [Repeatability](repeat.md) · [Validation](checks.txt) · [Isolated loops](loops.md) · [Loop intervals](intervals.md)

## Findings

RAPTOR had the lower end-to-end median in **7 of 11** cases in the four-build run and **9 of 11** in the independent rerun. No case established a repeatable lead for either implementation. The suite took 0.14% more time than updated C in the primary run and 2.53% less in the rerun. The 95% intervals for time saved were −2.49% to +2.95% and −2.99% to +6.09%.

Against the prior RAPTOR build, the suite took 0.13% more elapsed time (95% interval for savings of −2.80% to +3.25%). Only strict gzip changed executable hashes. Its base median rose from 46.34 to 49.86 ms and fresh fell from 38.89 to 37.85 ms. Both intervals included zero. Median CPU time rose from 61.04 to 61.79 ms and from 55.77 to 57.25 ms. Median peak RSS fell from 3,328 to 3,200 KiB on both inputs, with the executable unchanged at 57,576 bytes.

The six isolated RAPTOR loops all had lower medians than the C equivalents. Five cleared both the interval and half-run checks. The 3,840-byte video loop was inconclusive. The strict gzip loop saved 2.48 microseconds per 256 KiB pair on warm buffers. At 16 calls in the base input, that difference amounts to roughly 0.04 ms against a 49.86 ms process. This estimate illustrates the scale of the gap. It is not a profile of the whole program.

The separate 18-distinct-frame video test measured 73.60 ms for current RAPTOR and 73.41 ms for current C. Both binaries were unchanged from the previous version.

## What changed

The [native compiler](../../raptor/verified/kernel.cpp) selects the physical output layout for a checked two-plane transform. For level-one gzip with at least 65,536 bytes per plane, it now puts the first logical output in the first physical plane. It swaps the two results of the map when necessary. Input order and arithmetic stay intact even for asymmetric programs.

The [producer](../../raptor/verified/io/encode.h) reads both planes into one queue slot, invokes the checked transform, and updates CRC over the contiguous output. A private raw compressor can consume that span in one call. Smaller streams, other levels, serial execution and missing workers keep the ordinary deflate path. The rolling serial implementation can copy the second output into the consumed first plane. Parallel preparation needs two available CPUs and the token queue requires three.

The [parser](../../raptor/verified/io/tokenize.h) specializes the pinned zlib level-one search. Three five-bit shifts expel all bits of the previous 15-bit hash. The parser can therefore reconstruct each key directly from three bytes without threading hash state through prior matches. The window slide, four-probe search, tie order, short-match reinsertion and block limits follow the pinned configuration. A little-endian four-byte store writes each three-byte symbol. The next symbol replaces the extra byte and the final store stays in the reserved slack.

The [writer](../../raptor/verified/io/strict.c) builds the literal, length and distance frequencies while the parser works on the next block. Previously the parser maintained the tables and copied the token tape to a queue, then the writer copied the tape again. Now the producer always owns a reserved slot. The writer borrows its immutable bytes until the Huffman encoder finishes and it returns the slot. Stored blocks still need a copy of raw bytes when available. A single writer retains the ordered bitstream and drains outstanding slots on output errors.

The [updated C program](../../labs/manual.c) uses the same layout, queues and encoder, with [hand-written AVX-512 intrinsics](../../labs/tuned.c). Its old build retains the previous order. Optimizing the common runtime can improve both implementations. The isolated loops measure the part where the compiler and C generate different instructions.

## Experiment

Five native pipelines exercise actual SQLite, FFmpeg and compression libraries on eleven inputs. The supplied programs combine selected operations from these libraries. They cover a narrower workload than a full application port. The video set includes one six-frame clip repeated three times. All measurements used a shared AMD EPYC 9V74 host with affinity to CPUs 1, 3, 5 and 7. Manual C used GCC 14.2.0 with `-O3 -march=native`. The previous builds reproduce [6936a79](https://github.com/DomTheDeveloper/raptor/tree/6936a798d8afef959a738332ae8f612ba23f1e96/native). The seven fixture hashes, all ten baseline executable hashes and all output hashes match the [previous manifest](../overlap/machine.json). All timings were collected anew.

The primary test ran 20 shuffled blocks of four balanced rounds, placing every variant in each launch position once per block. The second test ran 20 independently ordered blocks of four paired rounds using the current builds alone. Timing includes process start, library loading, input, computation, stdout to tmpfs and exit. Compilation, output validation and durable storage are outside the timer. CPU time counts all threads. Peak RSS uses wait4. Executable sizes exclude shared libraries.

Every timed output must match the validated digest. Checks include independent SQL groups, ordered video hashes, decompressed payloads and member counts. [Raw parser tests](../../tokencheck.py) force queue entry on 178 streams against system zlib, including tiny feeds, final tails, incompressible blocks, equal-key probes and sliding-window cutoffs. ASan and UBSan cover the native adapter tests and the forced queue. LeakSanitizer was unavailable under tracing. The generated instructions, prebuilt SQLite object and system libraries are outside sanitizer coverage.

Each head-to-head lead requires a lower median in both halves and a 95% block bootstrap interval strictly favoring that build. The [cross-run check](../../repeatcheck.py) requires that result twice. Intervals use 5,000 paired resamples without a multiple-testing correction. The suite gives each input equal weight and resamples complete blocks across all cases. Small differences on unchanged binaries are useful controls for host variability.

## Additional controls

[Scale tests](../../scalecheck.py) use all six synthetic 4K grayscale frames from the fresh fixture padded to 47.5 MiB, plus a separate 8 MiB prefix of the SQLite database containing random blobs. The test treats both byte sequences as 256 KiB plane pairs. A NumPy reference computes the two ordered outputs and system zlib compresses them independently. Each of 192 launches must match the exact expected bytes by digest. Six balanced blocks give 24 launches per build and input. These descriptive medians are outside the eleven-case score.

| Gzip payload | Prior RAPTOR | Prior C | RAPTOR | Updated C |
|---|---:|---:|---:|---:|
| 47.5 MiB grayscale | 53.37 ms | 50.00 ms | 56.53 ms | 59.10 ms |
| 8 MiB database pages | 135.88 ms | 135.46 ms | 127.55 ms | 127.54 ms |

RAPTOR took 5.9% longer for the frames and 6.1% less time for the database pages than its prior build. For the latter, the current C and RAPTOR medians differ by just 0.01 ms.

### Separating layout and parser

The [factorial control](../../gzipcontrol.py) keeps the hand-tuned C arithmetic fixed and varies both the output order and compression adapter. It checks that the diagonal builds reproduce the primary C executables by digest. Each cell gives a median from 40 fresh launches in ten balanced blocks. The [640 observations](control.csv) include wall and CPU times. The new adapter combines the direct parser, queue changes and whole-pair input. Only the new ordered variant can also coalesce both output planes into one parser call.

| Payload | Old adapter, rolling | Old adapter, ordered | New adapter, rolling | New adapter, ordered |
|---|---:|---:|---:|---:|
| Base | 36.10 ms | 35.88 ms | 33.25 ms | 34.15 ms |
| Fresh | 24.42 ms | 25.42 ms | 23.34 ms | 24.22 ms |
| Grayscale | 56.23 ms | 57.00 ms | 51.02 ms | 55.15 ms |
| Database pages | 141.16 ms | 138.14 ms | 131.07 ms | 127.56 ms |

Holding layout fixed, the new adapter had lower elapsed medians on all four payloads under both layouts. Rolling order was fastest on three, while contiguous output won on database pages. The compiler chooses contiguous output for all four. That decision leaves room for improvement on compressible inputs. The control is descriptive, and it runs at a different time from the main experiment. Compare variants within one table. These rows do not count toward the head-to-head score.

[Direct loop comparison](isolate.md) extracts the two compilers' 448-byte code slots. For the symmetric gzip test only, the harness normalizes the prior result order outside the timer. The three lookahead rows are a separate control for the earlier video optimization. The [distinct-frame test](unique.csv) uses an 18-frame clip with distinct output hashes.

## Reproduction

From a clean native/ directory with the [documented dependencies](../../README.md), choose four available CPUs. Generated container metadata can vary across systems.

```sh
python3 baseline.py
taskset -c 1,3,5,7 bash check-adapters.sh
RAPTOR_BENCH_BLOCKS=20 taskset -c 1,3,5,7 bash speed.sh
taskset -c 1,3,5,7 python3 confirm.py
python3 repeatcheck.py
taskset -c 1,3,5,7 python3 uniquecheck.py
taskset -c 1,3,5,7 python3 isolate.py
taskset -c 1,3,5,7 python3 scalecheck.py
taskset -c 1,3,5,7 python3 gzipcontrol.py
```

Raw records include the [manifest](machine.json), [four builds](runs.csv), [two builds](confirm.csv), [loop batches](kernels.csv), [change isolation](isolate.csv), [scale hashes](scale.json), [scale runs](scale.csv) and [summary](summary.json). To regenerate the tables from archived observations, copy the CSV files and machine.json to work/ in a disposable checkout.

```sh
python3 speedreport.py
python3 repeatcheck.py
python3 -c 'import isolate, kernelrace, scalecheck; isolate.report(); kernelrace.report(); scalecheck.report()'
python3 -c 'import gzipcontrol; gzipcontrol.report()'
python3 loopstats.py
```
