# Adaptive gzip scheduling and packed Huffman writes

[All eleven inputs](results.md) · [Independent rerun](confirm.md) · [Repeatability](repeat.md) · [Gzip controls](gzip.md) · [Validation](checks.txt) · [Isolated loops](intervals.md)

## Results

Strict gzip took **15.6% less elapsed time on base** (49.03 to 41.37 ms) and **12.5% less on fresh** (36.66 to 32.09 ms). The respective primary 95% intervals for savings were +1.2% to +22.3% and +0.5% to +19.4%. Median CPU time fell from 67.24 to 58.09 ms and 59.08 to 53.12 ms. Median peak RSS remained 3,200 KiB and the executable remained 57,576 bytes.

The full suite used 3.91% less elapsed time than prior RAPTOR (95% interval +1.43% to +6.04%). Nine cases used byte-identical executables. To illustrate their impact, setting all nine unchanged ratios to one gives an estimated suite saving of 2.72% from the two gzip medians alone.

**Neither build established a repeatable end-to-end lead.** Updated C had the lower median on seven inputs in the primary run and six in the rerun. RAPTOR took 0.24% more time overall in the first run and 1.02% less in the second. On base gzip the lead switched from C to RAPTOR, and only the second result cleared its interval and half-run checks. Both builds use the new bit writer.

All six isolated byte-loop medians favored RAPTOR, with four passing the interval and half-run checks. The isolated measurement excludes compression. On the additional video with 18 distinct frames, current RAPTOR took 83.93 ms and C took 84.65 ms. The video binaries were unchanged.

The [larger gzip tests](gzip.md) measured 65.80 to 57.61 ms for 47.5 MiB of grayscale data and 133.77 to 130.07 ms for 8 MiB of database pages. Both wall-time intervals include zero. Updated C measured 58.28 and 137.18 ms. Treat those median leads as exploratory.

In the separate 640-launch C control, packed writes alone reduced median CPU time on every payload. Adaptive scheduling alone produced mixed results. Combined, the changes reduced median CPU time by 11.9% and 9.6% on base and fresh. Only the database page control cleared the 95% wall-time interval check. The gzip report uses an independent bootstrap seed, so its interval endpoints differ slightly from the primary report.

## Compiler decision

The [compiler](../../raptor/verified/kernel.cpp) checks the two result programs for a level-one gzip map with at least 65,536 bytes per plane. To set the symmetry flag, each result must agree for (x, y) and (y, x) over the whole byte domain. It visits only one representative per unordered pair. A failure in either result rules out swapping. The check runs at compile time.

The [producer](../../raptor/verified/io/encode.h) observes the number of compressed input bytes consumed for each pair. With a token queue and a symmetric map, it chooses rolling order when that number is below one quarter of the two-plane payload. Otherwise it keeps contiguous output. The cutoff is a heuristic. Crossing a gzip member boundary can reset the counter and affect the decision. Either order is valid. Input sizes, CRC verification and output lengths are checked independently.

For rolling order, the producer passes the buffers to the same checked map in reverse order and saves the layout in that queue slot. The CRC and compressor follow the logical output order. Each record can switch layouts independently. The [serial fallback](../../raptor/verified/io/gz.c) uses the same symmetry proof to retain the second output in the first plane without copying back each tile.

## Bit writer

The [64-bit writer](../../raptor/verified/io/pack_bits.h) combines each literal or length-distance pair with its extra bits and up to seven carry bits. The maximum is 55 bits, so it can store one little-endian word, advance by complete bytes and overwrite the unused suffix on the next store. A match of length 258 has no extra length bits. Its table entry has a placeholder base and receives separate handling.

Only the separate token array with 16,383 symbols and a fresh 64 KiB pending buffer is eligible. Fixed encoding uses at most 31 bits per symbol. The block selector uses dynamic coding only if its rounded length beats fixed coding. This leaves over 2 KiB of slack even for the maximum fixed block including carry and header bits. Tree construction, stored blocks and final padding stay with the [pinned zlib code](../../upstream/zlib/README.md). Overlaid symbol buffers retain the ordinary writer.

## Checks and limits

- The [mixed-stream test](../../layoutcheck.py) checks the compiler flag, two output orders, each combination of symmetric and asymmetric results, odd plane widths and four worker limits. Each of the 32 executions must match a NumPy and system zlib reference byte for byte.
- The [writer comparison](../../labs/packcheck.c) compares every length-distance combination and all 256 literals with the original fixed writer. It also exercises maximum-cost and empty blocks at all 17 initial bit counts. These synthetic token sequences test encoding directly. The [178 stream tests](../../tokencheck.py) cover the complete queue, including dynamic coding, short feeds and dictionary rollover.
- Additional checks cover serial fallback, rejected programs, failed writes, damaged data, SQLite WAL, video packet order and 630,910 pairs across 260 guarded lengths. AddressSanitizer and UndefinedBehaviorSanitizer cover native adapter tests and both writer tests. Leak checks are disabled. Generated instructions, installed libraries and the prebuilt SQLite object are outside sanitizer coverage.

## Timing

The [prior commit](https://github.com/DomTheDeveloper/raptor/tree/a294df2205ded56ac5c64b3d4bf33fdf871e46b4/native) supplied ten baseline executables. All of their SHA-256 hashes, the seven fixture hashes and all output hashes agree with the [previous manifest](../tokens/machine.json). We timed the old and new programs together on a shared AMD EPYC 9V74, pinned to logical CPUs 1, 3, 5 and 7. The manual C control uses GCC 14.2.0 with `-O3 -march=native`, [AVX-512 intrinsics](../../labs/tuned.c) and the same adapter improvements as RAPTOR. The five programs exercise selected SQLite, FFmpeg and compression pipelines. The numbers apply to these operations and inputs.

The primary measurement uses 20 shuffled blocks of four rounds per input. Each build appears once per launch position in each block. A separate 20-block experiment compares the two current builds in balanced ABBA or BAAB order. Every process reads the specified input and writes stdout to tmpfs. The clock runs from launch through exit. Output verification, compilation and disk durability are outside the timer. CPU time sums all threads. The executable size excludes shared libraries. An earlier candidate run stopped when a size check found a 4 KiB increase in Fast gzip. The published measurements start over after removal of that unused path.

The primary and confirmation tests each require a lower median in both halves and a 95% interval strictly favoring the same build. The [repeatability report](repeat.md) credits a lead only when both tests agree. Intervals resample 5,000 sets of whole blocks without multiplicity correction. Every input has equal weight in the suite geometric mean. Changes on identical binaries show the timing variability of this host.

The separate [scale experiment](../../scalecheck.py) runs the strict gzip pipeline on 47.5 MiB of padded synthetic grayscale frame data and 8 MiB of database pages containing random blobs. Each of four builds runs 24 times per case. The [factorial control](../../gzipcontrol.py) uses 40 rounds per input to separate layout scheduling from the bit writer. It verifies the two endpoint C binaries against the main experiment. Neither experiment enters the 11-case score.

## Reproduction

Start in a clean native/ directory with the [documented dependencies](../../README.md) and choose four available CPUs. Generated container metadata can vary.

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
python3 gzipreport.py
```

Evidence includes the [manifest](machine.json), [primary observations](runs.csv), [rerun](confirm.csv), [isolated loops](kernels.csv), [prior loops and video controls](isolate.csv), [18 distinct frames](unique.csv), [scale hashes](scale.json), [scale timings](scale.csv), [factorial timings](control.csv) and [summary](summary.json). To regenerate reports from the archive, copy the CSV files and machine.json to work/ in a disposable checkout.

```sh
python3 speedreport.py
python3 repeatcheck.py
python3 gzipreport.py
python3 -c 'import isolate, kernelrace, scalecheck, gzipcontrol; isolate.report(); kernelrace.report(); scalecheck.report(); gzipcontrol.report()'
python3 loopstats.py
```
