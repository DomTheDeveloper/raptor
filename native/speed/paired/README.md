# RAPTOR versus hand-written AVX-512 C

[Process times and resource use](results.md) · [Isolated byte loops](loops.md) · [Raw process observations](runs.csv) · [Raw loop observations](kernels.csv) · [Checks](checks.txt) · [Hashes and output sizes](machine.json)

The comparison uses the native programs and manual C kernels at [0863f46](https://github.com/DomTheDeveloper/raptor/tree/0863f46e444a7b331b6db2da5fcb440007b499cc/native) and [239289f](https://github.com/DomTheDeveloper/raptor/tree/239289fc66c2b6b1225c11b8e58704a23dfb34b5/native). All four variants were built and measured together. The two generations of SQLite executables have identical hashes within each language, providing a check on timing noise.

## What the timing differences mean

The overall execution times were close. RAPTOR had seven lower medians, while C won more individual rounds. All eleven per-input confidence intervals for the RAPTOR versus C difference included zero. The ratios of the two half-sample medians can disagree with the pooled ratio because medians do not combine linearly.

Compared with the previous RAPTOR build, all nine video and compression cases had shorter median elapsed times with intervals above zero for the savings. The largest decrease was 35.3% on 12 MiB Fast gzip. It used 53.60 ms of CPU time across threads, up from 42.80 ms. Its C counterpart benefited from the same change. SQLite showed no clear change.

## End-to-end experiment

The comparison covers eleven inputs across five [RAPTOR programs](../../programs/). Each consumes a real database, Matroska video or gzip archive. It tests the specific pipelines below. It does not compare the full upstream command-line applications or establish a language-wide speed advantage.

| Input | Base | Fresh | Long |
|---|---|---|---|
| SQLite grouped reduction | 1,024 blob pairs of 16,384 bytes per plane | 1,536 pairs of 16,385 bytes per plane | |
| Grayscale PNG via FFmpeg Matroska | Four 3840×2160 frames | Six 3840×2160 frames | Three copies of the six-frame input remuxed without re-encoding |
| Each gzip variant | 8 MiB decoded, 16 pairs | 12 MiB decoded, 24 pairs | |

The C implementation uses [manual bindings](../../labs/manual.c) and [hand-written AVX-512 operations](../../labs/tuned.c), compiled by GCC 14.2.0 with -O3 and -march=native. RAPTOR compiles the checked byte transform directly into an executable image. Both languages use the same runtime objects and libraries within each generation. Improvements to the common input, scheduling or compression code can benefit both. The previous comparison used a separate run on a shared host. Its absolute timings cannot be combined with these measurements.

The host was a shared AMD EPYC 9V74 Linux 6.18.64 VM with GNU ld 2.44, FFmpeg 7.1.6 and Python 3.12.16. Every process inherited the same logical CPU set of 1, 3, 5 and 7. The files were on tmpfs. Each case and variant had one untimed validation launch. Elapsed time starts immediately before posix_spawnp and ends when wait4 returns. It includes process startup, input, computation, writing stdout to a regular file and process exit. It excludes compilation, output verification and storage durability. Peak RSS and CPU time come from wait4. Executable sizes exclude installed libraries.

Ten blocks each contain four matched rounds with all variants. Workload order and variant assignment are shuffled per block. Each variant runs once in each position per block. All 1,760 successful timed observations are included. The percentages compare medians. The 95% intervals resample ten complete blocks with replacement 5,000 times, retaining pairings. They are descriptive intervals for individual cases, without adjustment for the eleven comparisons. An interval containing zero leaves the direction uncertain. The two half ratios provide an additional check on whether a lead persists. There is no guarantee that future host loads or inputs produce the same ordering.

Every launch must return success and match its verified output digest. SQL rows, ordered frame hashes and decoded gzip payloads are checked against independently computed fixtures. Standard gzip and members require identical bytes across all four variants. Fast gzip permits one alternate single-member encoding. Each generation must agree byte for byte between C and RAPTOR and decode to the same expected payload. The new Fast gzip output was 5,435 bytes larger on base and 188 bytes larger on fresh.

## Loop experiment

[The loop harness](../../kernelrace.py) links the position-independent image slot from the timed RAPTOR executable and the corresponding optimized C function into one process. It pins that process to the first CPU in the set. It compares one call before timing and checks the return sums and both buffers after each timed pair. Two warm-ups precede 40 matched rounds with alternating order. Each timed batch processes about 32 MiB per input plane using repeated calls on the same two buffers. Input generation, setup and result comparison are outside the timed region. Video row offsets vary. The measurements show hot-loop throughput under these conditions. The members and Fast gzip tests have identical generated loop bytes at the same length. Their separate timings illustrate how the host affects even identical machine code. They exclude the storage, codec and scheduling costs that dominate many application runs.

## Replay

From a clean native/ directory with the [documented dependencies](../../README.md), run the following commands. Select four available logical CPUs on a different host. Outputs land in work/ so the published observations remain intact.

```sh
python3 baseline.py
taskset -c 1,3,5,7 bash check-adapters.sh
RAPTOR_BENCH_BLOCKS=10 taskset -c 1,3,5,7 bash speed.sh
```

To regenerate just the tables from archived measurements, copy runs.csv and kernels.csv into work/ in a disposable checkout. Run `python3 speedreport.py` and `python3 -c 'import kernelrace; kernelrace.report()'`. The portable compression tests use a scalar test kernel. ASan and UBSan cover the C adapter checks with leak detection disabled. External libraries and generated machine code are outside the sanitizer instrumentation.
