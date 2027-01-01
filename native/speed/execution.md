# Native execution changes after 239289f

The [full paired rerun against hand-written C](paired/results.md) supersedes the development timings below. See [the measurement method](paired/README.md) for scope and reproducibility.

## What changed

- The grayscale PNG decoder asks Linux for transparent huge pages on the aligned interior of large decode buffers. The scratch budget for full decoded planes is now 48 MiB. That permits three simultaneous pairs of 3840×2160 PNG frames. The RSS of the whole process includes packets, library state and other allocations.
- Standard gzip moves the checksum calculation to the producer, leaving the ordered writer to run raw deflate. It keeps the zlib-compatible Linux envelope, original tile boundaries and single output stream. Both I/O buffers grow from 8 KiB to 64 KiB.
- Fast gzip can split verified inputs of at least 2 MiB into independent level-one deflate segments. Each nonfinal worker asks zlib for block boundaries, clears the end flag and inserts an empty stored block. The last worker takes a larger share because it skips this pass. The result contains a single gzip member with one combined CRC. This mode allows different encodings of the same bytes. Per-segment history resets may increase archive size.
- For bounded whole-input decodes, the members adapter distributes pairs with a shared counter. Each pair owns its output slot. Ordered publication starts after all workers finish. The extra output allocation has a 20 MiB cap. The streaming fallback retains the original per-lane buffers.
- SQLite and the emitted AVX-512 byte kernel are unchanged. The same runtime improvements are available to the paired manual C kernels. An improvement over the previous runtime alone cannot establish a lead over C.

## Development measurements

These medians are from short runs on the original shared AMD EPYC 9V74 host with affinity 1, 3, 5 and 7. Each row compares ten launches of each RAPTOR version with stdout sent to /dev/null. Output checks ran separately. The three video rows used a separate pilot from the compression rows. Host contention changed between passes. The original workspace went offline before a complete paired comparison could run. These numbers are provisional, with no C ranking or inference of repeatability. The [older 880 observations](runs.csv) belong to a different experiment.

| Input | 239289f ms | Pilot ms | Time saved |
|---|---:|---:|---:|
| 4K PNG, four frames | 93.94 | 76.11 | 19.0% |
| 4K PNG, six frames | 129.01 | 97.46 | 24.5% |
| 4K PNG, eighteen frames | 133.19 | 125.61 | 5.7% |
| Standard gzip, 8 MiB | 70.35 | 70.22 | 0.2% |
| Standard gzip, 12 MiB | 62.50 | 59.81 | 4.3% |
| Fast gzip, 8 MiB | 43.75 | 39.88 | 8.8% |
| Fast gzip, 12 MiB | 46.23 | 41.04 | 11.2% |
| Members, 8 MiB | 34.84 | 29.16 | 16.3% |
| Members, 12 MiB | 36.46 | 31.88 | 12.6% |

The Fast gzip path traded more CPU time for lower elapsed time. On the 8 MiB case, median CPU time increased from 43.65 to 60.27 ms. On the 12 MiB case it increased from 45.86 to 59.88 ms.

## Verification and replay

From native/, run `python3 baseline.py` and `bash check-adapters.sh` for the portable compression checks. They exercise the production C adapters with a scalar test kernel, including irregular pair counts, mixed compressibility, the block limit and the streaming fallback. The portable checks do not time RAPTOR or validate its machine code.

For the full comparison follow the [native build requirements](../README.md) and run `bash speed.sh` with the same four-CPU affinity for all variants. Each of eleven inputs has four variants and twenty timed launches per variant by default. Use RAPTOR_BENCH_BLOCKS=10 for the published forty-round comparison. Each warm-up checks independent expected results. Standard gzip, members, SQL and video require byte agreement across both generations. Fast gzip must have exactly one member, match the reference payload and produce identical compressed bytes between C and RAPTOR within each generation. Every timed run must match its warm-up digest. Output sizes, binary hashes and input hashes are in work/machine.json. The raw observations go to work/runs.csv.
