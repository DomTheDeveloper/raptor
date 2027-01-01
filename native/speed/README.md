# Archived execution comparison at 239289f

[Results and costs](results.md) · [Raw repetitions](runs.csv) · [Input, output and executable hashes](machine.json) · [Full precision](summary.json) · [Test output](checks.txt)

These are RAPTOR pipeline programs using SQLite, FFmpeg, zlib and libdeflate. Each has a corresponding C implementation of the byte kernel built with GCC 14.2, -O3, -march=native and AVX-512. RAPTOR and C share the adapter and libraries for each generation. The measurements cover these pipelines only. They cannot establish a language-wide advantage or predict upstream command-line performance.

## Reproduce

Use [the archived source](https://github.com/DomTheDeveloper/raptor/tree/239289fc66c2b6b1225c11b8e58704a23dfb34b5/native) for this historical experiment. Current sources compare against that commit and write separate outputs. From native/ in a disposable checkout run `taskset -c 1,3,5,7 bash speed.sh`. See [build requirements](../README.md). Select an available four-CPU set on other hosts. Run `python3 speedreport.py` alone to recompute the tables from runs.csv. Keep Python assertions enabled.

The [parent patch](parent.patch) and [manifest](parent.sha256) restore the experimental compiler from [9dfda8a](https://github.com/DomTheDeveloper/raptor/commit/9dfda8ae4b765861ea11062fc5eedb4fd4155f81). The two historical source trees are independently checked before reuse. Build in a clean checkout to avoid stale object files.

## Workloads

| Program | Base | Fresh | Long |
|---|---|---|---|
| SQLite grouped reduction | 1,024 pairs of 16,384-byte blobs | 1,536 pairs of 16,385-byte blobs | |
| FFmpeg grayscale PNG in Matroska | Four 3840×2160 frames | Six 3840×2160 frames | Three copies of the six-frame clip, remuxed without re-encoding |
| Each gzip variant | 8 MiB decoded, 16 pairs | 12 MiB decoded, 24 pairs | |

The gzip rows have separate output contracts. Standard gzip keeps a single zlib stream. Fastgzip allows a different single-member encoding. Members emits one complete member per pair. The harness compares bytes within each contract and independently checks the decompressed payload and number of members. SQLite results and ordered video checksums are checked against NumPy calculations. Both main fixture sets were available during development.

## Method

The shared AMD EPYC 9V74 host ran Linux 6.18.64, GCC 14.2.0, Python 3.12.16 and FFmpeg 7.1.6. All four variants inherited the same affinity mask of logical CPUs 1, 3, 5 and 7. These CPUs were shared with other workloads. The page cache was warm. The probe starts a monotonic clock before posix_spawnp and stops it after wait4. It includes startup, reading, transformation, output to a file and exit. It excludes compilation, post-run output verification and storage durability. CPU time sums user and system time, including worker threads. Peak RSS comes from wait4. Executable size excludes shared libraries.

For each workload each version gets one untimed validation run, then five balanced blocks of four matched rounds. The harness randomizes workload order and variant assignment per block, rotates each variant through every run position and checks every timed output against the reference digest. No outliers are removed. Each row uses 20 samples per variant. The report gives percentage savings as 100 × (1 − current median / comparison median). Descriptive 95% percentile intervals resample matched rounds 5,000 times. Intervals spanning zero leave the direction unresolved. These intervals do not adjust for multiple comparisons or fully capture changes in host load.

The [pilot](pilot.csv) and its [hashes](pilot.json) cover a development build with a two-buffer handoff shared by both zlib paths. The reported build gives standard gzip a four-pair queue and keeps the fastgzip fallback serial. The series are separate. Compare variants within each pass because host contention varied substantially.

## Safety and resource limits

- The PNG fast path limits decoded scratch to 64 MiB, with additional memory for packets and library state. The demuxer transfers ownership of each writable packet. Workers write disjoint digest slots. A failed speculative decode drains the workers before retrying with libavcodec.
- Standard gzip has one writer and up to four buffered pairs totaling at most 2 MiB of queued data. Members uses up to four independent compressors and preserves input order. The optional whole-input decode validates consumed and produced lengths with caps of 8 MiB compressed and 16 MiB decoded. Discard any partial output on a nonzero exit.
- The worker checks cover thread caps 1 through 4, invalid settings, serial fallback, repeated slot use, delayed corruption, incomplete input and output failure. The C adapter checks use ASan and UBSan, with leak detection off. External libraries and emitted machine code are outside sanitizer instrumentation.
