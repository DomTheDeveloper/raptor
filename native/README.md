# RAPTOR runtime triangle

This directory contains the experimental Linux x86-64 compiler, runtime adapters and a comparison against hand-written AVX-512 C. Start the example below at the repository root, then stay in native/ for the other commands. The repository’s main CLI and its tests remain independent.

## Execution speed

For an ahead-of-time build, set `RAPTOR_SPECIALIZE=1` on a single compiler invocation. This option works on the checked `--pipeline` path. It requires the matching driver sources, GCC and libraries from the native build. Run these commands from the prepared native directory.

```sh
RAPTOR_SPECIALIZE=1 raptor/raptorc programs/gzip.rap --pipeline bin/gzip-specialized
bin/gzip-specialized work/input.gz > work/specialized.gz
```

This mode compiles the checked vector operations into the driver at the library boundary. It takes longer to build. Omit the variable for the fast prepared-image path. See the [gzip encoder changes](speed/encoder/README.md) and [latest timings](speed/encoder/results.md) for the comparison against updated hand-tuned C. The [repeatability test](speed/encoder/repeat.md) requires both experiments to agree. The [decoder and matcher changes](speed/wide/README.md) and [specialization study](speed/specialized/README.md) cover earlier revisions.

For Fast gzip, the specialized driver can write completed segments after validating the input while other segments are still encoding. For independent members, the shared library remains the default. Set `RAPTOR_MEMBER_ENCODER=1` alongside `RAPTOR_SPECIALIZE=1` at compile time to test the private level-one encoder on planes from 65,536 through 262,144 bytes. The [encoder trial](speed/encoder/trial/README.md) increased executable size without a clear runtime gain.

Earlier measurements include the [3,520-run C comparison](speed/adaptive/results.md), [isolated byte loops](speed/adaptive/loops.md) and [method](speed/adaptive/README.md). The [previous execution comparison](speed/tokens/results.md), [startup comparison](speed/overlap/results.md), [earlier execution comparison](speed/stages/results.md), [previous compiler comparison](speed/lowering/results.md), [earlier scheduling comparison](speed/policies/results.md), [previous paired results](speed/paired/results.md) and [880-run comparison](speed/results.md) remain available. From a clean native/ checkout, run `RAPTOR_BENCH_BLOCKS=20 taskset -c 1,3,5,7 bash speed.sh` on a compatible host. Choose four available logical CPUs. The script compares the two specialized builds against 446f72c, writes new tables to work/results.md and leaves the archived speed/ data intact. The C comparison uses the same worker limits, adapters and libraries as RAPTOR.

The compiled pipelines choose concurrency from CPU affinity, up to four lanes. Set `RAPTOR_THREADS=1` to disable workers or use 2 through 4 to lower the cap. Invalid values select one lane. Small inputs and thread creation failures have serial paths. Independent gzip members and PNG frame pairs can run concurrently. Short video inputs can also split decoding and digest computation by plane. Standard gzip keeps one ordered writer. For large level-one streams, the compiler checks whether both outputs are symmetric in the two inputs. Eligible programs can switch physical buffer order at pair boundaries while preserving the requested output order. With three or more workers available, the parser writes tokens directly into a queue and the writer builds Huffman tables while the next block is being parsed. Eligible level-one Fast gzip inputs can use independent compression segments inside a single gzip member. The decoder can release complete pairs behind the history window before Fast gzip segment encoding or gzip member encoding. The early path validates the input trailer before publishing anything. The compiler places member outputs directly in compression order. Set `RAPTOR_STREAM=1` to skip speculative whole-input decoding for members. `RAPTOR_SMALL=1` disables all parallel paths and speculative whole-input decoding.

For eligible cold video inputs, the compiler permits tentative grayscale processing while the runtime loads FFmpeg. The FFmpeg 7 shared libraries are required at execution time. FFmpeg must confirm the selected stream and exact packet bytes before publication. Any mismatch discards the speculative results. The ordinary path handles unsupported inputs.

Run `taskset -c 1,3,5,7 python3 confirm.py` after the full comparison to repeat the two current builds alone. Run `python3 repeatcheck.py` after the 20-block primary and confirmation runs to check for leads in both. Run `taskset -c 1,3,5,7 python3 isolate.py` for direct prior/current RAPTOR loop timings and the video lookahead control.

## Earlier single-CPU experiment

Open [Raptor_Runtime.html](Raptor_Runtime.html) locally for the tables. See [raw measurements](Raptor_Runtime.csv) and [examples](programs/). The CSV has 512 single-file and 32 two-file observations. The earlier runs used logical CPU 3 on the same shared Linux VM. The user-facing comparison emphasizes time to exit, peak RSS and actual executable size. Compilation timing was outside this experiment.

The tested host has AVX-512BW, BMI2, GCC and G++ 14, GNU ld 2.44, glibc 2.41, GNU make, libzstd, zlib and OpenSSL development files, libdeflate.so.0 and FFmpeg 7.1.6. The FFmpeg adapter uses the tested Linux x86-64 ABI for libavformat.so.61, libavcodec.so.61 and libavutil.so.59. Use Python 3 with sqlite3 and NumPy and keep assertions enabled. GCC sanitizers are needed for validate.sh. Build the examples from source on a compatible CPU. The vendored QuickJS core includes its MIT license. The SQLite amalgamation is version 3.54.1.

```sh
cd native
mkdir -p bin work
make -C raptor -j2
make -C raptor/verified images -j2
raptor/raptorc programs/video.rap --pipeline bin/video
raptor/raptorc programs/sqlite.rap --pipeline bin/query
raptor/raptorc programs/gzip.rap --pipeline bin/gz
export FIXCPU=$(python3 -c 'import os;print(min(os.sched_getaffinity(0)))')
python3 fixtures.py
python3 fresh.py
bin/query work/tiles.db
bin/video --batch work/test.mkv work/fresh.mkv
bin/gz work/input.gz > work/result.gz
```

To apply the earlier single-CPU protocol to the current code, run `bash replay.sh` from a fresh extraction. The replay reconstructs the earlier RAPTOR source tree in staged/, locked/, prior/, anchor/, checkpoint/, previous/ and before/ using the reverse patches and verifies every source digest against speed/staged.sha256, speed/locked.sha256, speed/prior.sha256, speed/anchor.sha256, speed/checkpoint.blobs, speed/parent.sha256 and baseline.sha256. Run in a disposable checkout because replay replaces the measurement files. Set CPU to override affinity. The implementation depends on a trusted compiler installation, native runtime images and matching libraries. Use a clean rebuild when any change. The compact images use packed relative relocations and omit the ELF section header directory. The loader still uses program headers. Set RAPTOR_FULL_LINK=1 at compilation for ordinary linking with section metadata.

## Implementation

- The compiler infers the common power-of-two divisor of all dispatched in-place lengths. It emits a checked four-vector loop for multiples of 256, two vectors for multiples of 128, one vector for multiples of 64, and a mask for irregular tails. The public kernel ABI remains general. The private loop rejects zero, excessive, overlapping, null or nondivisible calls. Rows and final partial tiles follow the same bound.
- SQL runs on read-only SQLite with a 128 MiB file mapping ceiling per connection. Eligible rollback-journal scans use up to four read transactions on the same locked inode. After each 4 MiB of blob input the adapter borrows the Unix VFS mapping, asks Linux to release the resident file-backed pages, and releases the reference before continuing. Eviction is advisory and does not guarantee a memory cap. Native SQLite locking, transactions and WAL remain in place. Use stable local files without external truncation. RAPTOR_SMALL=1 selects cache-only scanning. SQLite routes overflow pages through its pager and disables allocation statistics by default. The amalgamation uses -Os and independent sections so the linker can discard unused code.
- Video processing uses FFmpeg Matroska demuxing. The eligible grayscale PNG path makes each packet writable, validates chunks and compacts the compressed data into its consumed prefix. A per-worker cache reuses the digest pair for byte-identical, previously validated key packets within one file. It reconstructs supported filters with libdeflate and native row operations and uses OpenSSL for checksums. Unsupported streams restart via libavcodec. RAPTOR_SMALL=1 selects that route directly. Batch mode prints a complete framehash document per input, resets ordinals, and stops at the first error. Ignore partial stdout on any failure.
- The default gzip path keeps a single byte-identical zlib stream on these tests and uses 64 KiB I/O buffers. Level one selects a private [zlib encoder](upstream/zlib/README.md). Fast gzip and members use [selected libdeflate code](upstream/deflate/README.md) for direct block joining and overlapped decoding respectively. The fastgzip option permits a different encoding of an identical payload, with greater memory use. Both compare each run with the corresponding encoder's bytes. The existing members mode remains available.

## Earlier evidence and limits

The comparison measures RAPTOR application pipelines using real libraries. The upstream CLI programs serve different purposes. These are two deterministic inputs per task. The second set was available during development. Results from a shared machine can vary substantially across runs. Each balanced batch contains four timed runs per variant in rotating order. The report gives paired 95% bootstrap intervals. The new hand-written C control uses the same adapter objects and linker flags plus its own two-vector AVX-512 loop for applicable lengths. The old C and RAPTOR controls retain the prior build configuration. The runtime gains that carry over to C are shared improvements. File sizes exclude the installed dependencies.

results/run.json and results/batch.json contain primary data. results/pilot-run.json is a separate development pass before specializing the RAPTOR and C vector loops. Do not pool these series. A few additional checks ran on a different logical CPU during the experiment. The 32 batch observations compare elapsed time for two individual sequential processes with a single process on the same two inputs. The reported RSS for separate processes is the larger of the two peaks.

The checks cover guarded buffers, specialized widths, tail cases, SQLite WAL transitions, video prediction modes, invalid inputs, missing or corrupt runtime images, and equivalence with normal linking. ASan and UBSan instrumented the C adapter tests. Leak detection was disabled due to the host tracing environment. The emitted machine code and upstream libraries were outside sanitizer instrumentation. No universal safety or performance claim follows from the tests.


## Rebuild the Optimal index

Run `python3 optimal/index.py` from this directory to regenerate the 9,104-entry index from the byte programs and probe set. The compiler checks nominated programs against all 65,536 byte pairs. The index alone never establishes equivalence.
