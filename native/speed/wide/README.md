# Wider DEFLATE operations and reusable PNG storage

[All eleven cases](results.md) · [Confirmation](confirm.md) · [Repeatability](repeat.md) · [Phase measurements](phases.md) · [Validation](checks.txt)

**RAPTOR led 7 of 11 medians in each experiment. Neither implementation established a repeatable lead.** RAPTOR led in both experiments on six inputs and C on three. Base SQLite and long video switched winners. Every head-to-head interval included zero.

RAPTOR used **2.44% less elapsed time** than the previous build across the eleven inputs. The 95% interval ranges from 0.39% slower to 4.62% faster. Against updated C, RAPTOR used 0.07% less elapsed time in the primary comparison and 0.19% more in the rerun. Treat these as near parity on this host.

The largest favorable median change was fresh strict gzip, from 29.87 to 26.59 ms. Updated C took 24.57 ms. Median CPU time for that RAPTOR input fell from 49.02 to 46.98 ms and peak RSS stayed at 3,328 KiB. The strict RAPTOR executable grew by 4,096 bytes to 61,680. The fresh video median rose from 53.02 to 54.83 ms. Individual before-and-after intervals included zero.

## Where the time goes

The new [diagnostic harness](../../phasecheck.py) built temporary copies of the RAPTOR drivers and verified all outputs on 132 extra launches. These are CPU times summed across workers. Tasks overlap, so removing a stage would not necessarily reduce elapsed time by the same amount.

| Pipeline | Largest measured cost on base input | Median stage CPU | Median total CPU |
|---|---|---:|---:|
| SQLite | SQLite stepping | 6.86 ms | 11.29 ms |
| 4K video | Loading FFmpeg | 36.48 ms | 89.84 ms |
| Strict gzip | Tokenization | 30.10 ms | 53.05 ms |
| Fast gzip | Segment encoding | 29.13 ms | 36.00 ms |
| Gzip members | Member encoding | 35.48 ms | 40.46 ms |

Encoding alone consumed about 81% and 88% of the measured process CPU in the last two cases. The early decoder used about 2 ms in each. This limits how much a faster decoder can help these inputs. See [raw phase measurements](phases.csv).

## Larger checks

The additional [18-frame clip](unique.csv) and [larger gzip payloads](scale.csv) are outside the score. The original video fixture generator was killed during setup. The revised generator computes the independent oracle in 64-row strips. All 18 distinct output hashes passed. Updated C led all three additional medians.

| Input | Prior RAPTOR ms | Prior C ms | RAPTOR ms | C ms |
|---|---:|---:|---:|---:|
| 18 distinct 4K frames | 62.79 | 60.60 | 68.54 | 66.81 |
| 47.5 MiB grayscale | 52.51 | 51.40 | 54.87 | 49.97 |
| 8 MiB database pages | 144.96 | 142.24 | 132.31 | 128.85 |

## Changes

- The [compiler](../../raptor/verified/specialize.h) selects the wide matcher only for level-one strict gzip plans with the private token path. After an eight-byte prefix match the [matcher](../../raptor/verified/io/strict_match.h) compares complete 32-byte spans, finds the first mismatch and leaves the remaining bytes to the existing checked tail. The probe order and maximum match length stay unchanged.
- For early-release Fast gzip and members, the compiler enables a [wide copy](../../upstream/deflate/lib/decompress_template.h) in the private decoder. A distance of at least 32 makes each 32-byte copy disjoint. Later copies can read bytes produced by earlier ones. The fast loop already reserves 39 bytes beyond the maximum match. This path uses at most 31. Short distances and the final checked loop retain their previous behavior.
- The [video preview](../../raptor/verified/io/lookahead.h) packs validated PNG image chunks directly into reusable per-worker storage. The original compressed packets stay intact for comparison with the packets selected by FFmpeg.
- SQLite uses the same executable in each generation. Its timing differences measure variation on the shared machine. Pilots with SQLite direct overflow reads and different mapped-page eviction budgets did not consistently reduce elapsed time on both inputs. A separate attempt to rebuild SQLite at full optimization was killed during compilation. The scored runs use the unchanged SQLite build. A trial that delayed PNG row reconstruction was also dropped after a mixed pilot.

The manual AVX-512 C control gets the same changes, with the same driver, libraries, worker limits and GCC 14.2.0 optimization options. Both specialized implementations see the transform at the library call site. They share much of their code. The results apply to these five checked pipelines on eleven inputs.

## Verification and timing

The [validation log](checks.txt) includes 220 exact-sized and undersized decoder tests, 178 byte-for-byte comparisons of the queued encoder with zlib and 530 guard configurations. The sanitizer builds exercise the generated inline operations, wide decoder, token parser and separate driver tests. They exclude prebuilt SQLite and external shared libraries. Leak checking was disabled. The compiler rejects invalid programs before installing output.

The [manifest](machine.json) records the programs, inputs and outputs. The ten previous executables matched [97d118a](../specialized/machine.json) byte for byte. The seven inputs and every output digest also matched the previous experiment. We verified every timed output after the clock stopped.

All four builds ran on the same shared AMD EPYC 9V74 with affinity set to logical CPUs 1, 3, 5 and 7. The clock includes launch, input, computation, output to tmpfs and process exit. Compilation and durability on physical storage are excluded. The [primary experiment](runs.csv) used 20 blocks of four balanced positions per input and build. The [independent confirmation](confirm.csv) used 20 blocks of ABBA or BAAB for the two current builds. Each build ran 80 times per input in each applicable experiment.

A repeatable lead requires the same winner in both halves of both experiments and both 95% intervals excluding zero. Each interval uses 5,000 paired block resamples without a multiple-comparison adjustment. The suite gives all eleven input medians equal weight in the geometric mean. The [standalone loops](loops.md) are separate prepared-image diagnostics. The [phase timings](phases.md) use temporary instrumented builds. Neither contributes to the score.

## Reproduction

In a disposable native checkout with the [native build prerequisites](../../README.md), choose four logical CPUs available on your host. The extra video, larger strict gzip, and phase measurements run separately after the scored runs.

```sh
export RAPTOR_BENCH_BLOCKS=20
taskset -c 1,3,5,7 bash speed.sh
taskset -c 1,3,5,7 python3 uniquecheck.py
taskset -c 1,3,5,7 python3 scalecheck.py
taskset -c 1,3,5,7 python3 phasecheck.py
```

To regenerate the tables from this archive, copy runs.csv, confirm.csv, machine.json and phases.csv into work/ and run the following commands from native/.

```sh
python3 speedreport.py
python3 repeatcheck.py
python3 -c 'import phasecheck; phasecheck.report()'
```
