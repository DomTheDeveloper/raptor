# Overlapping Fast gzip output and compression

[All eleven cases](results.md) · [Independent confirmation](confirm.md) · [Repeatability](repeat.md) · [Changed programs](changed.md) · [Validation](checks.txt)

**RAPTOR used 6.38% less elapsed time across the two inputs whose executables changed.** The 95% block bootstrap interval on that geometric mean was 1.68% to 9.88% less time. Each input's individual interval still included zero. Combined CPU time was essentially flat. The nine unchanged inputs shifted by 0.27% in aggregate.

Against updated hand-tuned C, RAPTOR led on **5 of 11** primary medians and **9 of 11** confirmation medians. The suite used 0.20% less elapsed time in the primary run and 2.50% less on confirmation. Both suite intervals included zero. Neither side earned a repeatable lead on any input. C led both Fast gzip medians in the primary experiment. RAPTOR led both on confirmation.

The default comparison includes 5,280 launches. A separate [5,280-launch trial](trial/README.md) measured a compiler-generated alternative to the shared member encoder. Each configuration also ran 132 instrumented processes for [stage measurements](phases.md). The default and trial measurements are reported separately.

## Fast gzip

Fast gzip was the only pipeline that changed its specialized executables in the default configuration. Both inputs ran faster than prior RAPTOR in each of two full four-build experiments. The [earlier experiment](trial/results.md) measured improvements of 5.4% and 3.9% on the exact same Fast gzip binaries. The trials ran at different times on a shared machine, so compare builds within each experiment.

| Input | Prior RAPTOR ms | RAPTOR ms | Updated C ms | Prior RAPTOR peak KiB | RAPTOR peak KiB | C peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| Base | 18.44 | 17.33 | 16.87 | 12,162 | 11,288 | 11,310 |
| Fresh | 19.09 | 17.80 | 17.68 | 15,928 | 15,420 | 15,540 |

The caller can write finished buffers while workers are still encoding. Elapsed time fell and peak memory dropped by 874 and 508 KiB. Median process CPU moved from 41.50 to 41.21 ms and from 42.94 to 43.44 ms across all threads. The RAPTOR binary grew by 4,096 bytes to 49,536. The C binary is 45,440 bytes. Output sizes and digests matched the prior build.

The [private member encoder trial](trial/README.md) grew the member executable by 20,464 bytes and had higher elapsed and CPU medians on both member inputs. It remains a separate compile-time option. With that option off, all nine cases outside Fast gzip use byte-identical RAPTOR and C executables relative to their respective prior builds. Treat their timing shifts as measurement variation.

## Additional workloads

The [18-frame clip](trial/unique.csv) used distinct 4K frames and all 18 hashes passed. The [larger gzip runs](trial/scale.csv) used strict gzip. These programs were byte-identical under both encoder settings and across revisions. Their differences between revisions show how much timings can shift without a code change. These medians are outside the eleven-input score.

| Input | Prior RAPTOR ms | Prior C ms | RAPTOR ms | C ms |
|---|---:|---:|---:|---:|
| 18 distinct 4K frames | 106.93 | 103.42 | 107.54 | 108.43 |
| 47.5 MiB grayscale | 58.92 | 61.70 | 61.77 | 65.86 |
| 8 MiB database pages | 160.02 | 153.47 | 164.06 | 153.27 |

The [standalone transform](trial/intervals.md) had a clear lead on four of six loop measurements. For the two Fast gzip fixtures, multiplying the warm loop timings by the number of calls puts the transform at just 0.20% and 0.28% of prior process CPU time in the [trial](trial/loopcost.md). These are estimates from the separate prepared-image path. They help explain why a faster byte loop has little effect on a full compression job.

## What changed

- With `RAPTOR_MEMBER_ENCODER=1`, the [pipeline compiler](../../raptor/verified/specialize.h) emits an in-process [level-one encoder](../../raptor/verified/io/member_encoder.h) for independent members with plane sizes from 65,536 to 262,144 bytes. The transform, match finder and block writer are visible in one translation unit. Each worker reuses its own encoder and resets the dictionary for every pair. In this mode the match finder indexes every skipped position to preserve the reference encoder's choices. Other levels and smaller planes retain the library call.
- For eligible single-member Fast gzip plans, the [calling thread](../../raptor/verified/io/segments.h) writes and frees consecutive finished segments between its own compression jobs. Each worker publishes a completion flag only after finishing the output buffer. The caller waits for input validation before writing any speculative bytes. A write failure or a later failed job after output starts prevents replay. The final checksum and size follow the worker joins.
- The Fast gzip change applies automatically under `RAPTOR_SPECIALIZE=1`. The additional member encoder switch must also be set at compile time for the trial. The [manual C comparison](../../speedbench.py) gets the same encoder, scheduling options, worker limits, libraries and GCC optimization flags. A C programmer can implement these transformations too. These tests measure five checked pipelines on eleven inputs. They do not measure complete replacements for SQLite, FFmpeg or gzip.
- The smaller search table tested during development increased Fast gzip output from 2,343,080 to 2,702,929 bytes on the base input and from 1,462,297 to 1,594,496 on the fresh input. We discarded it. Packing the match search buckets also failed to consistently improve CPU time in development.

## Validation

The [checks](checks.txt) cover byte-for-byte comparisons with libdeflate on 160 additional inputs, 178 zlib comparisons, 220 private decoder tests, odd widths, invalid programs, worker startup failures and output errors. A [direct test](../../labs/segmentpublish.c) injects a bad trailer before the fallback path and forces out-of-order segment completion. AddressSanitizer and UndefinedBehaviorSanitizer cover the new encoder and publication tests. Leak checking was disabled and external shared libraries were outside the sanitizer build.

The [manifest](machine.json) records the fixed inputs and executable digests. The ten prior executables matched the [previous archive](../wide/machine.json). Each timed launch ran through exit with output to tmpfs, followed by an untimed digest check. Compilation and physical storage durability are excluded. The [build samples](builds.json) are single observations taken during verification. They are unsuitable for ranking build speed.

The [primary experiment](runs.csv) ran 20 blocks with each of four builds in every position once per block. The [confirmation](confirm.csv) ran 20 additional blocks of ABBA or BAAB for the two current builds. Both used the same shared AMD EPYC 9V74 on logical CPUs 1, 3, 5 and 7. A repeatable lead requires matching directions in both halves of both experiments and both 95% block bootstrap intervals excluding zero. The [isolated loops](trial/intervals.md) and [phase measurements](phases.md) are separate diagnostics.

## Reproduction

In a disposable native checkout with the [native build prerequisites](../../README.md), choose four logical CPUs available on your host. The additional video and strict gzip measurements used the trial run binaries. The video and strict gzip executables are identical under both settings. Replace the unset command with `export RAPTOR_MEMBER_ENCODER=1` to reproduce the trial.

```sh
unset RAPTOR_MEMBER_ENCODER
export RAPTOR_BENCH_BLOCKS=20
taskset -c 1,3,5,7 bash speed.sh
taskset -c 1,3,5,7 python3 uniquecheck.py
taskset -c 1,3,5,7 python3 scalecheck.py
taskset -c 1,3,5,7 python3 phasecheck.py
```

To regenerate the tables from this archive, copy runs.csv, confirm.csv, machine.json and phases.csv into work/ and run the following commands from native/.

```sh
python3 speedreport.py
python3 changed.py
python3 repeatcheck.py
python3 -c 'import phasecheck; phasecheck.report()'
```
