# Compiler-generated specialization at library boundaries

[All eleven cases](results.md) · [Independent rerun](confirm.md) · [Repeatability](repeat.md) · [Validation](checks.txt) · [Warm loop estimates](loopcost.md)

## Findings

RAPTOR won **4 of 11** primary medians and **5 of 11** confirmation medians against updated manual C. Neither implementation won a case repeatably. The primary 95% intervals for all eleven head-to-head comparisons crossed zero. Only C on fresh gzip members cleared the individual rerun test, and that result did not clear the primary test.

Across the suite, specialized RAPTOR took **0.01% longer than prepared RAPTOR**. The 95% interval ranged from 1.64% faster to 2.25% slower. It took 0.41% longer than updated C in the primary comparison and 0.84% longer in confirmation. The run does not establish an overall speedup. The new option stays off by default.

- The largest favorable median change for RAPTOR was gzip members on base input, 21.08 to 20.07 ms. The largest unfavorable change was base Fast gzip, 18.86 to 19.71 ms. Neither change cleared its interval.
- Strict gzip used about 7% and 6% less median CPU time respectively on base and fresh. Elapsed time barely moved. Peak RSS rose from 3,200 to 3,328 KiB. The video and members executables each shrank by 4,096 bytes.
- The prior RAPTOR loops had lower medians in all six [warm-buffer tests](loops.md). Multiplying the per-call CPU times by logical work counts gives [estimates](loopcost.md) of just 0.18% to 3.02% of prior process CPU time. For base gzip the difference between those warm loops amounts to roughly 43 microseconds per file. A complete process takes over 40 milliseconds. The main remaining opportunities are in the surrounding work. These estimates do not measure time spent in the inlined code.

The [new guard tests](../../specialguard.sh) exercised all ten generated operators on every pair of bytes, both operand orders, and 530 guard configurations. The generated inline functions and separate adapter harnesses ran under AddressSanitizer and UndefinedBehaviorSanitizer. LeakSanitizer was disabled because this execution environment does not support it. This coverage excludes the external libraries and prebuilt SQLite object. All measured output digests matched the previous manifest, including Fast gzip.

## Additional workloads

The [18 distinct 4K frames](unique.csv) took 91.68 ms on prior RAPTOR, 88.34 ms on specialized RAPTOR and 87.62 ms on updated C. This extra clip excludes benefits from replaying identical pairs. The longer fixed-suite clip repeats the fresh video three times.

For additional strict gzip inputs, a [first pass](scale-first.csv) overlapped a separate test build on the shared host. We repeated all 192 launches [without that build](scale.csv). Both passes used the same [input and output digests](scale.json). Here are the second-pass medians. These exploratory workloads are outside the eleven-case score.

| Payload | Prior RAPTOR ms | Prior C ms | RAPTOR ms | C ms |
|---|---:|---:|---:|---:|
| 47.5 MiB grayscale | 79.69 | 73.93 | 64.50 | 63.16 |
| 8 MiB database pages | 159.73 | 168.01 | 162.40 | 175.27 |

## Compiler change

`RAPTOR_SPECIALIZE=1` selects the new ahead-of-time pipeline path. The [compiler](../../raptor/verified/kernel.cpp) runs the normal frontend and dataflow checks. It settles the plane permutation, fold equivalence, vector width and worker policy before [generating a translation unit](../../raptor/verified/specialize.h). Each node in the checked two-input graph becomes a vector intrinsic. The driver sees the read-only schedule and the body of the transform in the same compilation. This permits constant folding, inlining and elimination of dead paths at the SQLite scan, PNG rows, zlib stream, Fast gzip segment and gzip member call sites. The specialized strict encoder also uses libdeflate for the output CRC.

The generated code carries the bounds and overlap guards. It uses unaligned loads and a masked final vector when the length is dynamic. Only a read-only fold may alias its operands. SQL identifiers are checked before emission and the query is serialized as numeric bytes. The driver comes from a closed list. The [linker](../../raptor/verified/pipeline.h) passes an anonymous file to GCC and installs the executable only after a successful build. This is specialization of RAPTOR’s library adapters. SQLite stays a prebuilt object, FFmpeg is loaded dynamically and external library calls remain where the adapters require them.

The [updated C control](../../labs/specialized.c) includes its [hand-tuned vector transform](../../labs/tuned.c), constant schedule and driver together. Both sides receive the same libraries, CRC change, GCC 14.2.0 optimization flags and worker limits. C has explicit knowledge of the fixed map widths. Both sides retain the same input and output contracts.

## Cost and validation

The prepared-image path remains the default. The [one-shot build probes](builds.json) are a cost illustration. They ran alongside validation work, outside the runtime experiment. They include compilation and linking with prebuilt dependencies. They are unsuitable for ranking compiler speed.

| Program | Prepared RAPTOR ms | Specialized RAPTOR ms | Updated C ms |
|---|---:|---:|---:|
| SQLite | 35 | 781 | 167 |
| Video | 29 | 720 | 737 |
| Strict gzip | 32 | 1,155 | 865 |
| Fast gzip | 24 | 1,499 | 1,322 |
| Gzip members | 24 | 674 | 432 |

[Validation log](checks.txt) · [Changed programs](../../specialcheck.py) · [Vector tests](../../labs/specialguard.cpp)

The diagnostic [isolated loops](intervals.md) use the ordinary prepared images before specialization. They measure the previous call boundary. The specialized executables inline the transform, so those microbenchmarks cannot measure its cost in the new programs.

## Measurement

The [previous revision](https://github.com/DomTheDeveloper/raptor/tree/bfaaa7decafe59a52f591a27749c2bd47cbd4ebd/native) supplied the two prior builds. All ten baseline executable digests and seven fixture digests matched the [archived manifest](../adaptive/machine.json). The five pipelines cover eleven fixed inputs. They exercise specific operations in these libraries and do not represent entire application suites.

All measurements used one shared AMD EPYC 9V74 host on logical CPUs 1, 3, 5 and 7. Timings include process launch through exit, file input and stdout to tmpfs. They exclude compilation, verification and physical storage durability. Each output was checked against its expected digest after timing. Fast gzip permits a different encoding across revisions and requires the same decoded payload. The [manifest](machine.json) records digests and sizes.

The [primary experiment](runs.csv) rotated four builds through every launch position in each of 20 shuffled blocks. The [confirmation](confirm.csv) used 20 new blocks in randomized ABBA or BAAB order for the two current builds. Each build ran 80 times per case in each applicable experiment. We resample whole blocks together 5,000 times. A repeatable lead requires a lower median in both halves and a 95% interval clear of zero in each experiment. These are per-input intervals without a multiplicity adjustment. An unresolved result leaves open small differences in either direction.

## Reproduction

From a clean native checkout with the [native prerequisites](../../README.md), select four available logical CPUs. The final two checks measure a separate 18-frame clip and two larger strict gzip payloads.

```sh
export RAPTOR_BENCH_BLOCKS=20
taskset -c 1,3,5,7 bash speed.sh
taskset -c 1,3,5,7 python3 uniquecheck.py
taskset -c 1,3,5,7 python3 scalecheck.py
```

To regenerate the score from the archived data, copy runs.csv, confirm.csv and machine.json into work/ in a disposable checkout. Run `python3 speedreport.py` followed by `python3 repeatcheck.py`.
