# Independent member encoder trial

[Before and after](results.md) · [Confirmation](confirm.md) · [Repeatability](repeat.md) · [Changed binaries](changed.md) · [Validation log](checks.txt)

This trial enabled the private level-one member encoder for both RAPTOR and hand-written C. The [default configuration](../README.md) retains the installed library. The trial's RAPTOR member executable grew from 24,936 to 45,400 bytes. Both median elapsed times and both median CPU times increased for members. Their elapsed time intervals include zero. The additional code size is certain and the expected performance benefit remains unproven.

| Input | Prior RAPTOR ms | Trial RAPTOR ms | Change in elapsed time | Prior CPU ms | Trial CPU ms |
|---|---:|---:|---:|---:|---:|
| Members base | 25.87 | 26.49 | +2.4% | 47.74 | 48.63 |
| Members fresh | 29.17 | 29.92 | +2.6% | 54.59 | 55.20 |
| Fast gzip base | 25.88 | 24.49 | −5.4% | 40.69 | 40.35 |
| Fast gzip fresh | 28.79 | 27.68 | −3.9% | 43.30 | 41.76 |

RAPTOR led on 9 of 11 primary medians and 6 of 11 confirmation medians. The geometric mean advantage of 2.59% over updated C in the primary run disappeared on confirmation, with C ahead by 0.07%. Neither side established a repeatable lead on any input. Even the seven inputs with byte-identical RAPTOR binaries showed a 1.92% aggregate reduction in elapsed time. Variability on this shared host limits interpretation.

The archive also contains the separate [loop measurements](intervals.md), [loop cost estimates](loopcost.md), [stage profiles](phases.md), [18-frame video](unique.csv) and [larger gzip workloads](scale.csv). See the [method and reproduction commands](../README.md#reproduction). To enable this trial set both `RAPTOR_SPECIALIZE=1` and `RAPTOR_MEMBER_ENCODER=1` when compiling a pipeline. The benchmark script manages the specialization flag internally.
