# Native pipeline measurements

RAPTOR had the lower median on **4** inputs and C on **7**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 425 times and C finished first 455 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 1.0041×. Relative to prior RAPTOR it was 1.0001×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 5.18 | 5.26 | 5.28 | 5.26 | -1.9% (-12.4 to +4.4) | -0.4% (-10.9 to +6.5) |
| sqlite-fresh | 7.82 | 7.65 | 7.64 | 7.79 | +2.3% (-5.3 to +8.5) | +1.8% (-7.1 to +8.6) |
| video-base | 45.11 | 44.47 | 46.04 | 45.57 | -2.1% (-12.6 to +1.9) | -1.0% (-9.5 to +9.3) |
| video-fresh | 50.55 | 50.11 | 49.74 | 48.91 | +1.6% (-6.8 to +6.4) | -1.7% (-10.0 to +5.3) |
| gzip-base | 45.28 | 43.91 | 44.71 | 43.13 | +1.3% (-8.0 to +8.6) | -3.7% (-8.6 to +3.7) |
| gzip-fresh | 31.07 | 29.54 | 31.09 | 29.94 | -0.1% (-8.9 to +5.5) | -3.8% (-14.6 to +3.1) |
| fastgzip-base | 18.86 | 18.73 | 19.71 | 19.20 | -4.5% (-11.0 to +4.8) | -2.7% (-10.1 to +3.3) |
| fastgzip-fresh | 19.68 | 20.43 | 19.71 | 20.57 | -0.1% (-7.9 to +7.9) | +4.2% (-3.9 to +10.4) |
| members-base | 21.08 | 20.59 | 20.07 | 20.49 | +4.8% (-4.3 to +14.6) | +2.0% (-5.0 to +7.9) |
| members-fresh | 21.59 | 20.93 | 22.31 | 21.65 | -3.3% (-10.4 to +6.5) | -3.0% (-10.7 to +7.8) |
| video-long | 50.43 | 51.35 | 49.58 | 51.30 | +1.7% (-5.6 to +7.8) | +3.3% (-2.3 to +9.8) |

## Whole suite

Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.

| Comparison | Time saved | 95% interval | First half | Second half |
|---|---:|---:|---:|---:|
| Prior RAPTOR vs prior C | -1.08% | -3.09% to +1.37% | +0.35% | -2.61% |
| RAPTOR vs prior RAPTOR | -0.01% | -2.25% to +1.64% | -0.64% | +1.09% |
| C vs prior C | -0.68% | -2.48% to +1.66% | +1.17% | -0.78% |
| RAPTOR vs prior C | -1.09% | -2.98% to +0.88% | -0.28% | -1.49% |
| RAPTOR vs C | -0.41% | -2.81% to +1.45% | -1.47% | -0.71% |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | Open | Open | -0.5% (-11.3 to +6.9) |
| sqlite-fresh | Open | Open | Open | +0.1% (-9.3 to +6.9) |
| video-base | Open | Open | Open | -3.5% (-13.5 to +2.2) |
| video-fresh | Open | Open | Open | +0.7% (-7.1 to +7.3) |
| gzip-base | Open | Open | Open | -1.8% (-5.4 to +5.8) |
| gzip-fresh | Open | Open | Open | -5.3% (-19.7 to +0.8) |
| fastgzip-base | Open | Open | Open | -5.2% (-11.8 to +2.3) |
| fastgzip-fresh | Open | Open | Open | +3.5% (-7.4 to +14.7) |
| members-base | Open | Open | Open | +2.5% (-4.5 to +9.0) |
| members-fresh | Open | Open | Open | -6.6% (-11.4 to +3.5) |
| video-long | Open | Open | Open | +3.4% (-2.4 to +9.6) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 5.28 | 5.26 | 0.996× | 43/80 | 0.857× | 1.042× |
| sqlite-fresh | 7.64 | 7.79 | 1.019× | 44/80 | 1.064× | 1.005× |
| video-base | 46.04 | 45.57 | 0.990× | 35/80 | 1.056× | 0.864× |
| video-fresh | 49.74 | 48.91 | 0.983× | 41/80 | 0.989× | 0.996× |
| gzip-base | 44.71 | 43.13 | 0.965× | 40/80 | 0.989× | 1.020× |
| gzip-fresh | 31.09 | 29.94 | 0.963× | 34/80 | 0.925× | 1.021× |
| fastgzip-base | 19.71 | 19.20 | 0.974× | 32/80 | 0.906× | 0.956× |
| fastgzip-fresh | 19.71 | 20.57 | 1.044× | 37/80 | 0.944× | 1.049× |
| members-base | 20.07 | 20.49 | 1.021× | 38/80 | 1.034× | 0.973× |
| members-fresh | 22.31 | 21.65 | 0.970× | 37/80 | 1.050× | 1.013× |
| video-long | 49.58 | 51.30 | 1.035× | 44/80 | 1.052× | 0.998× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 9.33 / 9.45 / 9.34 | 12726 / 12850 / 13230 | 705592 / 705592 / 705592 |
| sqlite-fresh | 13.39 / 13.70 / 13.37 | 13350 / 13130 / 12538 | 705592 / 705592 / 705592 |
| video-base | 84.80 / 89.22 / 81.76 | 44022 / 44532 / 43600 | 29040 / 24944 / 24944 |
| video-fresh | 98.53 / 99.56 / 98.36 | 56464 / 55808 / 55582 | 29040 / 24944 / 24944 |
| gzip-base | 59.42 / 55.30 / 56.98 | 3200 / 3328 / 3328 | 57576 / 57584 / 57584 |
| gzip-fresh | 53.25 / 49.98 / 50.26 | 3200 / 3328 / 3328 | 57576 / 57584 / 57584 |
| fastgzip-base | 38.05 / 38.66 / 38.72 | 12132 / 12136 / 12136 | 45440 / 45440 / 45440 |
| fastgzip-fresh | 38.39 / 38.51 / 39.26 | 15928 / 15930 / 15952 | 45440 / 45440 / 45440 |
| members-base | 44.29 / 43.43 / 43.90 | 12196 / 12196 / 12196 | 29032 / 24936 / 24936 |
| members-fresh | 51.33 / 50.62 / 50.76 | 16118 / 16148 / 16216 | 29032 / 24936 / 24936 |
| video-long | 103.41 / 99.03 / 102.36 | 56122 / 56220 / 56302 | 29040 / 24944 / 24944 |
