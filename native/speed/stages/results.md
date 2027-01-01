# Native pipeline measurements

RAPTOR had the lower median on **5** inputs and C on **6**. The 95% intervals included zero on **10 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 442 times and C finished first 438 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 0.9961×. Relative to prior RAPTOR it was 0.9394×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.53 | 6.75 | 6.41 | 7.34 | +1.9% (-8.8 to +13.3) | +12.8% (+0.6 to +20.5) |
| sqlite-fresh | 8.59 | 8.39 | 8.56 | 8.87 | +0.3% (-6.1 to +12.0) | +3.4% (-4.2 to +13.4) |
| video-base | 57.61 | 59.85 | 58.81 | 54.10 | -2.1% (-12.5 to +9.2) | -8.7% (-14.8 to +0.4) |
| video-fresh | 64.65 | 63.40 | 60.88 | 63.31 | +5.8% (-3.5 to +10.7) | +3.8% (-4.4 to +15.1) |
| gzip-base | 63.24 | 65.49 | 51.67 | 50.60 | +18.3% (+11.6 to +24.9) | -2.1% (-7.5 to +9.6) |
| gzip-fresh | 49.57 | 49.09 | 40.38 | 40.24 | +18.5% (+4.9 to +25.6) | -0.3% (-11.3 to +12.8) |
| fastgzip-base | 22.39 | 23.02 | 21.72 | 20.72 | +3.0% (-8.4 to +14.6) | -4.8% (-11.2 to +10.5) |
| fastgzip-fresh | 23.55 | 21.75 | 20.08 | 21.08 | +14.8% (+3.5 to +21.1) | +4.8% (-8.0 to +14.4) |
| members-base | 22.68 | 23.26 | 22.22 | 22.16 | +2.0% (-12.3 to +10.0) | -0.3% (-17.1 to +8.6) |
| members-fresh | 24.44 | 22.69 | 22.96 | 23.28 | +6.0% (-7.5 to +12.3) | +1.4% (-16.2 to +11.8) |
| video-long | 62.54 | 64.07 | 65.97 | 61.43 | -5.5% (-18.5 to +0.5) | -7.4% (-20.6 to +2.9) |

## Whole suite

Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.

| Comparison | Time saved | 95% interval | First half | Second half |
|---|---:|---:|---:|---:|
| Prior RAPTOR vs prior C | -0.22% | -2.66% to +2.89% | +0.59% | +1.15% |
| RAPTOR vs prior RAPTOR | +6.06% | +2.31% to +8.39% | +3.62% | +5.06% |
| C vs prior C | +5.49% | +2.34% to +7.13% | +6.08% | +4.27% |
| RAPTOR vs prior C | +5.86% | +2.54% to +8.44% | +4.19% | +6.15% |
| RAPTOR vs C | +0.39% | -2.17% to +3.89% | -2.01% | +1.96% |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | Open | RAPTOR | +5.0% (-3.7 to +18.6) |
| sqlite-fresh | Open | Open | Open | -2.1% (-16.5 to +6.6) |
| video-base | Open | Open | Open | +1.7% (-9.7 to +10.6) |
| video-fresh | Open | Open | Open | +4.0% (-1.4 to +15.3) |
| gzip-base | Open | RAPTOR | Open | +21.1% (+13.8 to +27.8) |
| gzip-fresh | Open | RAPTOR | Open | +17.8% (+8.7 to +25.1) |
| fastgzip-base | Open | Open | Open | +5.6% (-5.0 to +19.1) |
| fastgzip-fresh | Open | Open | Open | +7.7% (-3.2 to +12.9) |
| members-base | Open | Open | Open | +4.4% (-10.6 to +11.9) |
| members-fresh | Open | Open | Open | -1.2% (-11.0 to +8.8) |
| video-long | Open | Open | Open | -3.0% (-19.0 to +2.5) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.41 | 7.34 | 1.146× | 46/80 | 1.035× | 1.236× |
| sqlite-fresh | 8.56 | 8.87 | 1.035× | 47/80 | 0.986× | 1.019× |
| video-base | 58.81 | 54.10 | 0.920× | 34/80 | 0.899× | 0.951× |
| video-fresh | 60.88 | 63.31 | 1.040× | 47/80 | 0.978× | 1.122× |
| gzip-base | 51.67 | 50.60 | 0.979× | 44/80 | 0.976× | 1.026× |
| gzip-fresh | 40.38 | 40.24 | 0.997× | 39/80 | 1.011× | 0.964× |
| fastgzip-base | 21.72 | 20.72 | 0.954× | 38/80 | 1.024× | 0.938× |
| fastgzip-fresh | 20.08 | 21.08 | 1.050× | 39/80 | 0.952× | 1.084× |
| members-base | 22.22 | 22.16 | 0.997× | 39/80 | 0.990× | 1.000× |
| members-fresh | 22.96 | 23.28 | 1.014× | 38/80 | 0.984× | 1.069× |
| video-long | 65.97 | 61.43 | 0.931× | 31/80 | 0.955× | 0.861× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 9.08 / 9.25 / 9.52 | 11474 / 10884 / 11842 | 705592 / 705592 / 705592 |
| sqlite-fresh | 12.59 / 12.22 / 12.67 | 12576 / 12512 / 13348 | 705592 / 705592 / 705592 |
| video-base | 63.15 / 68.29 / 68.99 | 52116 / 52228 / 52228 | 21000 / 21000 / 21000 |
| video-fresh | 78.63 / 77.12 / 78.18 | 66282 / 66244 / 66220 | 21000 / 21000 / 21000 |
| gzip-base | 63.45 / 61.34 / 61.46 | 3072 / 3328 / 3328 | 53480 / 57576 / 57576 |
| gzip-fresh | 52.92 / 53.12 / 53.27 | 3072 / 3328 / 3328 | 53480 / 57576 / 57576 |
| fastgzip-base | 34.14 / 34.74 / 34.31 | 11924 / 12136 / 12142 | 33136 / 45440 / 45440 |
| fastgzip-fresh | 32.59 / 33.03 / 32.72 | 15128 / 15960 / 15982 | 33136 / 45440 / 45440 |
| members-base | 38.87 / 38.66 / 39.05 | 12196 / 12196 / 12196 | 24936 / 29032 / 24936 |
| members-fresh | 44.73 / 45.09 / 44.92 | 16216 / 16214 / 16216 | 24936 / 29032 / 24936 |
| video-long | 75.54 / 76.60 / 74.40 | 66468 / 66546 / 66476 | 21000 / 21000 / 21000 |
