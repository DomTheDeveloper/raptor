# Native pipeline measurements

RAPTOR had the lower median on **7** inputs and C on **4**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 445 times and C finished first 435 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 0.9993×. Relative to prior RAPTOR it was 0.9756×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 5.17 | 5.37 | 5.39 | 5.55 | -4.2% (-14.0 to +8.6) | +2.9% (-6.8 to +11.7) |
| sqlite-fresh | 6.83 | 6.92 | 6.98 | 7.15 | -2.2% (-8.2 to +9.5) | +2.3% (-4.1 to +8.5) |
| video-base | 44.52 | 43.31 | 43.58 | 44.96 | +2.1% (-5.1 to +7.7) | +3.1% (-5.2 to +11.7) |
| video-fresh | 53.02 | 51.09 | 54.83 | 52.56 | -3.4% (-10.1 to +3.1) | -4.3% (-10.0 to +1.5) |
| gzip-base | 41.76 | 41.98 | 39.21 | 39.40 | +6.1% (-9.2 to +15.2) | +0.5% (-11.2 to +11.2) |
| gzip-fresh | 29.87 | 26.30 | 26.59 | 24.57 | +11.0% (-1.9 to +19.7) | -8.2% (-22.7 to +6.5) |
| fastgzip-base | 21.57 | 19.24 | 20.02 | 20.66 | +7.2% (-3.9 to +14.5) | +3.1% (-9.4 to +11.4) |
| fastgzip-fresh | 20.84 | 21.66 | 19.80 | 20.31 | +5.0% (-7.3 to +15.6) | +2.5% (-8.8 to +15.1) |
| members-base | 20.49 | 21.36 | 20.87 | 21.21 | -1.8% (-10.3 to +5.5) | +1.6% (-6.9 to +8.5) |
| members-fresh | 24.73 | 24.06 | 23.78 | 23.35 | +3.8% (-12.9 to +8.8) | -1.9% (-14.5 to +5.9) |
| video-long | 54.12 | 52.65 | 53.03 | 52.28 | +2.0% (-4.7 to +5.6) | -1.4% (-6.9 to +4.2) |

## Whole suite

Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.

| Comparison | Time saved | 95% interval | First half | Second half |
|---|---:|---:|---:|---:|
| Prior RAPTOR vs prior C | -2.08% | -4.73% to +0.46% | -2.75% | -2.75% |
| RAPTOR vs prior RAPTOR | +2.44% | -0.39% to +4.62% | +4.40% | +1.70% |
| C vs prior C | +0.33% | -2.61% to +2.70% | +1.12% | -0.87% |
| RAPTOR vs prior C | +0.40% | -2.53% to +2.66% | +1.77% | -1.01% |
| RAPTOR vs C | +0.07% | -2.74% to +2.79% | +0.65% | -0.14% |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | Open | Open | -0.4% (-11.0 to +8.0) |
| sqlite-fresh | Open | Open | Open | -0.9% (-9.2 to +5.4) |
| video-base | Open | Open | Open | -0.6% (-6.7 to +6.4) |
| video-fresh | Open | C | Open | -7.3% (-13.1 to -0.3) |
| gzip-base | Open | Open | Open | +6.6% (-5.1 to +14.7) |
| gzip-fresh | Open | Open | Open | -1.1% (-12.9 to +11.1) |
| fastgzip-base | Open | Open | Open | -4.1% (-14.5 to +8.9) |
| fastgzip-fresh | Open | Open | Open | +8.6% (-2.2 to +18.0) |
| members-base | Open | Open | Open | +2.3% (-6.9 to +8.7) |
| members-fresh | Open | Open | Open | +1.1% (-14.6 to +8.1) |
| video-long | Open | Open | Open | -0.7% (-7.5 to +4.1) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 5.39 | 5.55 | 1.030× | 44/80 | 0.971× | 1.092× |
| sqlite-fresh | 6.98 | 7.15 | 1.024× | 43/80 | 1.004× | 1.023× |
| video-base | 43.58 | 44.96 | 1.032× | 43/80 | 1.011× | 1.069× |
| video-fresh | 54.83 | 52.56 | 0.959× | 34/80 | 0.974× | 0.979× |
| gzip-base | 39.21 | 39.40 | 1.005× | 38/80 | 1.006× | 1.028× |
| gzip-fresh | 26.59 | 24.57 | 0.924× | 38/80 | 1.030× | 0.855× |
| fastgzip-base | 20.02 | 20.66 | 1.032× | 41/80 | 1.053× | 0.993× |
| fastgzip-fresh | 19.80 | 20.31 | 1.026× | 45/80 | 1.079× | 0.955× |
| members-base | 20.87 | 21.21 | 1.017× | 46/80 | 0.998× | 1.022× |
| members-fresh | 23.78 | 23.35 | 0.982× | 35/80 | 0.970× | 0.982× |
| video-long | 53.03 | 52.28 | 0.986× | 38/80 | 0.981× | 1.007× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 9.55 / 9.80 / 9.91 | 12726 / 12726 / 12952 | 705592 / 705592 / 705592 |
| sqlite-fresh | 13.20 / 12.83 / 12.99 | 13650 / 13764 / 13642 | 705592 / 705592 / 705592 |
| video-base | 92.31 / 95.45 / 95.34 | 45688 / 46024 / 46586 | 24944 / 24944 / 24944 |
| video-fresh | 108.14 / 110.60 / 106.80 | 55756 / 55482 / 56244 | 24944 / 24944 / 24944 |
| gzip-base | 55.67 / 54.64 / 54.30 | 3328 / 3328 / 3328 | 57584 / 61680 / 57584 |
| gzip-fresh | 49.02 / 46.98 / 47.14 | 3328 / 3328 / 3328 | 57584 / 61680 / 57584 |
| fastgzip-base | 41.18 / 40.78 / 41.34 | 12132 / 12136 / 12136 | 45440 / 45440 / 45440 |
| fastgzip-fresh | 40.18 / 38.80 / 40.12 | 15922 / 15928 / 15926 | 45440 / 45440 / 45440 |
| members-base | 47.18 / 48.22 / 47.99 | 12196 / 12196 / 12196 | 24936 / 24936 / 24936 |
| members-fresh | 54.37 / 55.52 / 55.67 | 16092 / 16092 / 16092 | 24936 / 24936 / 24936 |
| video-long | 110.62 / 114.14 / 113.99 | 56310 / 56222 / 56214 | 24944 / 24944 / 24944 |
