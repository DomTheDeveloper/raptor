# Native pipeline measurements

RAPTOR had the lower median on **5** inputs and C on **6**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 441 times and C finished first 439 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 0.9980×. Relative to prior RAPTOR it was 0.9859×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 4.41 | 4.37 | 4.36 | 4.44 | +1.0% (-6.8 to +4.6) | +1.9% (-3.8 to +8.0) |
| sqlite-fresh | 5.38 | 5.57 | 5.37 | 5.57 | +0.2% (-6.1 to +8.5) | +3.6% (-2.0 to +9.7) |
| video-base | 41.19 | 41.69 | 41.20 | 40.36 | -0.0% (-4.9 to +5.8) | -2.1% (-5.5 to +2.1) |
| video-fresh | 43.32 | 43.81 | 41.79 | 44.26 | +3.5% (-3.6 to +9.1) | +5.6% (-2.8 to +10.0) |
| gzip-base | 35.41 | 34.24 | 35.87 | 34.78 | -1.3% (-9.9 to +4.3) | -3.1% (-9.5 to +1.6) |
| gzip-fresh | 22.74 | 22.70 | 22.61 | 23.05 | +0.6% (-2.3 to +5.3) | +1.9% (-3.1 to +6.6) |
| fastgzip-base | 18.44 | 17.32 | 17.33 | 16.87 | +6.0% (-1.4 to +13.4) | -2.7% (-9.9 to +2.0) |
| fastgzip-fresh | 19.09 | 18.62 | 17.80 | 17.68 | +6.7% (-0.2 to +11.5) | -0.7% (-9.2 to +7.1) |
| members-base | 19.32 | 20.32 | 19.90 | 19.44 | -3.0% (-8.4 to +5.0) | -2.4% (-8.0 to +3.5) |
| members-fresh | 20.67 | 21.41 | 20.32 | 20.98 | +1.7% (-12.7 to +12.0) | +3.1% (-7.7 to +9.7) |
| video-long | 43.44 | 42.67 | 43.59 | 42.17 | -0.3% (-12.1 to +6.8) | -3.3% (-12.5 to +3.3) |

## Whole suite

Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.

| Comparison | Time saved | 95% interval | First half | Second half |
|---|---:|---:|---:|---:|
| Prior RAPTOR vs prior C | -0.04% | -1.68% to +2.48% | -0.17% | -0.12% |
| RAPTOR vs prior RAPTOR | +1.41% | -1.05% to +3.50% | +1.45% | +1.25% |
| C vs prior C | +1.18% | -0.58% to +3.77% | +1.88% | +0.08% |
| RAPTOR vs prior C | +1.38% | -0.52% to +3.47% | +1.28% | +1.13% |
| RAPTOR vs C | +0.20% | -2.12% to +1.89% | -0.61% | +1.05% |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | Open | Open | +0.3% (-5.8 to +6.2) |
| sqlite-fresh | Open | Open | Open | +3.6% (-2.7 to +8.5) |
| video-base | Open | Open | Open | +1.2% (-4.5 to +5.4) |
| video-fresh | Open | Open | Open | +4.6% (-2.9 to +12.2) |
| gzip-base | Open | Open | Open | -4.8% (-12.4 to +0.8) |
| gzip-fresh | Open | Open | Open | +0.4% (-2.5 to +3.8) |
| fastgzip-base | Open | Open | Open | -0.0% (-2.9 to +12.2) |
| fastgzip-fresh | Open | Open | Open | +4.4% (-3.1 to +9.1) |
| members-base | Open | Open | Open | +2.1% (-3.2 to +7.3) |
| members-fresh | Open | Open | Open | +5.1% (-5.9 to +11.0) |
| video-long | Open | Open | Open | -2.1% (-11.8 to +5.0) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 4.36 | 4.44 | 1.019× | 40/80 | 0.973× | 1.107× |
| sqlite-fresh | 5.37 | 5.57 | 1.038× | 49/80 | 1.103× | 1.015× |
| video-base | 41.20 | 40.36 | 0.980× | 36/80 | 0.995× | 0.981× |
| video-fresh | 41.79 | 44.26 | 1.059× | 46/80 | 1.018× | 1.038× |
| gzip-base | 35.87 | 34.78 | 0.969× | 38/80 | 0.997× | 0.954× |
| gzip-fresh | 22.61 | 23.05 | 1.019× | 40/80 | 1.028× | 1.001× |
| fastgzip-base | 17.33 | 16.87 | 0.974× | 32/80 | 0.949× | 1.008× |
| fastgzip-fresh | 17.80 | 17.68 | 0.993× | 37/80 | 0.949× | 1.019× |
| members-base | 19.90 | 19.44 | 0.977× | 40/80 | 0.911× | 1.011× |
| members-fresh | 20.32 | 20.98 | 1.032× | 45/80 | 1.068× | 1.017× |
| video-long | 43.59 | 42.17 | 0.968× | 38/80 | 0.958× | 0.974× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 9.74 / 9.73 / 9.67 | 14676 / 14812 / 14504 | 705592 / 705592 / 705592 |
| sqlite-fresh | 13.70 / 13.51 / 13.85 | 15330 / 15404 / 15548 | 705592 / 705592 / 705592 |
| video-base | 94.05 / 92.29 / 92.89 | 47288 / 47098 / 47354 | 24944 / 24944 / 24944 |
| video-fresh | 114.46 / 112.73 / 114.29 | 57964 / 57972 / 57964 | 24944 / 24944 / 24944 |
| gzip-base | 55.21 / 55.79 / 56.04 | 3328 / 3328 / 3328 | 61680 / 61680 / 57584 |
| gzip-fresh | 46.19 / 46.31 / 47.40 | 3328 / 3328 / 3328 | 61680 / 61680 / 57584 |
| fastgzip-base | 41.50 / 41.20 / 40.45 | 12162 / 11288 / 11310 | 45440 / 49536 / 45440 |
| fastgzip-fresh | 42.94 / 43.44 / 42.39 | 15928 / 15420 / 15540 | 45440 / 49536 / 45440 |
| members-base | 48.63 / 50.00 / 48.54 | 12196 / 12196 / 12196 | 24936 / 24936 / 24936 |
| members-fresh | 55.85 / 56.11 / 55.95 | 16092 / 16092 / 16174 | 24936 / 24936 / 24936 |
| video-long | 120.48 / 119.12 / 116.67 | 59374 / 59886 / 59312 | 24944 / 24944 / 24944 |
