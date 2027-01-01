# Native pipeline measurements

RAPTOR had the lower median on **7** inputs and C on **4**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 448 times and C finished first 432 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 0.9907×. Relative to prior RAPTOR it was 0.9483×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 5.50 | 5.60 | 5.17 | 5.24 | +5.9% (+1.5 to +14.1) | +1.2% (-3.9 to +11.3) |
| sqlite-fresh | 8.21 | 7.63 | 7.83 | 8.36 | +4.6% (-6.7 to +13.6) | +6.2% (-6.1 to +16.8) |
| video-base | 54.56 | 55.18 | 48.02 | 48.71 | +12.0% (+7.8 to +25.5) | +1.4% (-6.3 to +13.1) |
| video-fresh | 60.01 | 59.89 | 50.14 | 52.84 | +16.4% (+8.8 to +19.9) | +5.1% (-2.7 to +9.5) |
| gzip-base | 52.12 | 51.64 | 52.31 | 51.26 | -0.4% (-7.4 to +5.1) | -2.1% (-10.2 to +4.4) |
| gzip-fresh | 37.79 | 36.77 | 36.96 | 36.57 | +2.2% (-9.2 to +13.0) | -1.1% (-14.5 to +10.9) |
| fastgzip-base | 17.99 | 17.64 | 18.03 | 18.18 | -0.2% (-6.1 to +8.8) | +0.9% (-6.4 to +8.6) |
| fastgzip-fresh | 18.35 | 18.60 | 19.36 | 18.76 | -5.5% (-13.5 to +5.0) | -3.2% (-16.8 to +6.2) |
| members-base | 19.43 | 20.03 | 19.55 | 19.61 | -0.6% (-9.3 to +9.9) | +0.3% (-12.0 to +7.7) |
| members-fresh | 23.47 | 22.65 | 23.06 | 22.81 | +1.7% (-10.7 to +7.4) | -1.1% (-16.5 to +6.1) |
| video-long | 62.34 | 64.00 | 51.32 | 52.43 | +17.7% (+7.6 to +23.3) | +2.1% (-8.9 to +6.5) |

## Whole suite

Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.

| Comparison | Time saved | 95% interval | First half | Second half |
|---|---:|---:|---:|---:|
| Prior RAPTOR vs prior C | -0.62% | -4.34% to +1.92% | -1.89% | -1.26% |
| RAPTOR vs prior RAPTOR | +5.17% | +2.57% to +8.80% | +5.56% | +5.66% |
| C vs prior C | +3.69% | +1.17% to +6.91% | +3.77% | +7.01% |
| RAPTOR vs prior C | +4.59% | +2.49% to +6.85% | +3.77% | +4.47% |
| RAPTOR vs C | +0.93% | -2.41% to +3.90% | +0.00% | -2.73% |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | RAPTOR | Open | +7.7% (+2.0 to +18.3) |
| sqlite-fresh | Open | Open | Open | -2.7% (-12.9 to +6.5) |
| video-base | Open | RAPTOR | Open | +13.0% (+7.5 to +26.4) |
| video-fresh | Open | RAPTOR | Open | +16.3% (+7.7 to +24.1) |
| gzip-base | Open | Open | Open | -1.3% (-8.3 to +5.9) |
| gzip-fresh | Open | Open | Open | -0.5% (-16.4 to +10.1) |
| fastgzip-base | Open | Open | Open | -2.2% (-7.4 to +5.6) |
| fastgzip-fresh | Open | Open | Open | -4.1% (-14.4 to +3.5) |
| members-base | Open | Open | Open | +2.4% (-9.0 to +10.8) |
| members-fresh | Open | Open | Open | -1.8% (-12.9 to +6.3) |
| video-long | Open | RAPTOR | Open | +19.8% (+10.1 to +24.3) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 5.17 | 5.24 | 1.013× | 42/80 | 1.040× | 1.047× |
| sqlite-fresh | 7.83 | 8.36 | 1.067× | 44/80 | 0.996× | 1.108× |
| video-base | 48.02 | 48.71 | 1.014× | 37/80 | 0.973× | 1.072× |
| video-fresh | 50.14 | 52.84 | 1.054× | 41/80 | 1.054× | 1.036× |
| gzip-base | 52.31 | 51.26 | 0.980× | 36/80 | 0.994× | 0.910× |
| gzip-fresh | 36.96 | 36.57 | 0.989× | 43/80 | 0.905× | 0.943× |
| fastgzip-base | 18.03 | 18.18 | 1.009× | 45/80 | 1.048× | 1.011× |
| fastgzip-fresh | 19.36 | 18.76 | 0.969× | 35/80 | 0.941× | 0.964× |
| members-base | 19.55 | 19.61 | 1.003× | 45/80 | 0.998× | 0.882× |
| members-fresh | 23.06 | 22.81 | 0.989× | 40/80 | 1.030× | 0.859× |
| video-long | 51.32 | 52.43 | 1.022× | 40/80 | 1.035× | 0.912× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 8.36 / 8.37 / 8.75 | 12150 / 12470 / 12142 | 705592 / 705592 / 705592 |
| sqlite-fresh | 11.68 / 11.14 / 11.43 | 13108 / 12460 / 13020 | 705592 / 705592 / 705592 |
| video-base | 71.73 / 72.63 / 72.35 | 52188 / 43842 / 43698 | 21000 / 29040 / 29040 |
| video-fresh | 75.57 / 76.60 / 79.38 | 66304 / 56452 / 56122 | 21000 / 29040 / 29040 |
| gzip-base | 59.93 / 61.72 / 61.24 | 3328 / 3328 / 3328 | 57576 / 57576 / 57576 |
| gzip-fresh | 53.56 / 53.40 / 53.66 | 3328 / 3328 / 3328 | 57576 / 57576 / 57576 |
| fastgzip-base | 33.34 / 33.58 / 34.05 | 12160 / 12160 / 12156 | 45440 / 45440 / 45440 |
| fastgzip-fresh | 33.47 / 34.28 / 33.56 | 15956 / 15990 / 15956 | 45440 / 45440 / 45440 |
| members-base | 39.04 / 38.76 / 38.84 | 12196 / 12196 / 12196 | 29032 / 29032 / 24936 |
| members-fresh | 46.83 / 46.23 / 45.26 | 16216 / 16214 / 16206 | 29032 / 29032 / 24936 |
| video-long | 76.75 / 82.19 / 82.34 | 66452 / 57582 / 57140 | 21000 / 29040 / 29040 |
