# Native pipeline measurements

RAPTOR had the lower median on **9** inputs and C on **2**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 453 times and C finished first 427 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 0.9741×. Relative to prior RAPTOR it was 0.9836×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.66 | 6.63 | 6.32 | 6.75 | +5.2% (-1.3 to +11.3) | +6.5% (-1.1 to +11.2) |
| sqlite-fresh | 8.82 | 8.39 | 8.43 | 9.07 | +4.4% (-0.8 to +12.1) | +7.0% (-0.2 to +15.0) |
| video-base | 56.39 | 55.22 | 56.04 | 58.24 | +0.6% (-8.0 to +6.3) | +3.8% (-7.6 to +7.5) |
| video-fresh | 64.89 | 62.92 | 62.42 | 66.03 | +3.8% (-1.6 to +9.6) | +5.5% (-1.6 to +10.6) |
| gzip-base | 46.35 | 45.24 | 46.23 | 46.29 | +0.3% (-3.9 to +4.7) | +0.1% (-3.8 to +6.4) |
| gzip-fresh | 32.70 | 33.00 | 33.00 | 33.83 | -0.9% (-7.2 to +3.7) | +2.5% (-4.1 to +6.5) |
| fastgzip-base | 25.88 | 25.65 | 24.49 | 25.28 | +5.4% (-0.9 to +10.7) | +3.1% (-3.6 to +7.6) |
| fastgzip-fresh | 28.79 | 27.22 | 27.68 | 26.82 | +3.9% (-1.4 to +7.3) | -3.2% (-10.7 to +5.5) |
| members-base | 25.87 | 26.33 | 26.49 | 25.89 | -2.4% (-9.4 to +4.0) | -2.3% (-8.8 to +3.2) |
| members-fresh | 29.17 | 29.91 | 29.92 | 30.62 | -2.6% (-9.8 to +6.1) | +2.3% (-4.3 to +9.5) |
| video-long | 62.90 | 62.82 | 62.97 | 64.73 | -0.1% (-4.5 to +2.9) | +2.7% (-2.3 to +5.2) |

## Whole suite

Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.

| Comparison | Time saved | 95% interval | First half | Second half |
|---|---:|---:|---:|---:|
| Prior RAPTOR vs prior C | -1.34% | -2.96% to +0.90% | -1.59% | -1.13% |
| RAPTOR vs prior RAPTOR | +1.64% | -0.10% to +3.40% | +1.58% | +2.15% |
| C vs prior C | -2.33% | -3.98% to +0.91% | -1.47% | -1.37% |
| RAPTOR vs prior C | +0.32% | -1.51% to +2.86% | +0.01% | +1.04% |
| RAPTOR vs C | +2.59% | +0.47% to +3.76% | +1.46% | +2.38% |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | Open | Open | +4.7% (-3.0 to +9.5) |
| sqlite-fresh | Open | Open | Open | -0.4% (-4.6 to +15.5) |
| video-base | Open | Open | Open | -1.5% (-9.5 to +3.4) |
| video-fresh | Open | Open | Open | +0.8% (-5.1 to +4.8) |
| gzip-base | Open | Open | Open | -2.2% (-4.7 to +1.4) |
| gzip-fresh | Open | Open | Open | -0.0% (-5.6 to +4.3) |
| fastgzip-base | Open | Open | Open | +4.5% (-1.5 to +9.6) |
| fastgzip-fresh | Open | Open | Open | -1.7% (-9.4 to +5.2) |
| members-base | Open | Open | Open | -0.6% (-8.1 to +6.4) |
| members-fresh | Open | Open | Open | -0.0% (-8.2 to +9.7) |
| video-long | Open | Open | Open | -0.2% (-4.0 to +2.0) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.32 | 6.75 | 1.069× | 42/80 | 1.067× | 1.110× |
| sqlite-fresh | 8.43 | 9.07 | 1.075× | 55/80 | 1.031× | 1.103× |
| video-base | 56.04 | 58.24 | 1.039× | 35/80 | 1.069× | 0.926× |
| video-fresh | 62.42 | 66.03 | 1.058× | 43/80 | 1.004× | 1.106× |
| gzip-base | 46.23 | 46.29 | 1.001× | 43/80 | 0.985× | 1.037× |
| gzip-fresh | 33.00 | 33.83 | 1.025× | 39/80 | 1.002× | 1.028× |
| fastgzip-base | 24.49 | 25.28 | 1.032× | 36/80 | 1.021× | 1.035× |
| fastgzip-fresh | 27.68 | 26.82 | 0.969× | 37/80 | 0.952× | 0.974× |
| members-base | 26.49 | 25.89 | 0.978× | 40/80 | 0.978× | 0.955× |
| members-fresh | 29.92 | 30.62 | 1.023× | 42/80 | 1.017× | 1.010× |
| video-long | 62.97 | 64.73 | 1.028× | 41/80 | 1.045× | 1.003× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 9.32 / 9.39 / 9.47 | 10716 / 10258 / 10980 | 705592 / 705592 / 705592 |
| sqlite-fresh | 12.86 / 12.65 / 12.94 | 12576 / 12500 / 11986 | 705592 / 705592 / 705592 |
| video-base | 90.16 / 90.89 / 90.79 | 43412 / 44566 / 46438 | 24944 / 24944 / 24944 |
| video-fresh | 105.93 / 103.75 / 106.90 | 56580 / 55428 / 55636 | 24944 / 24944 / 24944 |
| gzip-base | 55.18 / 54.83 / 55.83 | 3328 / 3328 / 3328 | 61680 / 61680 / 57584 |
| gzip-fresh | 46.75 / 48.57 / 47.84 | 3328 / 3328 / 3328 | 61680 / 61680 / 57584 |
| fastgzip-base | 40.69 / 40.35 / 39.79 | 12106 / 11404 / 11496 | 45440 / 49536 / 45440 |
| fastgzip-fresh | 43.30 / 41.76 / 42.87 | 15928 / 15582 / 15574 | 45440 / 49536 / 45440 |
| members-base | 47.74 / 48.63 / 47.52 | 12196 / 12196 / 12196 | 24936 / 45400 / 45400 |
| members-fresh | 54.59 / 55.20 / 54.58 | 16216 / 16216 / 16216 | 24936 / 45400 / 45400 |
| video-long | 107.36 / 107.83 / 107.54 | 56254 / 55190 / 56496 | 24944 / 24944 / 24944 |
