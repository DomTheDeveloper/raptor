# Native pipeline measurements

RAPTOR had the lower median on **4** inputs and C on **7**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 433 times and C finished first 447 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 1.0024×. Relative to prior RAPTOR it was 0.9609×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 5.74 | 5.54 | 5.66 | 5.52 | +1.4% (-11.9 to +6.9) | -2.6% (-17.2 to +6.8) |
| sqlite-fresh | 6.63 | 6.59 | 6.60 | 6.62 | +0.4% (-5.3 to +10.2) | +0.3% (-10.2 to +7.3) |
| video-base | 46.22 | 45.79 | 47.86 | 47.25 | -3.5% (-9.8 to +8.2) | -1.3% (-9.5 to +7.8) |
| video-fresh | 55.74 | 51.72 | 52.16 | 52.04 | +6.4% (-1.4 to +12.5) | -0.2% (-6.9 to +8.5) |
| gzip-base | 49.03 | 45.49 | 41.37 | 39.52 | +15.6% (+1.2 to +22.3) | -4.7% (-17.7 to +2.8) |
| gzip-fresh | 36.66 | 34.99 | 32.09 | 33.85 | +12.5% (+0.5 to +19.4) | +5.2% (-9.5 to +16.3) |
| fastgzip-base | 20.58 | 19.10 | 19.41 | 19.35 | +5.7% (-8.1 to +13.5) | -0.3% (-10.7 to +10.2) |
| fastgzip-fresh | 20.72 | 21.54 | 19.43 | 20.32 | +6.3% (-2.6 to +14.0) | +4.4% (-1.1 to +12.2) |
| members-base | 20.69 | 21.19 | 21.46 | 21.10 | -3.7% (-10.6 to +8.3) | -1.7% (-9.3 to +3.8) |
| members-fresh | 23.93 | 23.93 | 24.60 | 23.37 | -2.8% (-7.4 to +5.3) | -5.3% (-9.8 to +3.9) |
| video-long | 52.35 | 51.46 | 50.96 | 52.57 | +2.6% (-4.4 to +10.6) | +3.0% (-1.5 to +9.6) |

## Whole suite

Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.

| Comparison | Time saved | 95% interval | First half | Second half |
|---|---:|---:|---:|---:|
| Prior RAPTOR vs prior C | -2.56% | -5.52% to +1.73% | -2.16% | -2.72% |
| RAPTOR vs prior RAPTOR | +3.91% | +1.43% to +6.04% | +3.06% | +4.64% |
| C vs prior C | +1.68% | -0.98% to +4.51% | +1.82% | +1.75% |
| RAPTOR vs prior C | +1.45% | -1.47% to +4.60% | +0.97% | +2.05% |
| RAPTOR vs C | -0.24% | -2.58% to +2.35% | -0.87% | +0.30% |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | Open | Open | -2.3% (-13.3 to +6.6) |
| sqlite-fresh | Open | Open | Open | -0.2% (-9.3 to +9.7) |
| video-base | Open | Open | Open | -4.5% (-11.0 to +5.3) |
| video-fresh | Open | Open | Open | -0.8% (-6.1 to +8.5) |
| gzip-base | Open | Open | Open | +9.1% (-5.6 to +15.4) |
| gzip-fresh | Open | Open | Open | +8.3% (-9.7 to +20.1) |
| fastgzip-base | Open | Open | Open | -1.6% (-13.9 to +10.3) |
| fastgzip-fresh | Open | Open | Open | +9.8% (-2.0 to +16.8) |
| members-base | Open | Open | Open | -1.3% (-12.9 to +12.3) |
| members-fresh | Open | Open | Open | -2.8% (-10.8 to +6.6) |
| video-long | Open | Open | Open | +1.0% (-5.2 to +9.9) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 5.66 | 5.52 | 0.974× | 40/80 | 0.960× | 0.949× |
| sqlite-fresh | 6.60 | 6.62 | 1.003× | 39/80 | 0.977× | 0.996× |
| video-base | 47.86 | 47.25 | 0.987× | 42/80 | 0.977× | 1.008× |
| video-fresh | 52.16 | 52.04 | 0.998× | 34/80 | 1.006× | 1.038× |
| gzip-base | 41.37 | 39.52 | 0.955× | 35/80 | 0.921× | 0.977× |
| gzip-fresh | 32.09 | 33.85 | 1.055× | 42/80 | 1.053× | 0.976× |
| fastgzip-base | 19.41 | 19.35 | 0.997× | 34/80 | 0.953× | 1.099× |
| fastgzip-fresh | 19.43 | 20.32 | 1.046× | 44/80 | 1.047× | 1.031× |
| members-base | 21.46 | 21.10 | 0.983× | 42/80 | 0.987× | 0.970× |
| members-fresh | 24.60 | 23.37 | 0.950× | 39/80 | 0.968× | 0.996× |
| video-long | 50.96 | 52.57 | 1.031× | 42/80 | 1.066× | 1.002× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 9.95 / 10.24 / 10.14 | 13770 / 14048 / 13686 | 705592 / 705592 / 705592 |
| sqlite-fresh | 13.42 / 13.16 / 13.21 | 14402 / 14158 / 14510 | 705592 / 705592 / 705592 |
| video-base | 90.37 / 87.78 / 89.08 | 44024 / 44020 / 45552 | 29040 / 29040 / 29040 |
| video-fresh | 105.96 / 104.08 / 103.61 | 56370 / 55996 / 56944 | 29040 / 29040 / 29040 |
| gzip-base | 67.24 / 58.09 / 59.01 | 3200 / 3200 / 3200 | 57576 / 57576 / 57576 |
| gzip-fresh | 59.08 / 53.12 / 52.80 | 3200 / 3200 / 3200 | 57576 / 57576 / 57576 |
| fastgzip-base | 39.13 / 38.94 / 38.84 | 12142 / 12146 / 12142 | 45440 / 45440 / 45440 |
| fastgzip-fresh | 39.57 / 38.43 / 39.58 | 15928 / 15952 / 15928 | 45440 / 45440 / 45440 |
| members-base | 46.69 / 46.38 / 45.46 | 12196 / 12196 / 12196 | 29032 / 29032 / 24936 |
| members-fresh | 54.38 / 52.84 / 53.55 | 16094 / 16124 / 16154 | 29032 / 29032 / 24936 |
| video-long | 106.41 / 103.68 / 107.44 | 57250 / 57368 / 57066 | 29040 / 29040 / 29040 |
