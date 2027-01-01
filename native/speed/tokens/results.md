# Native pipeline measurements

RAPTOR had the lower median on **7** inputs and C on **4**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 445 times and C finished first 435 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 1.0014×. Relative to prior RAPTOR it was 1.0013×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.27 | 6.16 | 6.29 | 6.05 | -0.4% (-6.4 to +9.1) | -3.9% (-11.1 to +7.2) |
| sqlite-fresh | 7.22 | 7.31 | 7.06 | 7.44 | +2.2% (-7.1 to +11.2) | +5.1% (-3.6 to +12.6) |
| video-base | 50.48 | 52.28 | 50.85 | 51.78 | -0.7% (-10.3 to +7.1) | +1.8% (-5.4 to +9.8) |
| video-fresh | 52.65 | 54.16 | 52.07 | 51.83 | +1.1% (-5.0 to +8.2) | -0.5% (-6.7 to +8.9) |
| gzip-base | 46.34 | 49.61 | 49.86 | 50.40 | -7.6% (-13.6 to +7.5) | +1.1% (-4.4 to +15.7) |
| gzip-fresh | 38.89 | 39.81 | 37.85 | 39.11 | +2.7% (-9.3 to +14.9) | +3.2% (-5.0 to +18.4) |
| fastgzip-base | 19.95 | 19.28 | 19.84 | 17.87 | +0.6% (-10.1 to +12.1) | -11.0% (-20.3 to +1.0) |
| fastgzip-fresh | 17.74 | 17.35 | 17.53 | 17.73 | +1.2% (-12.6 to +9.3) | +1.2% (-12.2 to +8.3) |
| members-base | 21.94 | 22.95 | 22.47 | 22.73 | -2.4% (-6.4 to +6.5) | +1.2% (-4.2 to +6.3) |
| members-fresh | 24.15 | 22.84 | 24.26 | 23.63 | -0.4% (-16.8 to +13.1) | -2.7% (-18.4 to +5.2) |
| video-long | 54.48 | 57.26 | 53.35 | 54.45 | +2.1% (-7.9 to +10.9) | +2.0% (-10.1 to +9.2) |

## Whole suite

Positive percentages mean the first build took less time. Ratios use the geometric mean of the eleven case medians. The bootstrap resamples the same full blocks for every input and build.

| Comparison | Time saved | 95% interval | First half | Second half |
|---|---:|---:|---:|---:|
| Prior RAPTOR vs prior C | +1.21% | -2.22% to +4.26% | +3.60% | +0.42% |
| RAPTOR vs prior RAPTOR | -0.13% | -2.80% to +3.25% | -2.18% | +0.28% |
| C vs prior C | +1.22% | -1.77% to +4.24% | +2.04% | +0.97% |
| RAPTOR vs prior C | +1.08% | -1.41% to +4.33% | +1.49% | +0.70% |
| RAPTOR vs C | -0.14% | -2.49% to +2.95% | -0.56% | -0.27% |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | Open | Open | -2.0% (-8.4 to +7.5) |
| sqlite-fresh | Open | Open | Open | +3.4% (-3.8 to +14.1) |
| video-base | Open | Open | Open | +2.7% (-11.0 to +8.3) |
| video-fresh | Open | Open | Open | +3.9% (-3.2 to +10.1) |
| gzip-base | Open | Open | Open | -0.5% (-7.7 to +12.1) |
| gzip-fresh | Open | Open | Open | +4.9% (-8.5 to +17.9) |
| fastgzip-base | Open | Open | Open | -2.9% (-10.3 to +7.8) |
| fastgzip-fresh | Open | Open | Open | -1.0% (-10.6 to +7.6) |
| members-base | Open | Open | Open | +2.1% (-6.6 to +9.8) |
| members-fresh | Open | Open | Open | -6.2% (-18.4 to +5.3) |
| video-long | Open | Open | Open | +6.8% (-1.8 to +16.7) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.29 | 6.05 | 0.963× | 38/80 | 1.058× | 0.974× |
| sqlite-fresh | 7.06 | 7.44 | 1.054× | 46/80 | 0.972× | 1.064× |
| video-base | 50.85 | 51.78 | 1.018× | 42/80 | 1.054× | 1.065× |
| video-fresh | 52.07 | 51.83 | 0.995× | 39/80 | 0.985× | 1.006× |
| gzip-base | 49.86 | 50.40 | 1.011× | 43/80 | 1.031× | 1.010× |
| gzip-fresh | 37.85 | 39.11 | 1.033× | 48/80 | 1.051× | 1.157× |
| fastgzip-base | 19.84 | 17.87 | 0.901× | 32/80 | 0.904× | 0.886× |
| fastgzip-fresh | 17.53 | 17.73 | 1.012× | 42/80 | 0.918× | 1.053× |
| members-base | 22.47 | 22.73 | 1.012× | 38/80 | 1.022× | 0.966× |
| members-fresh | 24.26 | 23.63 | 0.974× | 35/80 | 0.926× | 0.871× |
| video-long | 53.35 | 54.45 | 1.021× | 42/80 | 1.037× | 0.954× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 9.55 / 9.34 / 9.47 | 12504 / 12416 / 11790 | 705592 / 705592 / 705592 |
| sqlite-fresh | 12.65 / 12.58 / 12.84 | 13150 / 13416 / 13748 | 705592 / 705592 / 705592 |
| video-base | 73.25 / 75.08 / 72.17 | 43830 / 42952 / 42904 | 29040 / 29040 / 29040 |
| video-fresh | 85.94 / 85.39 / 88.07 | 55480 / 56256 / 55812 | 29040 / 29040 / 29040 |
| gzip-base | 61.04 / 61.79 / 61.15 | 3328 / 3200 / 3200 | 57576 / 57576 / 57576 |
| gzip-fresh | 55.77 / 57.25 / 55.60 | 3328 / 3200 / 3200 | 57576 / 57576 / 57576 |
| fastgzip-base | 35.09 / 34.35 / 33.72 | 12158 / 12160 / 12152 | 45440 / 45440 / 45440 |
| fastgzip-fresh | 34.39 / 33.52 / 34.39 | 15968 / 15938 / 15960 | 45440 / 45440 / 45440 |
| members-base | 41.51 / 41.18 / 41.89 | 12200 / 12196 / 12196 | 29032 / 29032 / 24936 |
| members-fresh | 47.52 / 46.06 / 45.51 | 16208 / 16216 / 16212 | 29032 / 29032 / 24936 |
| video-long | 85.42 / 84.79 / 87.20 | 57416 / 56880 / 56896 | 29040 / 29040 / 29040 |
