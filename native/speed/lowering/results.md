# Native pipeline measurements

RAPTOR had the lower median on **6** inputs and C on **5**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 442 times and C finished first 438 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 1.0025×. Relative to prior RAPTOR it was 0.8770×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.18 | 6.04 | 6.06 | 5.86 | +1.9% (-7.6 to +10.1) | -3.3% (-9.2 to +7.7) |
| sqlite-fresh | 7.87 | 8.16 | 8.11 | 7.48 | -3.0% (-13.9 to +5.6) | -8.4% (-18.7 to +8.9) |
| video-base | 59.36 | 58.02 | 56.36 | 56.69 | +5.1% (-5.2 to +10.8) | +0.6% (-8.3 to +6.2) |
| video-fresh | 61.25 | 59.76 | 59.93 | 59.96 | +2.2% (-4.5 to +8.9) | +0.1% (-5.3 to +5.3) |
| gzip-base | 76.13 | 77.42 | 61.81 | 60.68 | +18.8% (+12.2 to +23.5) | -1.9% (-9.6 to +7.8) |
| gzip-fresh | 53.49 | 57.73 | 46.99 | 46.74 | +12.2% (+7.4 to +26.3) | -0.6% (-11.7 to +5.3) |
| fastgzip-base | 30.51 | 31.43 | 19.33 | 19.89 | +36.6% (+30.8 to +41.0) | +2.8% (-6.8 to +10.0) |
| fastgzip-fresh | 35.41 | 34.43 | 20.52 | 20.73 | +42.1% (+34.1 to +45.7) | +1.0% (-8.2 to +8.3) |
| members-base | 19.79 | 23.13 | 20.28 | 21.16 | -2.5% (-15.2 to +7.4) | +4.2% (-4.7 to +16.5) |
| members-fresh | 25.18 | 25.26 | 23.89 | 22.93 | +5.1% (-1.9 to +16.9) | -4.2% (-9.2 to +8.2) |
| video-long | 62.54 | 61.99 | 61.76 | 65.71 | +1.2% (-14.6 to +6.2) | +6.0% (-10.9 to +10.3) |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | Open | Open | -0.3% (-12.5 to +6.1) |
| sqlite-fresh | Open | Open | Open | +0.7% (-10.8 to +11.3) |
| video-base | Open | Open | Open | +2.9% (-8.1 to +7.1) |
| video-fresh | Open | Open | Open | -0.3% (-7.8 to +5.2) |
| gzip-base | Open | RAPTOR | Open | +20.2% (+14.3 to +24.3) |
| gzip-fresh | Open | RAPTOR | Open | +18.6% (+11.9 to +25.8) |
| fastgzip-base | Open | RAPTOR | Open | +38.5% (+32.5 to +42.0) |
| fastgzip-fresh | Open | RAPTOR | Open | +40.4% (+36.0 to +44.2) |
| members-base | Open | Open | Open | +12.3% (-3.3 to +19.2) |
| members-fresh | Open | Open | Open | +5.4% (-0.3 to +16.6) |
| video-long | Open | Open | Open | +0.4% (-16.3 to +4.8) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.06 | 5.86 | 0.968× | 46/80 | 1.017× | 0.988× |
| sqlite-fresh | 8.11 | 7.48 | 0.923× | 44/80 | 0.942× | 1.146× |
| video-base | 56.36 | 56.69 | 1.006× | 35/80 | 1.022× | 0.998× |
| video-fresh | 59.93 | 59.96 | 1.001× | 39/80 | 1.001× | 1.058× |
| gzip-base | 61.81 | 60.68 | 0.982× | 42/80 | 0.988× | 1.041× |
| gzip-fresh | 46.99 | 46.74 | 0.995× | 37/80 | 0.943× | 1.044× |
| fastgzip-base | 19.33 | 19.89 | 1.029× | 37/80 | 0.982× | 1.016× |
| fastgzip-fresh | 20.52 | 20.73 | 1.010× | 36/80 | 1.010× | 0.930× |
| members-base | 20.28 | 21.16 | 1.044× | 43/80 | 1.064× | 1.032× |
| members-fresh | 23.89 | 22.93 | 0.960× | 43/80 | 1.043× | 0.926× |
| video-long | 61.76 | 65.71 | 1.064× | 40/80 | 1.022× | 0.926× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 9.21 / 9.22 / 9.27 | 11920 / 11570 / 11998 | 705592 / 705592 / 705592 |
| sqlite-fresh | 12.79 / 12.57 / 12.74 | 13136 / 13746 / 13208 | 705592 / 705592 / 705592 |
| video-base | 70.15 / 67.30 / 68.19 | 52112 / 52116 / 52112 | 21000 / 21000 / 21000 |
| video-fresh | 77.78 / 77.50 / 77.59 | 66212 / 66298 / 66228 | 21000 / 21000 / 21000 |
| gzip-base | 75.49 / 64.91 / 64.94 | 3200 / 3072 / 3072 | 16624 / 53480 / 53480 |
| gzip-fresh | 66.99 / 58.69 / 55.74 | 3200 / 3072 / 3072 | 16624 / 53480 / 53480 |
| fastgzip-base | 58.77 / 34.40 / 33.69 | 12180 / 11878 / 11924 | 16744 / 33136 / 33136 |
| fastgzip-fresh | 62.35 / 32.93 / 32.42 | 15384 / 15128 / 15124 | 16744 / 33136 / 33136 |
| members-base | 38.84 / 39.31 / 38.99 | 12044 / 12196 / 12196 | 16712 / 24936 / 24936 |
| members-fresh | 48.39 / 47.05 / 47.77 | 15248 / 16154 / 16210 | 16712 / 24936 / 24936 |
| video-long | 81.69 / 81.82 / 80.90 | 66432 / 66432 / 66432 | 21000 / 21000 / 21000 |
