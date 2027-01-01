# Native pipeline measurements

RAPTOR had the lower median on **6** inputs and C on **5**. The 95% intervals included zero on **11 of 11** inputs.

Across 880 matched pairs, RAPTOR finished first 446 times and C finished first 434 times. Exact ties numbered 0.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 1.0100×. Relative to prior RAPTOR it was 0.9233×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 8.46 | 8.69 | 7.07 | 7.08 | +16.5% (+2.1 to +26.1) | +0.1% (-7.3 to +11.2) |
| sqlite-fresh | 11.81 | 11.78 | 9.80 | 9.19 | +17.0% (+9.3 to +31.6) | -6.5% (-20.9 to +11.2) |
| video-base | 69.34 | 72.91 | 71.33 | 71.55 | -2.9% (-13.4 to +7.6) | +0.3% (-7.0 to +9.6) |
| video-fresh | 69.87 | 70.39 | 71.08 | 73.19 | -1.7% (-13.8 to +5.5) | +2.9% (-12.7 to +11.7) |
| gzip-base | 83.22 | 87.33 | 80.03 | 80.66 | +3.8% (-2.4 to +11.0) | +0.8% (-6.3 to +7.2) |
| gzip-fresh | 69.24 | 68.06 | 71.01 | 68.11 | -2.5% (-13.1 to +11.3) | -4.2% (-9.0 to +6.7) |
| fastgzip-base | 38.71 | 36.84 | 37.96 | 37.12 | +1.9% (-9.2 to +9.5) | -2.3% (-16.2 to +10.1) |
| fastgzip-fresh | 40.45 | 41.43 | 38.67 | 40.59 | +4.4% (-12.9 to +14.3) | +4.7% (-8.8 to +14.5) |
| members-base | 27.29 | 25.95 | 27.88 | 26.46 | -2.2% (-9.8 to +4.2) | -5.4% (-20.1 to +14.3) |
| members-fresh | 32.59 | 32.50 | 32.37 | 31.71 | +0.7% (-12.0 to +10.6) | -2.1% (-14.5 to +9.6) |
| video-long | 119.18 | 119.75 | 72.77 | 72.85 | +38.9% (+32.6 to +44.5) | +0.1% (-8.7 to +9.8) |

## Repeatability against both C builds

A lead requires a lower median in each half and a 95% block bootstrap interval strictly on that side of zero. Open means neither direction cleared both tests. Percentages give the share of elapsed time saved by RAPTOR.

| Input | Before vs prior C | Now vs prior C | Now vs current C | Time saved now vs prior C (95% CI) |
|---|---|---|---|---:|
| sqlite-base | Open | RAPTOR | Open | +18.7% (+8.8 to +29.4) |
| sqlite-fresh | Open | RAPTOR | Open | +16.8% (+4.5 to +30.4) |
| video-base | Open | Open | Open | +2.2% (-7.2 to +9.5) |
| video-fresh | Open | Open | Open | -1.0% (-11.1 to +8.5) |
| gzip-base | Open | Open | Open | +8.4% (-0.4 to +17.1) |
| gzip-fresh | Open | Open | Open | -4.3% (-13.6 to +7.9) |
| fastgzip-base | Open | Open | Open | -3.1% (-9.4 to +5.2) |
| fastgzip-fresh | Open | Open | Open | +6.7% (-9.1 to +16.2) |
| members-base | Open | Open | Open | -7.4% (-16.4 to +4.6) |
| members-fresh | Open | Open | Open | +0.4% (-9.6 to +10.4) |
| video-long | Open | RAPTOR | Open | +39.2% (+34.2 to +44.3) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 7.07 | 7.08 | 1.001× | 38/80 | 0.978× | 1.103× |
| sqlite-fresh | 9.80 | 9.19 | 0.939× | 41/80 | 1.139× | 0.916× |
| video-base | 71.33 | 71.55 | 1.003× | 53/80 | 1.000× | 1.057× |
| video-fresh | 71.08 | 73.19 | 1.030× | 40/80 | 0.871× | 1.083× |
| gzip-base | 80.03 | 80.66 | 1.008× | 37/80 | 1.038× | 1.047× |
| gzip-fresh | 71.01 | 68.11 | 0.959× | 38/80 | 0.979× | 0.945× |
| fastgzip-base | 37.96 | 37.12 | 0.978× | 41/80 | 0.934× | 1.127× |
| fastgzip-fresh | 38.67 | 40.59 | 1.049× | 42/80 | 0.999× | 1.136× |
| members-base | 27.88 | 26.46 | 0.949× | 42/80 | 0.903× | 1.067× |
| members-fresh | 32.37 | 31.71 | 0.980× | 37/80 | 1.075× | 0.966× |
| video-long | 72.77 | 72.85 | 1.001× | 37/80 | 1.003× | 1.033× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 7.53 / 9.34 / 9.16 | 5592 / 12152 / 11174 | 697336 / 705592 / 705592 |
| sqlite-fresh | 10.52 / 12.77 / 12.69 | 5624 / 12634 / 12824 | 697336 / 705592 / 705592 |
| video-base | 66.59 / 65.97 / 67.48 | 50896 / 52112 / 52116 | 20984 / 21000 / 21000 |
| video-fresh | 77.64 / 77.56 / 77.63 | 66024 / 66218 / 66202 | 20984 / 21000 / 21000 |
| gzip-base | 75.80 / 74.82 / 75.99 | 3200 / 3200 / 3200 | 16624 / 16624 / 16624 |
| gzip-fresh | 66.52 / 66.59 / 67.18 | 3200 / 3200 / 3200 | 16624 / 16624 / 16624 |
| fastgzip-base | 55.37 / 58.27 / 57.07 | 11800 / 12180 / 12180 | 16744 / 16744 / 16744 |
| fastgzip-fresh | 56.41 / 60.90 / 60.49 | 15250 / 15384 / 15504 | 16744 / 16744 / 16744 |
| members-base | 39.64 / 40.74 / 40.67 | 11920 / 11962 / 11924 | 16688 / 16712 / 16712 |
| members-fresh | 46.30 / 47.21 / 46.18 | 15248 / 15372 / 15368 | 16688 / 16712 / 16712 |
| video-long | 151.05 / 80.26 / 80.26 | 66198 / 66434 / 66432 | 20984 / 21000 / 21000 |
