# Native pipeline measurements

RAPTOR had the lower median on **7** inputs and C on **4**. The 95% intervals included zero on **11 of 11** inputs.

Across 440 matched pairs, RAPTOR finished first 214 times and C finished first 225 times. Exact ties numbered 1.

The geometric mean of RAPTOR elapsed time divided by C elapsed time was 1.0013×. Relative to prior RAPTOR it was 0.8448×. Each input receives equal weight.

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.00 | 6.01 | 6.06 | 6.08 | -1.1% (-8.0 to +2.0) | +0.2% (-6.2 to +4.8) |
| sqlite-fresh | 9.29 | 9.52 | 9.18 | 9.14 | +1.2% (-11.2 to +14.0) | -0.4% (-9.0 to +5.1) |
| video-base | 51.75 | 56.25 | 45.97 | 46.17 | +11.2% (+6.6 to +21.3) | +0.4% (-5.1 to +10.0) |
| video-fresh | 54.06 | 53.93 | 48.47 | 49.38 | +10.3% (+2.8 to +17.4) | +1.8% (-10.1 to +9.0) |
| gzip-base | 65.93 | 66.13 | 64.01 | 64.72 | +2.9% (+0.2 to +5.0) | +1.1% (-2.1 to +4.7) |
| gzip-fresh | 52.13 | 52.29 | 48.82 | 48.90 | +6.4% (+3.3 to +8.0) | +0.2% (-1.7 to +4.1) |
| fastgzip-base | 37.07 | 36.94 | 29.50 | 28.17 | +20.4% (+12.7 to +29.2) | -4.7% (-13.4 to +3.8) |
| fastgzip-fresh | 43.88 | 42.64 | 28.37 | 28.73 | +35.3% (+25.8 to +39.9) | +1.2% (-8.6 to +7.6) |
| members-base | 23.43 | 23.55 | 17.02 | 17.65 | +27.3% (+10.5 to +29.9) | +3.6% (-3.9 to +11.0) |
| members-fresh | 29.33 | 30.58 | 21.94 | 21.14 | +25.2% (+20.2 to +30.5) | -3.8% (-10.7 to +1.9) |
| video-long | 94.16 | 99.88 | 72.76 | 71.83 | +22.7% (+10.7 to +27.5) | -1.3% (-14.8 to +4.2) |

## Direct RAPTOR and C comparison

C time divided by RAPTOR time gives the speed ratio. Values above 1 favor RAPTOR. Rounds count how often RAPTOR finished first in a matched pair. The two halves use disjoint rounds.

| Input | RAPTOR ms | C ms | Speed ratio | Faster rounds | First half | Second half |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 6.06 | 6.08 | 1.002× | 20/40 | 0.998× | 0.994× |
| sqlite-fresh | 9.18 | 9.14 | 0.996× | 21/40 | 1.010× | 1.010× |
| video-base | 45.97 | 46.17 | 1.004× | 21/40 | 1.041× | 0.985× |
| video-fresh | 48.47 | 49.38 | 1.019× | 18/40 | 1.040× | 0.985× |
| gzip-base | 64.01 | 64.72 | 1.011× | 18/40 | 0.996× | 1.004× |
| gzip-fresh | 48.82 | 48.90 | 1.002× | 20/40 | 1.015× | 0.988× |
| fastgzip-base | 29.50 | 28.17 | 0.955× | 17/40 | 0.970× | 0.933× |
| fastgzip-fresh | 28.37 | 28.73 | 1.013× | 20/40 | 0.968× | 0.982× |
| members-base | 17.02 | 17.65 | 1.037× | 25/40 | 0.985× | 1.039× |
| members-fresh | 21.94 | 21.14 | 0.963× | 17/40 | 0.992× | 0.985× |
| video-long | 72.76 | 71.83 | 0.987× | 17/40 | 0.941× | 0.974× |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 5.89 / 5.94 / 5.98 | 5592 / 5592 / 5618 | 697336 / 697336 / 697336 |
| sqlite-fresh | 9.22 / 9.12 / 9.09 | 5624 / 5616 / 5618 | 697336 / 697336 / 697336 |
| video-base | 70.23 / 60.98 / 60.55 | 50816 / 50896 / 50838 | 20968 / 20984 / 20984 |
| video-fresh | 85.58 / 73.43 / 73.13 | 65920 / 65896 / 65900 | 20968 / 20984 / 20984 |
| gzip-base | 72.22 / 71.01 / 72.31 | 2944 / 3200 / 3200 | 16616 / 16624 / 16624 |
| gzip-fresh | 66.09 / 64.43 / 64.02 | 2944 / 3200 / 3200 | 16616 / 16624 / 16624 |
| fastgzip-base | 36.82 / 52.35 / 51.78 | 11172 / 11796 / 11796 | 8424 / 16744 / 16744 |
| fastgzip-fresh | 42.80 / 53.60 / 53.10 | 14624 / 15128 / 15128 | 8424 / 16744 / 16744 |
| members-base | 40.03 / 37.97 / 37.86 | 10112 / 11982 / 11920 | 16672 / 16688 / 16688 |
| members-fresh | 48.61 / 46.80 / 46.05 | 13824 / 15244 / 15244 | 16672 / 16688 / 16688 |
| video-long | 161.87 / 143.60 / 143.34 | 82432 / 66152 / 66152 | 20968 / 20984 / 20984 |
