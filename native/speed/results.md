# Native pipeline measurements

Median elapsed milliseconds from process launch through exit. Positive percentages mean RAPTOR took less time. The comparison with C uses the current manual kernel and the same runtime.

| Input | Prior RAPTOR | Prior C | RAPTOR | C | Time saved vs prior RAPTOR (95% CI) | Time saved vs C (95% CI) |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 12.98 | 13.93 | 13.51 | 15.92 | -4.1% (-38.6 to +13.5) | +15.2% (-16.7 to +33.6) |
| sqlite-fresh | 17.82 | 19.09 | 17.16 | 19.96 | +3.7% (-19.0 to +24.5) | +14.0% (-52.6 to +30.7) |
| video-base | 161.56 | 149.37 | 130.40 | 137.66 | +19.3% (-1.0 to +29.4) | +5.3% (-18.4 to +19.3) |
| video-fresh | 174.76 | 174.68 | 138.93 | 150.48 | +20.5% (+7.9 to +27.4) | +7.7% (-3.7 to +24.7) |
| gzip-base | 185.08 | 189.62 | 170.97 | 165.62 | +7.6% (-1.2 to +18.7) | -3.2% (-11.2 to +14.8) |
| gzip-fresh | 145.35 | 145.53 | 129.09 | 129.65 | +11.2% (+1.0 to +20.6) | +0.4% (-11.0 to +8.8) |
| fastgzip-base | 104.75 | 90.04 | 95.40 | 89.80 | +8.9% (-16.1 to +25.9) | -6.2% (-20.9 to +2.8) |
| fastgzip-fresh | 113.41 | 104.95 | 108.19 | 108.25 | +4.6% (-11.3 to +25.4) | +0.1% (-19.9 to +19.4) |
| members-base | 89.99 | 91.13 | 68.80 | 66.53 | +23.5% (+0.9 to +34.4) | -3.4% (-31.5 to +8.9) |
| members-fresh | 112.51 | 102.58 | 75.14 | 74.97 | +33.2% (+24.2 to +45.9) | -0.2% (-9.8 to +17.9) |
| video-long | 368.70 | 322.59 | 256.51 | 243.09 | +30.4% (+9.8 to +44.3) | -5.5% (-30.7 to +12.6) |

## Resource costs

Each cell shows prior RAPTOR, current RAPTOR and current C in that order. CPU time includes all threads.

| Input | Median CPU ms | Median peak KiB | Executable bytes |
|---|---:|---:|---:|
| sqlite-base | 6.53 / 6.77 / 7.13 | 5784 / 5784 / 5790 | 697336 / 697336 / 697336 |
| sqlite-fresh | 9.01 / 8.76 / 8.14 | 7582 / 7580 / 7578 | 697336 / 697336 / 697336 |
| video-base | 70.99 / 84.62 / 84.86 | 33832 / 50816 / 50688 | 16776 / 20968 / 20968 |
| video-fresh | 78.83 / 103.02 / 113.23 | 33404 / 65920 / 65920 | 16776 / 20968 / 20968 |
| gzip-base | 78.75 / 80.16 / 82.83 | 1152 / 3072 / 3072 | 8336 / 16616 / 16616 |
| gzip-fresh | 67.25 / 67.64 / 69.45 | 1152 / 3072 / 3072 | 8336 / 16616 / 16616 |
| fastgzip-base | 45.49 / 44.29 / 41.60 | 11172 / 11172 / 11168 | 8424 / 8424 / 12520 |
| fastgzip-fresh | 51.62 / 48.59 / 52.11 | 14624 / 14624 / 14624 | 8424 / 8424 / 12520 |
| members-base | 40.41 / 48.61 / 47.57 | 1536 / 10112 / 10112 | 8336 / 16672 / 16672 |
| members-fresh | 49.54 / 53.10 / 55.86 | 1408 / 13846 / 13848 | 8336 / 16672 / 16672 |
| video-long | 160.93 / 204.40 / 196.76 | 33404 / 82432 / 82432 | 16776 / 20968 / 20968 |
