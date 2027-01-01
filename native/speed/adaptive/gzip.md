# Gzip elapsed time and CPU cost

Each entry gives median milliseconds. Positive savings favor the new build. Parentheses give the 95% interval from 5,000 paired resamples of four-round blocks. CPU time sums all threads. The scale experiment has only six blocks per input, so treat its intervals as exploratory.

## RAPTOR before and after

| Input | Metric | Before | After | Updated C | Saved vs before |
|---|---|---:|---:|---:|---:|
| base | Wall | 49.03 | 41.37 | 39.52 | +15.6% (+1.3 to +21.7) |
| base | CPU | 67.24 | 58.09 | 59.01 | +13.6% (+9.6 to +15.8) |
| fresh | Wall | 36.66 | 32.09 | 33.85 | +12.5% (+0.9 to +19.4) |
| fresh | CPU | 59.08 | 53.12 | 52.80 | +10.1% (+7.9 to +13.3) |
| frames | Wall | 65.80 | 57.61 | 58.28 | +12.4% (-0.2 to +16.8) |
| frames | CPU | 116.46 | 107.44 | 107.98 | +7.7% (-0.1 to +9.9) |
| pages | Wall | 133.77 | 130.07 | 137.18 | +2.8% (-8.4 to +9.1) |
| pages | CPU | 200.69 | 186.16 | 191.20 | +7.2% (+4.4 to +10.2) |

## Hand-tuned C with the two changes separated

The two end columns of timings reproduce the primary C executables by SHA-256. Adaptive alone links the new scheduling code to the prior bit writer. Packed alone fixes the output in contiguous order. Each variant ran 40 times per input. Compare within this experiment because it ran separately from the main test.

| Input | Metric | Prior | Adaptive alone | Packed alone | Both | Both vs prior |
|---|---|---:|---:|---:|---:|---:|
| base | Wall | 45.88 | 49.61 | 46.48 | 45.13 | +1.6% (-7.6 to +11.9) |
| base | CPU | 63.29 | 63.42 | 56.60 | 55.78 | +11.9% (+9.2 to +13.2) |
| fresh | Wall | 40.43 | 38.97 | 36.03 | 37.05 | +8.4% (-6.2 to +13.8) |
| fresh | CPU | 58.37 | 56.58 | 53.93 | 52.78 | +9.6% (+6.5 to +13.8) |
| frames | Wall | 69.42 | 70.60 | 68.94 | 68.93 | +0.7% (-12.0 to +11.9) |
| frames | CPU | 121.00 | 119.68 | 113.70 | 115.69 | +4.4% (-1.9 to +6.7) |
| pages | Wall | 166.16 | 160.59 | 155.17 | 155.92 | +6.2% (+2.4 to +9.9) |
| pages | CPU | 190.80 | 196.08 | 182.25 | 185.71 | +2.7% (-1.4 to +9.1) |
