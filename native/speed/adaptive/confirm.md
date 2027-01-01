# Separate head-to-head rerun

Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.

| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---:|---|
| sqlite-base | 4.41 | 4.51 | +2.19% | -4.17% to +10.23% | +2.57% | +2.58% | Open |
| sqlite-fresh | 6.44 | 6.61 | +2.57% | -5.66% to +6.82% | +2.12% | -3.37% | Open |
| video-base | 36.51 | 35.93 | -1.60% | -4.41% to +0.46% | -2.20% | -0.57% | Open |
| video-fresh | 43.97 | 43.94 | -0.08% | -6.41% to +6.14% | +1.01% | +0.92% | Open |
| gzip-base | 34.92 | 37.10 | +5.88% | +0.31% to +9.98% | +7.36% | +3.52% | RAPTOR |
| gzip-fresh | 24.71 | 25.16 | +1.77% | -7.31% to +12.70% | +3.31% | -5.46% | Open |
| fastgzip-base | 13.55 | 13.50 | -0.36% | -4.10% to +5.05% | -1.55% | +8.43% | Open |
| fastgzip-fresh | 13.96 | 14.32 | +2.48% | -2.49% to +9.03% | +7.59% | +0.65% | Open |
| members-base | 16.34 | 16.26 | -0.48% | -8.08% to +3.50% | +1.00% | -7.83% | Open |
| members-fresh | 18.16 | 17.97 | -1.03% | -4.95% to +5.31% | +1.21% | +1.34% | Open |
| video-long | 44.95 | 44.80 | -0.34% | -4.26% to +5.38% | +0.29% | -0.37% | Open |
| Suite | 18.73 | 18.92 | +1.02% | -0.67% to +3.13% | +2.11% | +0.07% | Open |
