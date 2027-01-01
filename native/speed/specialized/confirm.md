# Separate head-to-head rerun

Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.

| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---:|---|
| sqlite-base | 6.28 | 5.72 | -9.81% | -17.61% to +0.95% | -7.39% | -9.57% | Open |
| sqlite-fresh | 8.03 | 7.67 | -4.64% | -18.93% to +2.82% | -3.37% | -5.36% | Open |
| video-base | 44.74 | 47.44 | +5.69% | -6.38% to +16.72% | +4.68% | +8.55% | Open |
| video-fresh | 53.48 | 52.80 | -1.29% | -13.53% to +6.92% | +2.23% | -1.82% | Open |
| gzip-base | 44.97 | 44.22 | -1.69% | -9.24% to +4.23% | -3.36% | +0.56% | Open |
| gzip-fresh | 30.69 | 31.07 | +1.20% | -8.57% to +9.22% | +4.81% | -2.60% | Open |
| fastgzip-base | 19.96 | 20.40 | +2.19% | -6.02% to +9.17% | +9.59% | -12.58% | Open |
| fastgzip-fresh | 21.47 | 23.32 | +7.93% | -2.08% to +17.65% | +14.37% | -0.02% | Open |
| members-base | 21.36 | 21.70 | +1.56% | -7.34% to +10.08% | +1.13% | -5.12% | Open |
| members-fresh | 24.95 | 22.88 | -9.05% | -19.05% to -2.14% | -8.63% | -10.04% | C |
| video-long | 54.87 | 53.38 | -2.78% | -7.31% to +3.86% | +6.39% | -6.86% | Open |
| Suite | 24.70 | 24.50 | -0.84% | -4.25% to +2.09% | +2.09% | -3.92% | Open |
