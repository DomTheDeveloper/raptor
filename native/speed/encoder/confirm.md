# Separate head-to-head rerun

Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.

| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---:|---|
| sqlite-base | 4.40 | 4.61 | +4.70% | -2.62% to +10.30% | +4.41% | +2.22% | Open |
| sqlite-fresh | 5.02 | 5.27 | +4.62% | -1.07% to +7.53% | +4.02% | +1.62% | Open |
| video-base | 38.46 | 38.89 | +1.10% | -2.95% to +3.81% | +0.05% | +0.87% | Open |
| video-fresh | 40.53 | 40.45 | -0.18% | -7.52% to +5.12% | +0.50% | -0.00% | Open |
| gzip-base | 33.35 | 34.39 | +3.05% | -0.25% to +8.25% | +1.42% | +4.75% | Open |
| gzip-fresh | 23.31 | 23.55 | +0.99% | -9.70% to +5.33% | -2.06% | -3.02% | Open |
| fastgzip-base | 15.90 | 16.02 | +0.72% | -7.25% to +5.54% | -2.16% | +1.95% | Open |
| fastgzip-fresh | 17.30 | 17.68 | +2.15% | -5.32% to +10.07% | +2.06% | -2.54% | Open |
| members-base | 17.58 | 18.53 | +5.13% | -3.68% to +8.93% | +2.37% | +1.00% | Open |
| members-fresh | 19.05 | 20.27 | +6.04% | +1.13% to +10.77% | +3.67% | +8.46% | RAPTOR |
| video-long | 39.96 | 39.53 | -1.08% | -9.01% to +5.12% | +0.90% | -0.29% | Open |
| Suite | 18.71 | 19.19 | +2.50% | -0.03% to +3.49% | +1.40% | +1.42% | Open |
