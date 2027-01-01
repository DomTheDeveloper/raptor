# Separate head-to-head rerun

Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.

| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---:|---|
| sqlite-base | 4.67 | 5.01 | +6.83% | -5.71% to +15.86% | -1.10% | +14.66% | Open |
| sqlite-fresh | 6.18 | 6.53 | +5.42% | -10.40% to +18.53% | -9.88% | -2.49% | Open |
| video-base | 38.85 | 42.27 | +8.10% | -1.80% to +17.71% | +7.90% | +6.80% | Open |
| video-fresh | 44.05 | 44.28 | +0.52% | -13.88% to +8.02% | -7.61% | +6.75% | Open |
| gzip-base | 37.75 | 40.92 | +7.75% | -4.15% to +22.37% | +5.03% | +16.19% | Open |
| gzip-fresh | 29.58 | 27.59 | -7.19% | -39.81% to +16.55% | -11.67% | -9.93% | Open |
| fastgzip-base | 14.09 | 14.84 | +5.08% | -5.85% to +17.68% | +5.37% | +8.70% | Open |
| fastgzip-fresh | 15.95 | 14.89 | -7.15% | -18.92% to +8.90% | -6.12% | -1.16% | Open |
| members-base | 16.05 | 16.55 | +3.03% | -22.62% to +11.17% | -0.45% | -13.48% | Open |
| members-fresh | 17.68 | 18.02 | +1.90% | -22.21% to +11.56% | -0.72% | +5.94% | Open |
| video-long | 39.17 | 40.03 | +2.15% | -9.53% to +12.28% | +1.08% | +3.75% | Open |
| Suite | 19.29 | 19.79 | +2.53% | -2.99% to +6.09% | -1.46% | +3.65% | Open |
