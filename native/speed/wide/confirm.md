# Separate head-to-head rerun

Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.

| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---:|---|
| sqlite-base | 5.71 | 5.12 | -11.55% | -21.20% to +1.55% | -8.86% | -7.91% | Open |
| sqlite-fresh | 7.21 | 7.29 | +1.11% | -10.56% to +10.30% | -1.23% | +5.47% | Open |
| video-base | 44.94 | 45.47 | +1.16% | -4.47% to +8.64% | +5.12% | +1.83% | Open |
| video-fresh | 49.85 | 49.69 | -0.33% | -7.50% to +7.18% | +1.91% | -0.70% | Open |
| gzip-base | 37.02 | 37.77 | +1.99% | -6.68% to +11.65% | +6.07% | -2.68% | Open |
| gzip-fresh | 25.95 | 25.52 | -1.67% | -15.09% to +6.43% | +5.90% | -11.57% | Open |
| fastgzip-base | 18.21 | 19.01 | +4.19% | -6.29% to +11.10% | +4.42% | +1.18% | Open |
| fastgzip-fresh | 23.10 | 23.28 | +0.76% | -9.62% to +8.44% | -4.29% | +10.61% | Open |
| members-base | 20.58 | 20.89 | +1.49% | -11.78% to +9.70% | +1.91% | +3.31% | Open |
| members-fresh | 22.27 | 21.90 | -1.68% | -13.23% to +6.36% | +2.52% | -10.92% | Open |
| video-long | 48.88 | 49.69 | +1.63% | -3.91% to +8.39% | +2.98% | +4.17% | Open |
| Suite | 22.72 | 22.68 | -0.19% | -3.22% to +2.59% | +1.59% | -0.43% | Open |
