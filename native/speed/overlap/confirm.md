# Separate head-to-head rerun

Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.

| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---:|---|
| sqlite-base | 8.27 | 7.77 | -6.47% | -22.81% to +7.41% | -3.94% | -2.52% | Open |
| sqlite-fresh | 10.90 | 10.11 | -7.78% | -20.38% to +10.48% | +7.02% | -0.95% | Open |
| video-base | 61.71 | 61.26 | -0.74% | -14.55% to +7.17% | +4.99% | +1.75% | Open |
| video-fresh | 64.93 | 65.09 | +0.24% | -8.41% to +6.65% | -0.99% | +2.16% | Open |
| gzip-base | 60.73 | 61.32 | +0.96% | -8.97% to +15.07% | -1.06% | +17.74% | Open |
| gzip-fresh | 48.56 | 44.22 | -9.82% | -19.64% to +2.31% | -14.43% | -5.20% | Open |
| fastgzip-base | 27.81 | 26.91 | -3.35% | -20.30% to +7.60% | +0.08% | -2.69% | Open |
| fastgzip-fresh | 25.97 | 27.72 | +6.30% | -3.15% to +15.27% | +3.08% | +3.31% | Open |
| members-base | 30.63 | 29.97 | -2.22% | -18.77% to +7.52% | +3.11% | -14.88% | Open |
| members-fresh | 30.47 | 31.28 | +2.58% | -8.80% to +13.48% | -4.54% | -2.56% | Open |
| video-long | 67.22 | 70.38 | +4.49% | -5.04% to +10.93% | +2.22% | +7.03% | Open |
| Suite | 32.86 | 32.43 | -1.32% | -4.73% to +2.61% | -0.26% | +0.60% | Open |
