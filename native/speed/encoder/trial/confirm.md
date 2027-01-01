# Separate head-to-head rerun

Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.

| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---:|---|
| sqlite-base | 7.10 | 6.71 | -5.85% | -12.95% to +3.65% | +0.11% | -1.64% | Open |
| sqlite-fresh | 9.32 | 9.23 | -1.02% | -11.93% to +8.13% | -5.56% | +1.12% | Open |
| video-base | 57.58 | 58.56 | +1.67% | -3.55% to +5.53% | +1.97% | -5.19% | Open |
| video-fresh | 66.11 | 67.74 | +2.40% | -5.17% to +8.08% | -3.20% | +4.96% | Open |
| gzip-base | 46.34 | 45.23 | -2.46% | -9.22% to +4.44% | -4.63% | -4.27% | Open |
| gzip-fresh | 34.92 | 35.23 | +0.88% | -4.85% to +7.92% | -0.87% | +8.03% | Open |
| fastgzip-base | 25.49 | 26.04 | +2.13% | -7.51% to +9.75% | +3.36% | -2.15% | Open |
| fastgzip-fresh | 27.22 | 28.01 | +2.80% | -4.01% to +10.74% | +0.20% | +6.41% | Open |
| members-base | 28.57 | 28.04 | -1.89% | -9.78% to +8.66% | +4.13% | +3.19% | Open |
| members-fresh | 32.94 | 33.07 | +0.41% | -5.34% to +7.13% | +2.37% | +3.12% | Open |
| video-long | 67.26 | 67.13 | -0.20% | -4.08% to +4.13% | -1.17% | +2.74% | Open |
| Suite | 30.03 | 30.01 | -0.07% | -2.14% to +2.47% | -0.25% | +1.57% | Open |
