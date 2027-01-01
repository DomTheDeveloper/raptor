# Separate head-to-head rerun

Only the two current builds run here. Every case has 80 new paired rounds in 20 shuffled blocks. Within each block the first build follows ABBA or BAAB, chosen at random. The timing and output checks match the four-build experiment. Positive percentages favor RAPTOR. Intervals use 5,000 paired block bootstrap draws. A lead needs the same direction in both halves and an interval excluding zero. The final row uses geometric means.

| Case | RAPTOR ms | C ms | Time saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---:|---|
| sqlite-base | 5.62 | 5.57 | -0.88% | -4.88% to +6.05% | -3.00% | +0.62% | Open |
| sqlite-fresh | 7.44 | 7.29 | -2.00% | -8.81% to +3.68% | -6.03% | +2.49% | Open |
| video-base | 58.22 | 60.14 | +3.19% | -4.36% to +7.36% | +1.69% | +5.45% | Open |
| video-fresh | 60.53 | 60.65 | +0.20% | -7.13% to +5.66% | +5.40% | -3.71% | Open |
| gzip-base | 46.82 | 44.02 | -6.36% | -12.05% to +9.10% | +2.50% | -0.11% | Open |
| gzip-fresh | 31.67 | 35.42 | +10.59% | -0.53% to +16.55% | +5.04% | +15.14% | Open |
| fastgzip-base | 19.34 | 19.71 | +1.84% | -5.39% to +9.94% | +0.74% | -1.87% | Open |
| fastgzip-fresh | 18.69 | 18.45 | -1.27% | -7.34% to +5.88% | -2.97% | -3.21% | Open |
| members-base | 18.72 | 19.00 | +1.46% | -2.84% to +9.11% | -0.10% | +7.52% | Open |
| members-fresh | 21.70 | 21.82 | +0.53% | -8.29% to +6.41% | -4.93% | +4.67% | Open |
| video-long | 61.45 | 62.02 | +0.91% | -4.72% to +4.84% | -1.17% | +2.43% | Open |
| Suite | 24.57 | 24.77 | +0.83% | -0.85% to +2.95% | -0.19% | +2.82% | Open |
