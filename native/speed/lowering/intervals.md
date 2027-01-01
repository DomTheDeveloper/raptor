# Isolated loop repeatability

Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.

| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---|
| fastgzip | 262144 | +0.71% | -1.88 to +1.40% | +0.89% | -0.04% | Open |
| gzip | 262144 | +2.38% | +2.02 to +2.72% | +2.40% | +2.28% | RAPTOR |
| members | 262144 | +4.23% | -43.76 to +21.05% | +13.57% | +1.83% | Open |
| sqlite | 16384 | +22.69% | +22.09 to +25.01% | +22.34% | +23.75% | RAPTOR |
| sqlite | 16385 | +24.55% | +22.37 to +24.92% | +22.51% | +24.88% | RAPTOR |
| video | 3840 | +0.07% | -1.79 to +0.81% | -0.41% | +1.30% | Open |
