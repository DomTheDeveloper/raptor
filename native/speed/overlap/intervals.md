# Isolated loop repeatability

Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.

| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---|
| fastgzip | 262144 | +13.95% | +10.09 to +30.65% | +10.33% | +17.01% | RAPTOR |
| gzip | 262144 | +14.62% | +12.82 to +16.33% | +12.43% | +15.69% | RAPTOR |
| members | 262144 | +11.12% | +4.43 to +19.47% | +17.85% | +10.51% | RAPTOR |
| sqlite | 16384 | +2.45% | +0.40 to +4.96% | +1.05% | +3.63% | RAPTOR |
| sqlite | 16385 | +2.85% | -0.59 to +9.41% | +5.68% | +2.08% | Open |
| video | 3840 | +3.55% | -4.53 to +7.42% | +3.94% | +1.27% | Open |
