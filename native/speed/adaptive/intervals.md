# Isolated loop repeatability

Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.

| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---|
| fastgzip | 262144 | +18.10% | +17.28 to +20.14% | +17.70% | +18.57% | RAPTOR |
| gzip | 262144 | +6.53% | +3.62 to +8.09% | +5.95% | +7.51% | RAPTOR |
| members | 262144 | +6.60% | +5.88 to +8.11% | +6.82% | +5.91% | RAPTOR |
| sqlite | 16384 | +1.91% | +1.07 to +6.40% | +2.41% | +3.84% | RAPTOR |
| sqlite | 16385 | +2.05% | -0.84 to +5.91% | -0.80% | +4.51% | Open |
| video | 3840 | +1.84% | -3.15 to +3.58% | -0.65% | +1.40% | Open |
