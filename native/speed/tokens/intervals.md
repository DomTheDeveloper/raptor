# Isolated loop repeatability

Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.

| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---|
| fastgzip | 262144 | +12.79% | +12.56 to +13.33% | +12.91% | +12.78% | RAPTOR |
| gzip | 262144 | +30.72% | +29.19 to +31.64% | +30.97% | +30.51% | RAPTOR |
| members | 262144 | +17.53% | +17.23 to +17.84% | +17.91% | +17.30% | RAPTOR |
| sqlite | 16384 | +6.15% | +1.59 to +6.88% | +6.25% | +4.87% | RAPTOR |
| sqlite | 16385 | +2.85% | +0.07 to +5.40% | +1.43% | +3.28% | RAPTOR |
| video | 3840 | +0.86% | +0.35 to +1.43% | -0.22% | +1.32% | Open |
