# Isolated loop repeatability

Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.

| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---|
| fastgzip | 262144 | +18.75% | +17.50 to +19.95% | +18.94% | +18.33% | RAPTOR |
| gzip | 262144 | +21.35% | +17.21 to +24.60% | +21.29% | +22.37% | RAPTOR |
| members | 262144 | +14.85% | +9.64 to +23.91% | +13.33% | +17.21% | RAPTOR |
| sqlite | 16384 | +4.52% | -2.12 to +10.36% | +7.33% | +1.07% | Open |
| sqlite | 16385 | -0.04% | -5.73 to +8.99% | -0.00% | +3.44% | Open |
| video | 3840 | +1.46% | +0.98 to +2.03% | +1.48% | +1.50% | RAPTOR |
