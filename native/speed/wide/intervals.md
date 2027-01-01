# Isolated loop repeatability

Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.

| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---|
| fastgzip | 262144 | +21.68% | +17.78 to +24.16% | +18.62% | +20.62% | RAPTOR |
| gzip | 262144 | +15.45% | +11.64 to +19.83% | +13.87% | +19.97% | RAPTOR |
| members | 262144 | +9.93% | -0.76 to +19.47% | +13.94% | +14.03% | Open |
| sqlite | 16384 | +6.92% | +2.02 to +7.67% | +7.23% | +3.77% | RAPTOR |
| sqlite | 16385 | -0.31% | -1.07 to +2.87% | -0.36% | -0.37% | Open |
| video | 3840 | -4.14% | -9.00 to +2.56% | -0.84% | -4.38% | Open |
