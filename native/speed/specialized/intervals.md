# Isolated loop repeatability

Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.

| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---|
| fastgzip | 262144 | +19.39% | +18.79 to +20.43% | +20.11% | +18.99% | RAPTOR |
| gzip | 262144 | +29.06% | +26.33 to +34.41% | +32.27% | +24.63% | RAPTOR |
| members | 262144 | +12.09% | +11.89 to +12.31% | +12.09% | +12.08% | RAPTOR |
| sqlite | 16384 | +2.21% | +1.71 to +4.15% | +2.20% | +2.12% | RAPTOR |
| sqlite | 16385 | +4.09% | +0.84 to +6.62% | +4.49% | +1.92% | RAPTOR |
| video | 3840 | +2.56% | -4.15 to +10.64% | +1.23% | +1.46% | Open |
