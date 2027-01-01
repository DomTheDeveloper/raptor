# Isolated loop repeatability

Positive values mean less wall time for RAPTOR. Each case has 40 paired rounds. The 95% intervals resample 20 complete two-round blocks 5,000 times, preserving the alternating order. These descriptive per-case intervals have no multiple-test correction. A lead also needs the same direction in both halves.

| Loop | Bytes per plane | Saved | 95% interval | First half | Second half | Lead |
|---|---:|---:|---:|---:|---:|---|
| fastgzip | 262144 | +1.36% | -0.17 to +3.21% | +0.63% | +2.21% | Open |
| gzip | 262144 | +1.79% | -0.27 to +3.93% | +0.55% | +3.16% | Open |
| members | 262144 | +1.14% | -0.22 to +1.91% | +1.39% | +0.71% | Open |
| sqlite | 16384 | +0.34% | -7.11 to +2.75% | +1.31% | -3.50% | Open |
| sqlite | 16385 | +1.76% | -1.78 to +4.02% | +3.55% | -0.62% | Open |
| video | 3840 | -0.73% | -2.28 to +2.45% | +2.88% | -2.07% | Open |
