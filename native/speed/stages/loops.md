# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 6532.8 | 6622.7 | 1.014× | 6527.4 | 6619.0 | 1.014× |
| gzip | 262144 | 7493.9 | 7630.4 | 1.018× | 7487.6 | 7623.2 | 1.018× |
| members | 262144 | 7496.7 | 7582.9 | 1.012× | 7491.8 | 7577.1 | 1.011× |
| sqlite | 16384 | 195.0 | 195.7 | 1.003× | 194.9 | 195.5 | 1.003× |
| sqlite | 16385 | 193.4 | 196.9 | 1.018× | 193.3 | 196.7 | 1.017× |
| video | 3840 | 112.3 | 111.5 | 0.993× | 112.0 | 111.3 | 0.994× |
