# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 5765.2 | 7151.6 | 1.240× | 5757.3 | 7147.0 | 1.241× |
| gzip | 262144 | 6552.4 | 9236.3 | 1.410× | 6543.3 | 9230.1 | 1.411× |
| members | 262144 | 5195.7 | 5910.4 | 1.138× | 5190.9 | 5904.8 | 1.138× |
| sqlite | 16384 | 276.0 | 282.2 | 1.023× | 275.7 | 281.9 | 1.023× |
| sqlite | 16385 | 254.1 | 265.0 | 1.043× | 253.9 | 263.7 | 1.038× |
| video | 3840 | 127.9 | 131.3 | 1.026× | 127.8 | 131.2 | 1.026× |
