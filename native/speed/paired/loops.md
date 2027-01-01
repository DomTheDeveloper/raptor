# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 7992.7 | 8026.8 | 1.004× | 7987.9 | 8021.3 | 1.004× |
| gzip | 262144 | 8247.2 | 8323.6 | 1.009× | 8243.2 | 8317.6 | 1.009× |
| members | 262144 | 6555.8 | 6637.7 | 1.013× | 6547.8 | 6629.4 | 1.012× |
| sqlite | 16384 | 255.4 | 253.0 | 0.991× | 255.3 | 252.9 | 0.991× |
| sqlite | 16385 | 258.0 | 254.9 | 0.988× | 257.8 | 254.8 | 0.988× |
| video | 3840 | 108.6 | 109.9 | 1.012× | 108.5 | 109.8 | 1.012× |
