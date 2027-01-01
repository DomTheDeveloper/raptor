# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 4960.5 | 5688.2 | 1.147× | 4953.9 | 5681.9 | 1.147× |
| gzip | 262144 | 5589.0 | 8067.6 | 1.443× | 5576.3 | 8035.6 | 1.441× |
| members | 262144 | 5089.9 | 6171.7 | 1.213× | 5083.2 | 6167.7 | 1.213× |
| sqlite | 16384 | 183.6 | 195.6 | 1.065× | 183.5 | 195.4 | 1.065× |
| sqlite | 16385 | 192.5 | 198.1 | 1.029× | 191.3 | 195.5 | 1.022× |
| video | 3840 | 108.5 | 109.4 | 1.009× | 108.4 | 109.2 | 1.007× |
