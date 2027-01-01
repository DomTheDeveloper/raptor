# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 6984.3 | 7113.1 | 1.018× | 6954.5 | 7060.2 | 1.015× |
| gzip | 262144 | 5565.7 | 5700.9 | 1.024× | 5552.2 | 5689.7 | 1.025× |
| members | 262144 | 5786.2 | 5868.5 | 1.014× | 5775.8 | 5857.6 | 1.014× |
| sqlite | 16384 | 254.0 | 252.3 | 0.993× | 253.7 | 252.0 | 0.994× |
| sqlite | 16385 | 256.9 | 255.2 | 0.993× | 256.6 | 255.0 | 0.994× |
| video | 3840 | 108.8 | 109.1 | 1.003× | 108.6 | 109.0 | 1.003× |
