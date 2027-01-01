# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 5541.2 | 6439.8 | 1.162× | 5512.8 | 6431.8 | 1.167× |
| gzip | 262144 | 7733.0 | 9056.9 | 1.171× | 7688.6 | 9032.8 | 1.175× |
| members | 262144 | 5358.4 | 6028.6 | 1.125× | 5351.0 | 6024.3 | 1.126× |
| sqlite | 16384 | 192.0 | 196.9 | 1.025× | 191.1 | 196.3 | 1.027× |
| sqlite | 16385 | 197.1 | 202.9 | 1.029× | 195.9 | 201.8 | 1.030× |
| video | 3840 | 116.6 | 120.9 | 1.037× | 116.5 | 120.8 | 1.037× |
