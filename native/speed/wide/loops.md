# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 5547.8 | 7084.0 | 1.277× | 5541.7 | 7079.1 | 1.277× |
| gzip | 262144 | 5421.3 | 6411.7 | 1.183× | 5414.8 | 6406.4 | 1.183× |
| members | 262144 | 5794.1 | 6432.6 | 1.110× | 5783.0 | 6426.2 | 1.111× |
| sqlite | 16384 | 183.1 | 196.7 | 1.074× | 183.0 | 196.5 | 1.074× |
| sqlite | 16385 | 192.2 | 191.7 | 0.997× | 192.1 | 191.5 | 0.997× |
| video | 3840 | 123.4 | 118.5 | 0.960× | 122.1 | 116.9 | 0.957× |
