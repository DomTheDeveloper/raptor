# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 6220.2 | 6264.8 | 1.007× | 6202.8 | 6257.7 | 1.009× |
| gzip | 262144 | 5566.5 | 5702.3 | 1.024× | 5551.2 | 5687.8 | 1.025× |
| members | 262144 | 7553.1 | 7887.1 | 1.044× | 7029.3 | 7040.0 | 1.002× |
| sqlite | 16384 | 195.5 | 252.9 | 1.294× | 191.1 | 252.0 | 1.319× |
| sqlite | 16385 | 192.7 | 255.4 | 1.325× | 192.3 | 255.2 | 1.327× |
| video | 3840 | 108.8 | 108.9 | 1.001× | 108.7 | 108.8 | 1.001× |
