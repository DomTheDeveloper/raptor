# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 5076.5 | 6198.5 | 1.221× | 5070.4 | 6189.6 | 1.221× |
| gzip | 262144 | 4929.5 | 5273.7 | 1.070× | 4885.9 | 5267.2 | 1.078× |
| members | 262144 | 5091.4 | 5450.9 | 1.071× | 5082.4 | 5440.7 | 1.070× |
| sqlite | 16384 | 187.0 | 190.6 | 1.019× | 186.8 | 190.3 | 1.019× |
| sqlite | 16385 | 192.5 | 196.5 | 1.021× | 192.2 | 196.4 | 1.021× |
| video | 3840 | 108.6 | 110.6 | 1.019× | 108.5 | 110.6 | 1.019× |
