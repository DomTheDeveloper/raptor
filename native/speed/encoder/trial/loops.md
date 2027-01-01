# Isolated byte loops

Median nanoseconds per call across 40 matched rounds. The speed ratio equals C time divided by RAPTOR time. Values above 1 favor RAPTOR. These calls reuse warm buffers and exclude process startup, file I/O, decoding and encoding.

| Loop | Bytes per plane | RAPTOR wall | C wall | Wall ratio | RAPTOR CPU | C CPU | CPU ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| fastgzip | 262144 | 5083.3 | 6256.3 | 1.231× | 5078.8 | 6251.5 | 1.231× |
| gzip | 262144 | 5667.0 | 7205.2 | 1.271× | 5503.3 | 7066.8 | 1.284× |
| members | 262144 | 6437.1 | 7559.4 | 1.174× | 6425.7 | 7553.5 | 1.176× |
| sqlite | 16384 | 215.6 | 225.8 | 1.047× | 215.4 | 225.5 | 1.047× |
| sqlite | 16385 | 226.0 | 225.9 | 1.000× | 225.7 | 225.6 | 1.000× |
| video | 3840 | 108.4 | 110.0 | 1.015× | 108.3 | 109.9 | 1.015× |
