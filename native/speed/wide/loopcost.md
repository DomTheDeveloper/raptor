# How much work is in the transform?

This estimate multiplies the warm standalone CPU time per call by the logical call count for each fixture. The final column compares that estimate with measured total CPU time of the corresponding prior RAPTOR program, summed across threads.

Real inputs have different cache residency, scheduling and memory traffic. The long video counts every row before packet reuse. Treat this as an order-of-magnitude comparison. It cannot establish exclusive runtime, a speedup bound, or the cost of the new inlined code.

| Input | Bytes per plane | Logical calls | Warm RAPTOR ms | Warm C ms | Prior RAPTOR CPU ms | Estimated fraction |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 16384 | 1024 | 0.187 | 0.201 | 9.55 | 1.96% |
| sqlite-fresh | 16385 | 1536 | 0.295 | 0.294 | 13.20 | 2.24% |
| video-base | 3840 | 4320 | 0.527 | 0.505 | 92.31 | 0.57% |
| video-fresh | 3840 | 6480 | 0.791 | 0.758 | 108.14 | 0.73% |
| gzip-base | 262144 | 16 | 0.087 | 0.103 | 55.67 | 0.16% |
| gzip-fresh | 262144 | 24 | 0.130 | 0.154 | 49.02 | 0.27% |
| fastgzip-base | 262144 | 16 | 0.089 | 0.113 | 41.18 | 0.22% |
| fastgzip-fresh | 262144 | 24 | 0.133 | 0.170 | 40.18 | 0.33% |
| members-base | 262144 | 16 | 0.093 | 0.103 | 47.18 | 0.20% |
| members-fresh | 262144 | 24 | 0.139 | 0.154 | 54.37 | 0.26% |
| video-long | 3840 | 19440 | 2.374 | 2.273 | 110.62 | 2.15% |
