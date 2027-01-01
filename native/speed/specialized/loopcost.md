# How much work is in the transform?

This estimate multiplies the warm standalone CPU time per call by the logical call count for each fixture. The final column compares that estimate with measured total CPU time of the corresponding prior RAPTOR program, summed across threads.

Real inputs have different cache residency, scheduling and memory traffic. The long video counts every row before packet reuse. Treat this as an order-of-magnitude comparison. It cannot establish exclusive runtime, a speedup bound, or the cost of the new inlined code.

| Input | Bytes per plane | Logical calls | Warm RAPTOR ms | Warm C ms | Prior RAPTOR CPU ms | Estimated fraction |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 16384 | 1024 | 0.282 | 0.289 | 9.33 | 3.02% |
| sqlite-fresh | 16385 | 1536 | 0.390 | 0.405 | 13.39 | 2.91% |
| video-base | 3840 | 4320 | 0.552 | 0.567 | 84.80 | 0.65% |
| video-fresh | 3840 | 6480 | 0.828 | 0.850 | 98.53 | 0.84% |
| gzip-base | 262144 | 16 | 0.105 | 0.148 | 59.42 | 0.18% |
| gzip-fresh | 262144 | 24 | 0.157 | 0.222 | 53.25 | 0.29% |
| fastgzip-base | 262144 | 16 | 0.092 | 0.114 | 38.05 | 0.24% |
| fastgzip-fresh | 262144 | 24 | 0.138 | 0.172 | 38.39 | 0.36% |
| members-base | 262144 | 16 | 0.083 | 0.094 | 44.29 | 0.19% |
| members-fresh | 262144 | 24 | 0.125 | 0.142 | 51.33 | 0.24% |
| video-long | 3840 | 19440 | 2.485 | 2.551 | 103.41 | 2.40% |
