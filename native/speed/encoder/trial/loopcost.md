# How much work is in the transform?

This estimate multiplies the warm standalone CPU time per call by the logical call count for each fixture. The final column compares that estimate with measured total CPU time of the corresponding prior RAPTOR program, summed across threads.

Real inputs have different cache residency, scheduling and memory traffic. The long video counts every row before packet reuse. Treat this as an order-of-magnitude comparison. It cannot establish exclusive runtime, a speedup bound, or the cost of the new inlined code.

| Input | Bytes per plane | Logical calls | Warm RAPTOR ms | Warm C ms | Prior RAPTOR CPU ms | Estimated fraction |
|---|---:|---:|---:|---:|---:|---:|
| sqlite-base | 16384 | 1024 | 0.221 | 0.231 | 9.32 | 2.37% |
| sqlite-fresh | 16385 | 1536 | 0.347 | 0.347 | 12.86 | 2.70% |
| video-base | 3840 | 4320 | 0.468 | 0.475 | 90.16 | 0.52% |
| video-fresh | 3840 | 6480 | 0.702 | 0.712 | 105.93 | 0.66% |
| gzip-base | 262144 | 16 | 0.088 | 0.113 | 55.18 | 0.16% |
| gzip-fresh | 262144 | 24 | 0.132 | 0.170 | 46.75 | 0.28% |
| fastgzip-base | 262144 | 16 | 0.081 | 0.100 | 40.69 | 0.20% |
| fastgzip-fresh | 262144 | 24 | 0.122 | 0.150 | 43.30 | 0.28% |
| members-base | 262144 | 16 | 0.103 | 0.121 | 47.74 | 0.22% |
| members-fresh | 262144 | 24 | 0.154 | 0.181 | 54.59 | 0.28% |
| video-long | 3840 | 19440 | 2.106 | 2.137 | 107.36 | 1.96% |
