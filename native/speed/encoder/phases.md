# Diagnostic CPU time

Twelve additional instrumented runs per input. Times are medians in milliseconds. Each call uses the thread CPU clock. Worker times accumulate across threads, so the table cannot establish the elapsed time saved by removing a stage. The process clock includes all threads and other work. The probes add overhead. None of these runs count toward the score.

PNG unpack and map with digest cover the speculative preview. The FFmpeg load includes dynamic linking and symbol resolution. Early inflate includes checksum and release callbacks. Block flush excludes frequency counting. Only selected calls are instrumented. The raw CSV uses nanoseconds.

| Input | Process CPU | Largest measured stage | CPU ms | Second stage | CPU ms |
|---|---:|---|---:|---|---:|
| sqlite-base | 10.61 | SQL step | 6.51 | — | — |
| sqlite-fresh | 14.03 | SQL step | 9.38 | — | — |
| video-base | 71.56 | FFmpeg load | 27.83 | Map and digest | 23.35 |
| video-fresh | 91.51 | Map and digest | 34.30 | FFmpeg load | 30.31 |
| gzip-base | 51.39 | Tokenize | 28.79 | Block flush | 8.72 |
| gzip-fresh | 44.12 | Tokenize | 18.03 | Stream inflate | 12.19 |
| fastgzip-base | 32.97 | Encode | 26.00 | Early inflate | 1.60 |
| fastgzip-fresh | 34.44 | Encode | 22.39 | Early inflate | 4.25 |
| members-base | 41.53 | Encode | 34.42 | Early inflate | 1.71 |
| members-fresh | 44.01 | Encode | 33.88 | Early inflate | 4.26 |
| video-long | 88.34 | Map and digest | 34.33 | FFmpeg load | 29.89 |
