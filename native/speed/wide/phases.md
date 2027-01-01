# Diagnostic CPU time

Twelve additional instrumented runs per input. Times are medians in milliseconds. Each call uses the thread CPU clock. Worker times accumulate across threads, so the table cannot establish the elapsed time saved by removing a stage. The process clock includes all threads and other work. The probes add overhead. None of these runs count toward the score.

PNG unpack and map with digest cover the speculative preview. The FFmpeg load includes dynamic linking and symbol resolution. Early inflate includes checksum and release callbacks. Block flush excludes frequency counting. Only selected calls are instrumented. The raw CSV uses nanoseconds.

| Input | Process CPU | Largest measured stage | CPU ms | Second stage | CPU ms |
|---|---:|---|---:|---|---:|
| sqlite-base | 11.29 | SQL step | 6.86 | — | — |
| sqlite-fresh | 16.00 | SQL step | 10.50 | — | — |
| video-base | 89.84 | FFmpeg load | 36.48 | Map and digest | 23.02 |
| video-fresh | 100.93 | FFmpeg load | 34.75 | Map and digest | 33.62 |
| gzip-base | 53.05 | Tokenize | 30.10 | Block flush | 9.10 |
| gzip-fresh | 47.34 | Tokenize | 18.55 | Stream inflate | 13.18 |
| fastgzip-base | 36.00 | Encode | 29.13 | Early inflate | 1.97 |
| fastgzip-fresh | 36.13 | Encode | 24.87 | Early inflate | 6.22 |
| members-base | 40.46 | Encode | 35.48 | Early inflate | 1.90 |
| members-fresh | 48.87 | Encode | 36.86 | Early inflate | 5.38 |
| video-long | 99.08 | Map and digest | 33.48 | FFmpeg load | 31.72 |
