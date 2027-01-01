# Diagnostic CPU time

Twelve additional instrumented runs per input. Times are medians in milliseconds. Each call uses the thread CPU clock. Worker times accumulate across threads, so the table cannot establish the elapsed time saved by removing a stage. The process clock includes all threads and other work. The probes add overhead. None of these runs count toward the score.

PNG unpack and map with digest cover the speculative preview. The FFmpeg load includes dynamic linking and symbol resolution. Early inflate includes checksum and release callbacks. Block flush excludes frequency counting. Only selected calls are instrumented. The raw CSV uses nanoseconds.

| Input | Process CPU | Largest measured stage | CPU ms | Second stage | CPU ms |
|---|---:|---|---:|---|---:|
| sqlite-base | 10.77 | SQL step | 6.72 | — | — |
| sqlite-fresh | 15.00 | SQL step | 9.77 | — | — |
| video-base | 105.61 | FFmpeg load | 37.42 | PNG unpack | 34.25 |
| video-fresh | 125.54 | PNG unpack | 48.83 | FFmpeg load | 34.11 |
| gzip-base | 57.92 | Tokenize | 29.95 | Block flush | 9.60 |
| gzip-fresh | 47.67 | Tokenize | 18.45 | Stream inflate | 12.36 |
| fastgzip-base | 40.40 | Encode | 28.56 | Early inflate | 6.26 |
| fastgzip-fresh | 43.51 | Encode | 24.46 | Early inflate | 10.84 |
| members-base | 47.56 | Encode | 38.46 | Early inflate | 4.51 |
| members-fresh | 57.46 | Encode | 39.46 | Early inflate | 10.49 |
| video-long | 111.90 | PNG unpack | 36.59 | Map and digest | 33.11 |
