# Isolating the changes

The six loop tests compare the two RAPTOR compilers on the same buffers on one CPU. Units are nanoseconds per call. The three lookahead tests compare the current C control with only the RP_AHEAD bit disabled or enabled on four CPUs. These include process startup, FFmpeg demuxing, hashing and stdout. Units are milliseconds per process.

Each row uses 40 matched rounds. Positive percentages mean less elapsed time with the change. Intervals resample complete two-round blocks 5,000 times. These diagnostic runs do not enter the eleven-case score.

| Case | Unit | Before | After | Time saved | 95% interval | CPU before | CPU after |
|---|---|---:|---:|---:|---:|---:|---:|
| sqlite-16384 | ns | 189.83 | 189.19 | +0.34% | -3.10% to +3.51% | 189.67 | 188.94 |
| sqlite-16385 | ns | 191.43 | 189.82 | +0.84% | -4.18% to +3.49% | 191.27 | 189.60 |
| video-3840 | ns | 221.36 | 221.10 | +0.12% | -0.77% to +1.35% | 221.31 | 220.68 |
| gzip-262144 | ns | 5753.50 | 5762.42 | -0.16% | -2.50% to +2.25% | 5746.76 | 5755.13 |
| members-262144 | ns | 5893.86 | 5745.88 | +2.51% | -1.31% to +4.54% | 5888.14 | 5737.06 |
| fastgzip-262144 | ns | 5486.50 | 5383.50 | +1.88% | -2.64% to +6.12% | 5473.93 | 5346.87 |
| lookahead-base | ms | 63.79 | 54.49 | +14.58% | -3.53% to +30.13% | 75.59 | 73.89 |
| lookahead-fresh | ms | 65.60 | 60.14 | +8.32% | -0.14% to +19.11% | 83.57 | 85.27 |
| lookahead-long | ms | 67.41 | 63.50 | +5.79% | -0.68% to +23.17% | 81.40 | 84.92 |
