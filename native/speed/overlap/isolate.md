# Isolating the changes

The six loop tests compare the two RAPTOR compilers on the same buffers on one CPU. Units are nanoseconds per call. The three lookahead tests compare the current C control with only the RP_AHEAD bit disabled or enabled on four CPUs. These include process startup, FFmpeg demuxing, hashing and stdout. Units are milliseconds per process.

Each row uses 40 matched rounds. Positive percentages mean less elapsed time with the change. Intervals resample complete two-round blocks 5,000 times. These diagnostic runs do not enter the eleven-case score.

| Case | Unit | Before | After | Time saved | 95% interval | CPU before | CPU after |
|---|---|---:|---:|---:|---:|---:|---:|
| sqlite-16384 | ns | 214.14 | 212.31 | +0.85% | -7.74% to +7.68% | 209.83 | 209.61 |
| sqlite-16385 | ns | 210.30 | 213.54 | -1.54% | -6.00% to +4.48% | 207.03 | 202.28 |
| video-3840 | ns | 119.47 | 128.29 | -7.38% | -12.52% to -0.71% | 119.40 | 128.21 |
| gzip-262144 | ns | 6232.77 | 5845.36 | +6.22% | -11.68% to +15.48% | 6202.16 | 5837.76 |
| members-262144 | ns | 7694.00 | 5667.87 | +26.33% | +25.77% to +27.10% | 7688.94 | 5664.10 |
| fastgzip-262144 | ns | 5559.70 | 4955.28 | +10.87% | +10.68% to +11.18% | 5554.21 | 4949.96 |
| lookahead-base | ms | 59.15 | 40.63 | +31.31% | +25.17% to +39.60% | 88.60 | 85.58 |
| lookahead-fresh | ms | 61.86 | 43.75 | +29.28% | +25.48% to +35.59% | 95.16 | 96.24 |
| lookahead-long | ms | 69.55 | 46.91 | +32.55% | +26.95% to +39.60% | 107.48 | 98.47 |
