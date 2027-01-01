# Isolating the changes

The six loop tests compare the two RAPTOR compilers on the same buffers on one CPU. Units are nanoseconds per call. The three lookahead tests compare the current C control with only the RP_AHEAD bit disabled or enabled on four CPUs. These include process startup, FFmpeg demuxing, hashing and stdout. Units are milliseconds per process.

Each row uses 40 matched rounds. Positive percentages mean less elapsed time with the change. Intervals resample complete two-round blocks 5,000 times. These diagnostic runs do not enter the eleven-case score.

| Case | Unit | Before | After | Time saved | 95% interval | CPU before | CPU after |
|---|---|---:|---:|---:|---:|---:|---:|
| sqlite-16384 | ns | 187.84 | 191.18 | -1.78% | -5.16% to +2.24% | 187.67 | 191.01 |
| sqlite-16385 | ns | 260.21 | 255.03 | +1.99% | -4.85% to +4.08% | 260.06 | 254.12 |
| video-3840 | ns | 108.59 | 109.03 | -0.40% | -1.41% to +0.78% | 108.55 | 108.97 |
| gzip-262144 | ns | 5265.79 | 5277.88 | -0.23% | -0.50% to +0.18% | 5261.00 | 5274.11 |
| members-262144 | ns | 6060.75 | 6308.39 | -4.09% | -19.10% to +7.71% | 5842.34 | 6302.78 |
| fastgzip-262144 | ns | 4886.16 | 4888.66 | -0.05% | -2.27% to +2.48% | 4882.47 | 4883.72 |
| lookahead-base | ms | 48.49 | 37.06 | +23.58% | +12.53% to +28.82% | 65.74 | 70.40 |
| lookahead-fresh | ms | 57.47 | 52.96 | +7.85% | +1.85% to +15.76% | 74.58 | 81.17 |
| lookahead-long | ms | 54.72 | 46.54 | +14.94% | -7.94% to +35.94% | 79.47 | 88.68 |
