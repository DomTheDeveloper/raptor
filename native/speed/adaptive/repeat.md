# End-to-end repeatability

A positive percentage means less elapsed time for RAPTOR against current hand-tuned C. A repeatable lead requires the same winner in both experiments, both halves of each experiment in agreement, and both 95% block bootstrap intervals clear of zero. A matching executable digest means that the measured difference from the prior build reflects run variability.

| Input | RAPTOR binary | C binary | Primary | Rerun | Primary lead | Rerun lead | Repeatable lead |
|---|---|---|---:|---:|---|---|---|
| sqlite-base | Same | Same | -2.63% | +2.19% | Open | Open | Open |
| sqlite-fresh | Same | Same | +0.26% | +2.57% | Open | Open | Open |
| video-base | Same | Same | -1.30% | -1.60% | Open | Open | Open |
| video-fresh | Same | Same | -0.23% | -0.08% | Open | Open | Open |
| gzip-base | Changed | Changed | -4.66% | +5.88% | Open | RAPTOR | Open |
| gzip-fresh | Changed | Changed | +5.22% | +1.77% | Open | Open | Open |
| fastgzip-base | Same | Same | -0.33% | -0.36% | Open | Open | Open |
| fastgzip-fresh | Same | Same | +4.42% | +2.48% | Open | Open | Open |
| members-base | Same | Same | -1.72% | -0.48% | Open | Open | Open |
| members-fresh | Same | Same | -5.27% | -1.03% | Open | Open | Open |
| video-long | Same | Same | +3.04% | -0.34% | Open | Open | Open |

Primary medians gave RAPTOR 4 and C 7, with 0 unresolved.

Rerun medians gave RAPTOR 5 and C 6, with 0 unresolved.

Repeatable leads gave RAPTOR 0 and C 0, with 11 unresolved.

Across the 9 unchanged RAPTOR cases, the median absolute shift from prior RAPTOR was 3.54% and the largest was 6.42%. These shifts describe this run only.
