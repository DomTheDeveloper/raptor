# End-to-end repeatability

A positive percentage means less elapsed time for RAPTOR against current hand-tuned C. A repeatable lead requires the same winner in both experiments, both halves of each experiment in agreement, and both 95% block bootstrap intervals clear of zero. A matching executable digest means that the measured difference from the prior build reflects run variability.

| Input | RAPTOR binary | C binary | Primary | Rerun | Primary lead | Rerun lead | Repeatable lead |
|---|---|---|---:|---:|---|---|---|
| sqlite-base | Same | Same | +6.46% | -5.85% | Open | Open | Open |
| sqlite-fresh | Same | Same | +7.02% | -1.02% | Open | Open | Open |
| video-base | Same | Same | +3.79% | +1.67% | Open | Open | Open |
| video-fresh | Same | Same | +5.46% | +2.40% | Open | Open | Open |
| gzip-base | Same | Same | +0.13% | -2.46% | Open | Open | Open |
| gzip-fresh | Same | Same | +2.47% | +0.88% | Open | Open | Open |
| fastgzip-base | Changed | Changed | +3.13% | +2.13% | Open | Open | Open |
| fastgzip-fresh | Changed | Changed | -3.21% | +2.80% | Open | Open | Open |
| members-base | Changed | Changed | -2.29% | -1.89% | Open | Open | Open |
| members-fresh | Changed | Changed | +2.29% | +0.41% | Open | Open | Open |
| video-long | Same | Same | +2.72% | -0.20% | Open | Open | Open |

Primary medians gave RAPTOR 9 and C 2, with 0 unresolved.

Rerun medians gave RAPTOR 6 and C 5, with 0 unresolved.

Repeatable leads gave RAPTOR 0 and C 0, with 11 unresolved.

Across the 7 unchanged RAPTOR cases, the median absolute shift from prior RAPTOR was 0.89% and the largest was 5.16%. These shifts describe this run only.
