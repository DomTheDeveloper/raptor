# End-to-end repeatability

A positive percentage means less elapsed time for RAPTOR against current hand-tuned C. A repeatable lead requires the same winner in both experiments, both halves of each experiment in agreement, and both 95% block bootstrap intervals clear of zero. A matching executable digest means that the measured difference from the prior build reflects run variability.

| Input | RAPTOR binary | C binary | Primary | Rerun | Primary lead | Rerun lead | Repeatable lead |
|---|---|---|---:|---:|---|---|---|
| sqlite-base | Same | Same | -3.87% | +6.83% | Open | Open | Open |
| sqlite-fresh | Same | Same | +5.15% | +5.42% | Open | Open | Open |
| video-base | Same | Same | +1.79% | +8.10% | Open | Open | Open |
| video-fresh | Same | Same | -0.46% | +0.52% | Open | Open | Open |
| gzip-base | Changed | Changed | +1.05% | +7.75% | Open | Open | Open |
| gzip-fresh | Changed | Changed | +3.21% | -7.19% | Open | Open | Open |
| fastgzip-base | Same | Same | -10.97% | +5.08% | Open | Open | Open |
| fastgzip-fresh | Same | Same | +1.16% | -7.15% | Open | Open | Open |
| members-base | Same | Same | +1.16% | +3.03% | Open | Open | Open |
| members-fresh | Same | Same | -2.67% | +1.90% | Open | Open | Open |
| video-long | Same | Same | +2.02% | +2.15% | Open | Open | Open |

Primary medians gave RAPTOR 7 and C 4, with 0 unresolved.

Rerun medians gave RAPTOR 9 and C 2, with 0 unresolved.

Repeatable leads gave RAPTOR 0 and C 0, with 11 unresolved.

Across the 9 unchanged RAPTOR cases, the median absolute shift from prior RAPTOR was 1.10% and the largest was 2.40%. These shifts describe this run only.
