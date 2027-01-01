# End-to-end repeatability

A positive percentage means less elapsed time for RAPTOR against current hand-tuned C. A repeatable lead requires the same winner in both experiments, both halves of each experiment in agreement, and both 95% block bootstrap intervals clear of zero. A matching executable digest means that the measured difference from the prior build reflects run variability.

| Input | RAPTOR binary | C binary | Primary | Rerun | Primary lead | Rerun lead | Repeatable lead |
|---|---|---|---:|---:|---|---|---|
| sqlite-base | Same | Same | +1.87% | +4.70% | Open | Open | Open |
| sqlite-fresh | Same | Same | +3.64% | +4.62% | Open | Open | Open |
| video-base | Same | Same | -2.07% | +1.10% | Open | Open | Open |
| video-fresh | Same | Same | +5.58% | -0.18% | Open | Open | Open |
| gzip-base | Same | Same | -3.15% | +3.05% | Open | Open | Open |
| gzip-fresh | Same | Same | +1.91% | +0.99% | Open | Open | Open |
| fastgzip-base | Changed | Changed | -2.72% | +0.72% | Open | Open | Open |
| fastgzip-fresh | Changed | Changed | -0.72% | +2.15% | Open | Open | Open |
| members-base | Same | Same | -2.40% | +5.13% | Open | Open | Open |
| members-fresh | Same | Same | +3.12% | +6.04% | Open | RAPTOR | Open |
| video-long | Same | Same | -3.35% | -1.08% | Open | Open | Open |

Primary medians gave RAPTOR 5 and C 6, with 0 unresolved.

Rerun medians gave RAPTOR 9 and C 2, with 0 unresolved.

Repeatable leads gave RAPTOR 0 and C 0, with 11 unresolved.

Across the 9 unchanged RAPTOR cases, the median absolute shift from prior RAPTOR was 1.01% and the largest was 3.52%. These shifts describe this run only.
