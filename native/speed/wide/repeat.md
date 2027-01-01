# End-to-end repeatability

A positive percentage means less elapsed time for RAPTOR against current hand-tuned C. A repeatable lead requires the same winner in both experiments, both halves of each experiment in agreement, and both 95% block bootstrap intervals clear of zero. A matching executable digest means that the measured difference from the prior build reflects run variability.

| Input | RAPTOR binary | C binary | Primary | Rerun | Primary lead | Rerun lead | Repeatable lead |
|---|---|---|---:|---:|---|---|---|
| sqlite-base | Same | Same | +2.87% | -11.55% | Open | Open | Open |
| sqlite-fresh | Same | Same | +2.33% | +1.11% | Open | Open | Open |
| video-base | Changed | Changed | +3.08% | +1.16% | Open | Open | Open |
| video-fresh | Changed | Changed | -4.33% | -0.33% | Open | Open | Open |
| gzip-base | Changed | Changed | +0.48% | +1.99% | Open | Open | Open |
| gzip-fresh | Changed | Changed | -8.24% | -1.67% | Open | Open | Open |
| fastgzip-base | Changed | Changed | +3.10% | +4.19% | Open | Open | Open |
| fastgzip-fresh | Changed | Changed | +2.49% | +0.76% | Open | Open | Open |
| members-base | Changed | Changed | +1.63% | +1.49% | Open | Open | Open |
| members-fresh | Changed | Changed | -1.86% | -1.68% | Open | Open | Open |
| video-long | Changed | Changed | -1.42% | +1.63% | Open | Open | Open |

Primary medians gave RAPTOR 7 and C 4, with 0 unresolved.

Rerun medians gave RAPTOR 7 and C 4, with 0 unresolved.

Repeatable leads gave RAPTOR 0 and C 0, with 11 unresolved.

Across the 2 unchanged RAPTOR cases, the median absolute shift from prior RAPTOR was 3.20% and the largest was 4.19%. These shifts describe this run only.
