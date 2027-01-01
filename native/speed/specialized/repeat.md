# End-to-end repeatability

A positive percentage means less elapsed time for RAPTOR against current hand-tuned C. A repeatable lead requires the same winner in both experiments, both halves of each experiment in agreement, and both 95% block bootstrap intervals clear of zero. A matching executable digest means that the measured difference from the prior build reflects run variability.

| Input | RAPTOR binary | C binary | Primary | Rerun | Primary lead | Rerun lead | Repeatable lead |
|---|---|---|---:|---:|---|---|---|
| sqlite-base | Changed | Changed | -0.37% | -9.81% | Open | Open | Open |
| sqlite-fresh | Changed | Changed | +1.84% | -4.64% | Open | Open | Open |
| video-base | Changed | Changed | -1.04% | +5.69% | Open | Open | Open |
| video-fresh | Changed | Changed | -1.69% | -1.29% | Open | Open | Open |
| gzip-base | Changed | Changed | -3.67% | -1.69% | Open | Open | Open |
| gzip-fresh | Changed | Changed | -3.84% | +1.20% | Open | Open | Open |
| fastgzip-base | Changed | Changed | -2.65% | +2.19% | Open | Open | Open |
| fastgzip-fresh | Changed | Changed | +4.19% | +7.93% | Open | Open | Open |
| members-base | Changed | Changed | +2.04% | +1.56% | Open | Open | Open |
| members-fresh | Changed | Changed | -3.04% | -9.05% | Open | C | Open |
| video-long | Changed | Changed | +3.34% | -2.78% | Open | Open | Open |

Primary medians gave RAPTOR 4 and C 7, with 0 unresolved.

Rerun medians gave RAPTOR 5 and C 6, with 0 unresolved.

Repeatable leads gave RAPTOR 0 and C 0, with 11 unresolved.
