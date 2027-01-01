# Changes by executable digest

Each comparison uses RAPTOR before and after in the four-build experiment. The grouping uses SHA-256 alone. Positive numbers mean less time. The 95% intervals use 5,000 resamples of entire four-round blocks, with the same draws across all inputs. Each input contributes equally to the geometric mean of its median time ratio. These descriptive comparisons have no multiple-testing adjustment.

| RAPTOR executable | Inputs | Metric | Time saved | 95% interval |
|---|---:|---|---:|---:|
| Changed | 2 | Elapsed | +6.38% | +1.68% to +9.88% |
| Changed | 2 | Total CPU | -0.22% | -2.03% to +2.69% |
| Identical | 9 | Elapsed | +0.27% | -2.60% to +2.87% |
| Identical | 9 | Total CPU | +0.16% | -0.95% to +1.36% |
