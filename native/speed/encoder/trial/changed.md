# Changes by executable digest

Each comparison uses RAPTOR before and after in the four-build experiment. The grouping uses SHA-256 alone. Positive numbers mean less time. The 95% intervals use 5,000 resamples of entire four-round blocks, with the same draws across all inputs. Each input contributes equally to the geometric mean of its median time ratio. These descriptive comparisons have no multiple-testing adjustment.

| RAPTOR executable | Inputs | Metric | Time saved | 95% interval |
|---|---:|---|---:|---:|
| Changed | 4 | Elapsed | +1.13% | -2.88% to +5.05% |
| Changed | 4 | Total CPU | +0.37% | -1.98% to +1.76% |
| Identical | 7 | Elapsed | +1.92% | +0.14% to +3.62% |
| Identical | 7 | Total CPU | -0.21% | -2.20% to +1.69% |
