# Check a rewrite

Run from the repository root. The comparison command is built in.

```sh
./raptor compare examples/performance/before.rap examples/performance/after.rap --output Scale.lean
lean -DwarningAsError=true Scale.lean
```

The two functions compute `x+x+6` and `2*x+6`. The comparison pairs parameters by position. It supports up to eight plain, unrestricted integer parameters and a plain integer result within the [checked core](SOUNDNESS.md). Lean 4.19.0 must be on PATH or selected by `RAPTOR_LEAN` for a proof.

| Result | Exit code | Evidence |
| --- | --- | --- |
| `equivalent` | 0 | Lean proves that the original and optimized projections of both entries produce a common integer for all input tuples. |
| `different` | 1 | A concrete VM input and the two observed values. |
| `unknown` | 2 | No proof or counterexample, including unsupported inputs, a missing prover, budget exhaustion or failure to save a requested proof. |

The bounded search tries small values, literal thresholds and neighbors. A difference at a rarely visited branch can still be missed. Matching samples never establish equivalence. Only successful proofs create the optional output file, which must have a new name. Native binaries and hardware are outside the comparison theorem.

Run the comparison tests with `node certified/tests/compare.js --lean`.
