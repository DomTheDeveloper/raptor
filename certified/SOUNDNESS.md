# What Raptor can prove today

`prove-sound` asks Lean to check the same computation at two points in Raptor’s compiler. It covers a subset of the language. Ordinary `check` and `certify` still use the compiler's own analyses. Neither command runs Lean.

## Try it

From the repository root, put Lean 4.19.0 on PATH or set `RAPTOR_LEAN` to the absolute path of the executable. The checker uses Lean's standard library. Use a new filename for each saved certificate.

```sh
./raptor prove-sound examples/safety/sound.rap --args '[[-3,0,4,5],2]' --output Energy.lean
lean -DwarningAsError=true Energy.lean
./raptor prove-sound examples/range-sums.rap --args '[]' --output SquaresExample.lean
```

[The first example](../examples/safety/sound.rap) uses ordinary Raptor syntax.

```python
pure def square(x):
    return x*x

pure def energy(xs: int[], divisor):
    if divisor == 0:
        return 0
    return sum(square(x) for x in xs if x > 0) / divisor
```

The zero case returns immediately. In the other branch the divisor is known to be nonzero. The sum visits every list element at most once and includes only positive values. For the sample, the sum is 41 and integer division gives 20. The proof applies to all matching inputs, including an empty list and a zero divisor. The sample adds a separate equality between evaluation in Lean and the result observed from Raptor for that one call.

[The second example](../examples/range-sums.rap) computes the sum of a million squares. The optimized term is one integer literal, `333332833333500000`. Lean compares the actual emitted literal with a closed formula derived from the loop. Changing that literal by one breaks the equality. For `sum(i*i for i in range(n))`, the proof also covers the optimized cubic formula for an arbitrary integer parameter, including negative values.

## What a successful run means

The [projector](src/soundness.js) first requires ordinary program admission. It translates the checked bodies with optimization off and on into [the same Lean core](../proofs/soundness/Core.lean). It includes every function in the checked program. Only the proof command needs Lean.

For each function the certificate contains these proofs.

| Theorem | Guarantee |
| --- | --- |
| `programN_sound` | For every matching input, the original term evaluates to an integer. It preserves any inferred nonzero guarantee. |
| `programN_same` | The original and optimized terms have identical evaluation results for every environment and set of input buffers in the model. |
| `programN_vm_sound` | The optimized term also produces an integer and preserves its inferred nonzero guarantee. |
| `programN_bool` | Where the function returns a Boolean, the optimized result must be 0 or 1. |

The evaluator returns `none` on a missing variable or buffer, an invalid read, or division or remainder by zero. The proof rules out each of those failures. Integer arithmetic is exact and division truncates toward zero. The progress proof uses induction on expressions and finite lists. The proof of `inputs_exist` constructs matching inputs for every core context, ruling out contradictory assumptions in the model.

The JSON report identifies the source, expanded source, projected terms and certificate by SHA-256. The `scalars` and `buffers` lists give zero-based argument positions in their respective environments. Each true entry in `nz` requires a nonzero scalar. Each entry in `bounds` requires a minimum buffer length. The model can weaken a bounded scalar to an integer, or an exact length to a minimum. Raptor still checks the full source contracts at its external boundary. The theorem does not grant permission to bypass those checks.

## Coverage and limits

* The core supports integer arithmetic, comparisons, min and max, let bindings, guarded division and remainder, array lengths, constant-index reads with sufficient bounds, and finite reductions with one accumulator. It recognizes some length guards such as `if len(xs) > 0` and earlier scalar helpers. Some comprehensions and `sum(map(square, filter(even, xs)))` lower to these constructs.
* Lean checks identical terms and equality by reduction. [The square-sum proofs](../proofs/soundness/Squares.lean) also connect the evaluator to [the polynomial identities](../proofs/functional/RangeSums.lean). Other optimizations can be valid and still lack a proof rule.
* General recursion, arbitrary mutation, effects, error handlers, records, custom arithmetic policies, general dynamic indexing and resource contracts are outside this proof. The source parser, type inference, desugaring, projection, host VM, native code generation and FPGA backends still require independent validation. Execution assumes sufficient host resources. A successful proof makes no timing claim.
* A missing prover, unsupported term, failed equality or exhausted budget returns a nonzero exit code. The command only writes a certificate after Lean succeeds and refuses to overwrite existing files. Each projection is limited to 4,096 nodes and Lean has a 120-second timeout. Optional samples are limited to 16,384 characters, 256 elements per array and 4,096 monitored VM trips. Omit `--args` for symbolic checking alone.

## Regression checks

```sh
node certified/tests/soundness.js --lean
node certified/tests/sound-effects.js
node certified/tests/sound-types.js --native
node certified/tests/sound-native.js --native
node certified/tests/sound-cross.js --native
```

The first suite changes a sample answer, removes a nonzero requirement, moves a read beyond its guarded bound, and alters an optimized constant. Each change must fail Lean verification. The remaining suites exercise source-level purity, Boolean types, evaluation of expressions raised to zero, wide array storage, signed division and independent exact arithmetic comparisons. The native tests require a C++17 compiler and GMP. Set `CXX` to select a compiler.
