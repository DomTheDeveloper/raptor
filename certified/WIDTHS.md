# Choosing integer widths

Raptor can specialize straight-line integer functions from their admitted input ranges. The program chooses the arithmetic policy. The compiler chooses representations that preserve that policy.

```raptor
def average(a, b):
    require a >= 0 and a <= 255
    require b >= 0 and b <= 255
    return (a + b) / 2
```

This [example](../examples/byte-bounds.rap) and its [typed equivalent](../examples/byte-average.rap) produce the same packed function. For inputs 250 and 255 the answer is 252. A byte-sized intermediate would lose the carry. The processor's unsigned byte average rounds the odd sum up to 253, so Raptor corrects the result with the low bit of the exclusive OR.

| Decision | Inferred result for the example |
| --- | --- |
| Mathematical meaning | Integer sum followed by division that truncates toward zero |
| Storage | Two unsigned byte inputs and an unsigned byte output |
| Execution | Unsigned 32-bit scalar operations, respecting C++ integer promotions |
| Intermediates | The sum is in 0–510 and requires nine value bits. The scalar plan stores it in a 16-bit value. |
| Vectorization | A direct widening strategy fits 16 lanes. The corrected AVX2 average processes 32 byte pairs per instruction group. |

## Use the compiler

From the repository root run the following commands. The output path must be new.

```sh
python3 raptor widths examples/byte-bounds.rap
work=$(mktemp -d)
python3 raptor emit-batch examples/byte-bounds.rap -o "$work/average.cpp"
g++ -O3 -std=c++17 -shared -fPIC "$work/average.cpp" -o "$work/average.so"
```

The width report gives a scalar candidate, including per-operation intervals and types. Its `vector` field is the theoretical lane count at the peak operation width. The separate `batch` field identifies the actual supported packed entry. A null field means the corresponding optimization declined. A previously proved whole-function identity or finite table can take priority over a scalar candidate.

The checked native emitter uses scalar specialization automatically where the existing entry guards cover the plan. Inputs that fail machine guards return to the original exact path, which enforces the program's contracts. The batch export maps a checked function across two arrays. The caller provides the buffers. See the [batch dispatch tests](tests/lanes.js). Build the dispatching translation unit for the baseline CPU. The AVX2 function enables the instruction set locally. Define `RAPTOR_NO_AVX2` to exercise its portable implementation.

## What is covered

- [Width inference](src/width.js) uses integer intervals on constants, parameters, local assignments and the operations `+`, `-`, `*`, `/`, `%`, `min` and `max`. It accounts for signedness, implicit division in a remainder, and whether zero is possible. The scalar emitter casts operands before arithmetic. Existing explicit wrapping and clamping stay at their original points of evaluation.
- The planner supports 8-, 16-, 32- and 64-bit input and output storage and intermediates through 128 bits. It declines missing bounds, unsupported effects, unresolved relational requirements, unsupported control flow and excessively large traces. Other existing compiler paths remain available. Packed inputs and outputs use the selected widths. Register allocation and spill sizes remain up to the native compiler.
- [Packed operations](src/lanes.js) cover unsigned 8-, 16- and 32-bit exact widened sums, averages, modular sums and saturating sums. A complete input domain is required because the exported function has no per-element error channel. Aliased inputs are allowed. The output must be disjoint from both inputs. The caller supplies valid lengths and storage.
- [Sliding windows](src/windows.js) can widen 16 adjacent byte positions to unsigned 16-bit lanes. A checked nonnegative term with upper bound B permits at most floor(65535/B) terms in each lane before widening the reduction. The prefix handles initial history, and the tail never reads past the input. This separate stream path uses the native build's AVX2 target flag and has a portable implementation for baseline builds.
- [Remainder loops](src/arithfold.js) retain two unsigned 32-bit values when the input ranges prove that they fit. An eligible final common-multiple expression divides first and multiplies in a wider type. The guard on the output bound and the zero case stay explicit.

These features cover the checked native compiler and its batch exports. They do not turn every source-language number into a machine integer or change the existing meaning of division. The [compile-time exact reader](EXACT.md) handles fractional mathematical constants separately.

## Proof and tests

[Lean models](../proofs/widths/) cover selected width and arithmetic rules. The parser, source translation, C++ emitter, external compilers and physical processors remain trusted. These models establish neither optimal speed nor a physical memory bound.

```sh
node certified/tests/width.js
node certified/tests/lanes.js
node certified/tests/width-integration.js
node tests/windows.js --native

```
