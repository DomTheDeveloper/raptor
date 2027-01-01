# Raptor 0.2

Raptor is an experimental programming language and compiler for Linux x86-64. Write a calculation as a loop, inspect the work the compiler can eliminate, and run the result on live inputs.

[Release notes](docs/releases/0.2.md) · [First program](docs/guide.md) · [32 runnable examples](examples/tour/README.md) · [Language and compiler](docs/README.md) · [Proof coverage](certified/SOUNDNESS.md) · [Contributing](CONTRIBUTING.md) · [MIT license](LICENSE)

## Two loops, one formula

This [Raptor program](examples/live/pair-distance.rap) adds the squared distance between every pair of points on a line.

```python
def pair_distance(n: int[0..100000]):
    total = 0
    for i in range(n):
        for j in range(i):
            total += (i-j)*(i-j)
    return total
```

At `n = 100000`, the inner loop describes **4,999,950,000 additions**. Raptor recognizes a degree-four polynomial and computes the result using a fixed number of arithmetic operations. You can choose `n` after compilation.

$$
\sum_{i=0}^{n-1}\sum_{j=0}^{i-1}(i-j)^2 = \frac{n^2(n^2-1)}{12}
$$

The compiler still checks the input bound. [See how it avoids an overflowing intermediate](examples/live/README.md) or read the [Lean proof of the identity and bounds](proofs/structure/LivePairs.lean).

## Run it

Use Linux x86-64 with Python 3.11+, Node.js 18+, GCC and G++ with C++17 support, GNU binutils, Bash and the GMP development headers. The compiler runs directly from this checkout. It uses the Python and Node standard libraries.

On Ubuntu 24.04 or Debian 12 and newer, install the prerequisites and clone the repository.

```sh
sudo apt-get install git python3 nodejs build-essential binutils libgmp-dev
git clone https://github.com/DomTheDeveloper/raptor.git
cd raptor
./raptor --version
```

From the repository root, compile the example once and try two inputs.

```sh
./raptor check examples/live/pair-distance.rap
./raptor build examples/live/pair-distance.rap -o build/pairs
./build/pairs 4
./build/pairs 100000
./raptor verify build/pairs --source examples/live/pair-distance.rap
```

The two runs print `20` and `8333333332500000000`. The final command rebuilds the executable and checks its receipt. Look for `"status": "reproduced"`. Use the same checkout, toolchain, CPU and environment for replay. Keep receipts with the binary and out of public commits. They include the source text.

```sh
./raptor plan examples/live/pair-distance.rap
./raptor run examples/functional.rap --args '[[-3,0,2,4],1]'
./raptor test
```

Look for `polynomial-jump` in the plan. The second example filters positive readings, adds one to each and sums their squares, giving `34`. The last command runs the quick checks. If a ZIP extractor dropped executable permissions, run `chmod +x raptor check.sh certified/src/raptor comparison/code/raptor comparison/code/src/link.sh` first.

## Native pipelines

The [native pipeline compiler](native/README.md) builds checked byte transforms for SQLite scans, FFmpeg video processing and gzip streams. It has a separate Linux x86-64 build with AVX-512 requirements. See the [programs](native/programs/) and [execution-time comparisons](native/speed/specialized/README.md). The standard CLI above keeps its existing prerequisites.

## Try the examples

Start with the [source code tour](examples/tour/README.md). Each example includes inputs, the expected answer and a short explanation. Run any of these from the repository root.

```sh
./raptor run examples/tour/basics/clock-shift.rap --args '[22,5]'             # 3
./raptor run examples/tour/collections/count-peaks.rap --args '[[1,4,2,5,3]]' # 2
./raptor run examples/tour/pixels/alpha-blend.rap --args '[220,40,128]'       # 130
./raptor run examples/tour/shortcuts/drum-machine.rap --args '[1000000000000,7]' # 250000000000
```

The last program describes a trillion clock ticks. Run `./raptor plan examples/tour/shortcuts/drum-machine.rap` and find `orbit-fold` to see how Raptor uses the repeating 16-step pattern.

## Explore the language

| Try | What to look for |
| --- | --- |
| [Checked functions](certified/CHECKED-ERRORS.md) | State a precondition, guard an operation or return a named error. |
| [Arithmetic policies](certified/POLICIES.md) | Decide what happens when a number exceeds its range. |
| [Functions and iterators](certified/FUNCTIONAL.md) | Capture an offset in a closure and combine filter, map and sum into one pass. |
| [Compile-time evaluation](examples/automatic/README.md) | Follow a fixed calculation from source to its precomputed result. |
| [Reproducible builds](docs/builds.md) | Inspect generated code, cache results and replay an optimized build. |
| [Hardware generation](certified/CHIP.md) | Turn a supported program into Verilog and an RV64 boot program. |

## Status and limits

This is a developer preview. The compiler can reject programs when it cannot establish a required bound or termination argument. Native builds target the build CPU. Some programs run through the bundled VM. The specialized graph backend requires AVX-512 VBMI, BW and VL.

Build replay checks reproducibility. The optional [Lean checks](certified/SOUNDNESS.md) cover specific source operations and transformations. They do not establish correctness of the whole compiler, native toolchain or hardware. Use trusted source trees, plugins and caches.

Start with the [walkthrough](docs/guide.md) or run `./raptor --help`. Raptor is distributed under the [MIT License](LICENSE).
