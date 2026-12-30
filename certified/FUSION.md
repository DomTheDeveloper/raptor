# Raptor execution optimizations

The compiler tries these passes after checking the source. Precomputation can increase build time and the size of the executable.

## Work that disappears

Run these commands from the repository root.

```sh
python3 raptor build examples/precompute.rap -o /tmp/squares
/tmp/squares
python3 raptor verify /tmp/squares
python3 raptor debug examples/precompute.rap --step
```

The [source](../examples/precompute.rap) sums the squares of 0 through 49,999. The compiler simplifies the range sum and emits the decimal bytes for `41665416675000`. Inspect `ir.detail.precomputed` in the build receipt. Its single evaluation step reflects the simplified expression. The executable still checks the argument count and handles write failures.

In the debugger, Enter advances one statement, `c` traces to completion, and `q` stops. Use `--args '[17]'` for a single input. The checked VM prints the line and current variables to stderr before execution. This mode targets computational kernels, disables polynomial identities and native code generation, and has a configurable statement limit. Compiler-generated checks or synthetic statements can share a line.

## Decisions made by the compiler

- A closed, single-function scalar program can be evaluated within 300,000 metered steps. Helper calls, external I/O and services are excluded. An unavailable result, a large value or a budget miss declines specialization.
- When all reads of the input are remainders of the same nonnegative integer, compute a common period and evaluate one admitted representative per class. Up to 16,384 byte results and six million VM steps are allowed. This only applies to pure expressions and scalar loops. It preserves argument validation and never derives results from benchmark inputs.
- An affine increment over a counted range becomes a product and a triangular number. Independent scans over the same input can share one traversal and one element load. Bounds cover every partial result. Functions needing wider arithmetic can retry on the existing exact path.
- Bounded divisions, digit sums, nearest-even rounding and weighted interpolation use integer identities, small tables or multiply-and-shift sequences. The original input checks remain ahead of the operations.
- A read-only scan over text or a bounded array of `u8`, `i8`, `u16` or `i16` can use AVX2. Nested arithmetic, comparisons, masks, conditional updates, sums, minima and maxima are supported when all intermediate lanes are safe. Adjacent products and additions use VPMADDWD on eligible short byte sums of squares and position-weighted sums. The last load stays inside the buffer and masks duplicate elements.
- A decimal scanner estimates run density in the first 256 bytes. On dense data it classifies the following four bytes in parallel and sums the units, tens, hundreds and thousands contributions separately. The tail starts at the first unprocessed position. A byte drop of 255 is already maximal, allowing immediate completion.
- General callable vector loops check CPU support and keep the scalar tail. The freestanding executable and specialized dot-product paths use the compilation target. Unsupported dependencies, mutation, unproved ranges and unsafe inactive branches retain other existing lowerings. This is a restricted loop compiler.

## A registered FPGA lookup

```sh
python3 raptor emit-rtl examples/dot-rom.rap -o /tmp/score.v
sh tests/fusion/ice40.sh
```

The optional exporter takes a pure single-function program with one full-domain byte input. It requires successful exact execution for every input, unsigned results fitting 64 bits and at most 20 million metered VM steps across the domain. It emits a rising-edge Verilog ROM with no reset. The first valid result is available after the first active edge. It refuses to overwrite the destination.

The [example](../examples/dot-rom.rap) sums `x*x + i` over 10,000 iterations, then takes the remainder modulo 65,536. All 256 inputs took 12,801,024 VM steps in total. Yosys 0.52 proved via SAT that the registered result equals `(10000*x*x + 49995000) % 65536` for arbitrary byte input and arbitrary initial registers. Synthesis for iCE40 mapped the table to **one SB_RAM40_4K block**. The SAT check covers the generated RTL before technology mapping. Clock frequency, I/O cost, placement and physical board execution remain unmeasured. This path is self-contained and does not invoke Optimal or Forge.

## Reproduction and proof boundaries

```sh
set -e
for f in proofs/fusion/*.lean; do lean -DwarningAsError=true "$f"; done
for t in freeze collapse loopvector instructionfold; do node "certified/tests/$t.js"; done
for t in moments windows reductions standalone; do node "tests/$t.js" --native; done

BENCH=1 node certified/tests/collapse.js
```

The [Lean files](../proofs/fusion) prove range and scan identities, machine bounds, lane widening and reassociation, reciprocal arithmetic, the two example formulas, representative selection, decimal truncation and tail coverage. They assume the applicable hypotheses. The JavaScript recognizers, VM implementation, C++ compiler, processor and physical FPGA are outside the proof. Differential tests check generated code against the VM and independent references. The local address and undefined-behavior sanitizer runs disabled leak detection because the tracer blocks LeakSanitizer.
