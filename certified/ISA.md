# Raptor custom instructions

The optimizer recognizes small deterministic state machines and packs finite classifiers. The ordinary build selects a CPU implementation automatically. Use `raptor isa` to inspect the selection, export a checked kernel, tune a shared library or build an RV64 extension. All commands below start in the repository root. Pick an empty output directory.

## Try one trillion iterations

```sh
mkdir -p build/orbit
src=examples/cycles/rotor.rap
./raptor isa "$src"
./raptor build "$src" -o build/orbit/rotor
./raptor verify build/orbit/rotor
build/orbit/rotor 1000000000000 42
```

The last command prints **560384615385551**. Both inputs are supplied at runtime. The original [source loop](../examples/cycles/rotor.rap) changes a state and adds its new value to a running total. Every possible seed reaches a cycle. For seed 42 the original graph has eight initial steps and a 13-step cycle worth 7,285 per turn. A division and two prefix sums suffice once the compiler has built the tables. The complexity estimates in the standard build describe the source program. The optimized plan is recorded separately under `ir.detail.symbolic`.

## What the compiler accepts

[Discovery](src/orbitplan.js) inspects a checked scalar entry with two bounded, nonnegative integer parameters. The count can reach 2⁶³−1. The initial state must lie in 0 through at most 4,095. The transformer evaluates one transition for **every** incoming state with a symbolic step counter and sum. Transitions can contain conditionals, pure helpers and bounded inner loops. They must remain inside the state domain. A running total may receive a signed increment but cannot determine the transition. The matcher also accepts eligible recursive functions after the frontend has lowered them to a loop. Try [the loop](../examples/cycles/orbit-loop.rap) and [its recursive version](../examples/cycles/orbit-tail.rap), whose parameter order differs.

- `ORBIT.SUM` computes the additive result starting at zero.
- `STATE.ADVANCE` returns the final state. It sums successive state differences and adds the seed. See [chain](../examples/cycles/chain.rap).
- The compiler declines transitions with external effects, unsupported contracts, a changing bound, other live state, an unsafe intermediate or excess compilation work. Normal lowering remains available, including runtime cycle detection. Use [the debugger](src/debug.js) to step the original code.

[CPU code generation](src/orbit.js) groups states with identical streams of future weights. Refinement stops at a fixed point or uses the original graph. Each seed has a path to one of the cycles. The compiler shares cycle prefixes, selects storage widths, proves conservative signed intermediate bounds and caps the compact arrays at 256 KiB. On the rotor, 1,009 seeds compress to 746 classes, four periods and a maximum transient of 39. The original state graph reaches a period within 40 steps.

A common-depth layout can spend more memory to turn every short count into a single indexed read. For eligible periods the long path forms one 128-bit product. Its high half counts complete turns. The top bits of the low half index a rearranged table of partial sums. The compiler checks that rounding the reciprocal cannot change either value. It retains ordinary division for bounds that fail the reciprocal condition.

## Export and measure on the compiling CPU

```sh
./raptor isa examples/cycles/rotor.rap --spec build/orbit/graph.json \
    --header build/orbit/rotor.hpp --native build/orbit/rotor.so
```

The header exposes `raptor_run_try` in source argument order. A caller can keep a `RaptorOrbitCell` per item to reuse a previous successful value when both arguments match. The opt-in `update(a,b,&out,&reused)` preserves the last valid entry on failure. Do not share a mutable cell between concurrent writers.

The native orbit library exports `extern "C" bool raptor_run(int64_t, int64_t, int64_t*)`. It checks inputs and leaves the output untouched on failure. On Linux set `CXX` to a C++17 compiler supporting 128-bit integers. Selection measures the default, compact, common-depth, division and uniform variants on warm batches of 8,192 inputs. Some variants coincide on smaller graphs. Each batch includes single steps, short counts, random counts and the maximum. A separately computed powers-of-two oracle checks every timed answer. The implementation must beat the default by more than 2% on a fresh input set to replace it. Compiling with `-march=native` targets the build CPU. Rebuild on a different CPU. Ordinary builds remain deterministic and skip the timing experiment.

## Other instruction families

```sh
./raptor isa examples/automatic/fizz100.rap
./raptor isa examples/automatic/partial.rap
./raptor isa examples/automatic/jump.rap
./raptor isa examples/cycles/orbit-classify.rap --native build/orbit/classes.so

```

| Operation | Meaning |
|---|---|
| `OUTPUT.CONST`, `OUTPUT.TABLE` | Precompute the observable bytes for fixed inputs or a finite family. |
| `LOOP.FOLD`, `RECUR.JUMP`, `CYCLE.JUMP` | Identify arithmetic jumps, recurrence lowering or runtime detection of a repeated live state. |
| `FUSED.CALL`, `LOOP.FUSE`, `LOOP.SIMD` | Report existing call simplification, loop fusion or vectorization. |
| `MATCH.MANY` | Enumerate a pure finite classifier with at least three comparisons, up to 4,096 inputs and 2–16 output labels. Pack label indices into 1, 2 or 4 bits. |
| `MEM.TRANSFORM` | For a full-domain u8 classifier with byte results, export an in-place map as `bool raptor_transform(uint8_t*, size_t)`. |
| `FILTER.REDUCE`, `PACK.EVAL` | Identify a byte-pair reduction or a packed arithmetic operation. |

Use `./raptor build` to compile a byte-pair function. For these functions, `isa` can inspect the operation and `--sum` selects reduction analysis. Native ISA export supports orbit kernels and in-place byte classifiers only.

## RV64 hardware

```sh
./raptor isa examples/cycles/rotor.rap --rtl build/orbit/unit.v --asm build/orbit/unit.S
node certified/tests/orbitrtl.js --assemble --synth

```

Each unit implements one graph. The paired assembler wrapper uses the same graph digest and reorders the two arguments if necessary. The instruction is custom-0, funct3 and funct7 zero, with count in rs1 and state in rs2. The source-order wrapper for the rotor emits `.insn r 0x0b, 0, 0, a0, a0, a1`. It needs a processor with this exact extension. An invalid count or seed raises a unit error. The [softcore](hardware/orbit/raptor_core.v) stops on that fault and suppresses the write. The [unit](src/orbitrtl.js) uses finite prefix tables, binary lifting for short paths and a radix-4 divider for long paths. Its execution can take several clocks. Other virtual operations remain software lowerings.

## Verification

The CPU and RTL tables are generated independently from the same checked graph. The proofs below concern transformations in a model. Run the tests separately to check the implementation.

```sh
node certified/tests/orbitplan.js
node certified/tests/orbit.js
node certified/tests/packedclasses.js
python3 certified/tests/isa.py
for proof in OrbitFold OrbitPhase PackedClasses
do
    lean -DwarningAsError=true "proofs/structure/$proof.lean"
done
```
