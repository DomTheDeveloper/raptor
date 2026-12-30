# From a Raptor loop to machine code and a circuit

Scout takes a count and a seed. A recursive chain computes a new seed. Two loops accumulate costs from the original and new seeds. The compiler can now replace all three walks with one indexed load, one multiply and one add after checking and indexing the inputs.

## Try Scout

Run these commands from the repository root on Linux x86-64 with Python, Node, GCC, GNU binutils and GMP development headers.

```sh
mkdir -p build
python3 raptor target
python3 raptor build examples/chip/scout.rap -o build/scout
python3 raptor verify build/scout
./build/scout 1000000000000 7
python3 raptor machine examples/chip/scout.rap -o build/machine
cat build/machine/disassembly.txt
python3 raptor circuit examples/chip/scout.rap -o build/auto
python3 raptor circuit examples/chip/flight.rap -o build/flight
```

The executable prints **36000000000012**. On this input the compiler uses row 12, column 7. The packed coefficients are 12 and 144. One quarter of the count is 250,000,000,000. Multiplying that by 144 and adding 12 gives the answer. The build's source cost report still describes the loop in the source language.

The standard `build` and `emit` paths recognize eligible compositions with two checked integer arguments and ordinary scalar helper entry points. On Linux x86-64 the generated C++ calls the local assembly routine. The original exact fallback handles arguments outside the fast path. Use `--original` to disable this optimization.

## What gets selected

| Command | Output and selection |
|---|---|
| `target` | CPUID vendor, family, model, stepping, virtualization flag, cache topology, compiler tuning and usable instruction features |
| `machine` | Explicit joint reduction. Writes assembly, object, shared library, relocation-free text image, disassembly, plan, coefficients and matching RTL. Declines programs outside this reduction. |
| `circuit` | Tries a three-stage pipeline. If joint reduction fails on a valid graph plan, emits parallel dataflow RTL and records the reason in `circuit.json`. Use `--parallel` to force the dataflow path. |
| `chip` | Generates the [RV64 processor and boot program](CHIP.md) for the graph instead of building a fixed datapath. |

`machine` defaults to the build host. For a portable SysV x86-64 target, add `--cpu x86-64`. Both use GNU as and ld. The guard checks the output pointer for null and checks both input domains. Callers must supply a writable signed 64-bit slot. On failure the function returns false and leaves the slot unchanged. The ABI is `bool raptor_run(int64_t arg0, int64_t arg1, int64_t *out)`. Load `machine.so` normally. The raw `machine.bin` is the exact linked text section including alignment padding and embedded data.

For powers of two the count uses shift and mask. For period `p`, let `m = ceil(2^64 / p)`. If the entire domain satisfies `max_count * (m*p - 2^64) < 2^64`, the high half of the product gives the quotient exactly. The compiler selects BMI2 MULX where available and ordinary MUL otherwise. Larger rounding error takes the DIV path. The manifest lists required features. Native table alignment follows the detected L1 data line for 32, 64 or 128 bytes. The ordinary build uses 64-byte alignment and the C++ compiler's BMI2 target flag.

## Where fusion is valid

The [graph planner](src/chip.js) checks input ranges, intermediate bounds, effects and helper calls. The [reduction](../core/phase.py) computes cycle lengths and the maximum transient from complete transition graphs. Every graph must use the same count input. The compiler rounds the transient up to a multiple of the common period. It computes exact prefix cells and, for each recurring phase, an intercept and gain per full period. Composed graph seeds must be invariant within that phase. Adding and subtracting these forms is exact. Comparisons, distances and min/max require identical slopes. Unsupported combinations decline the reduction.

Scout needs 16 rows, each with 31 seeds and one padding entry. For count n the row is `min(n, 12 + n % 4)`. The CPU reads signed 16-bit pairs. The FPGA stores just 10 and 9 bits per pair. The table budget is 16,384 cells and the expansion budget is two million work units. Flight exceeds this limit. Neither eligibility nor the clock estimate proves a globally fastest implementation.

On the phase circuit, present arguments with `start && ready` on a rising edge. A result retires with `done` two edges later. Invalid requests return `error` and zero. A synchronous reset flushes pending requests. The parallel circuit accepts one job at a time and runs independent graph calls concurrently. Always read the top module name from the manifest.

See [processor generation](CHIP.md) for the hardware contract and its limitations.
