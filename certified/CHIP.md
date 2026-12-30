# Compile a Raptor program into a processor

From the repository root, give the compiler a source file and a fresh directory. Use Python 3.11+ and Node. The last function is the entry point.

```sh
mkdir -p build
./raptor chip examples/chip/scout.rap -o build/scout-chip
cat build/scout-chip/boot.S

```

This produces a Verilog design and its boot program. It does not synthesize a bitstream or program a board.

## What runs

[Scout](../examples/chip/scout.rap) takes a count and a seed. It computes a recursive update, sums a loop from the initial seed, sums that same loop again from the new seed, then adds both totals. The compiler discovers two finite transition graphs with 31 states each. The second graph serves both sums.

| Boot word | Effect |
|---|---|
| `00003183` | Load count into x3 |
| `00803203` | Load seed into x4 |
| `0041828b` | STATE.ADVANCE computes the new seed in x5 |
| `0241820b` | ORBIT.SUM replaces x4 with the first total |
| `0251828b` | ORBIT.SUM replaces x5 with the second total |
| `0452028b` | Checked ADD returns the answer in x5 |
| `00100073` | EBREAK stops execution |

For a count of **1,000,000,000,000** and seed **7**, the expected result is **36,000,000,000,012**. A custom operation may take multiple cycles. The core waits for each result before issuing the next operation.

[Flight](../examples/chip/flight.rap) uses two 1,009-state graphs. [Split](../examples/chip/split.rap) takes a different path. It inlines a three-argument helper, collapses `max(a,b) - min(b,a)` into a single checked ABS.DIFF, and reuses the result for the swapped arguments. That example issues six custom operations across SUB, ABS.DIFF and ADD.

## Processor contract

- `processor.v` contains the specialized [RV64 subset core](hardware/orbit/raptor_core.v), synchronous boot ROM, registers, spill memory, dispatch logic, generated units and top module `raptor_chip`. The core executes a fixed program. There is no OS, general RV64 ISA or external instruction loader.
- `boot.S` and `boot.hex` give the assembly and ROM words. Custom instructions use the RISC-V custom-0 opcode 0x0b, funct3 zero and up to 16 locally assigned funct7 values. A tag is meaningful within its own image. Existing CPUs need a software implementation or a compatible extension to execute these operations.
- `chip.json` lists input bounds, execution order, operand ranges, reuse, spill count, result register, opcodes and digests. `graphs.json` holds full unit definitions. The compiler builds them directly from source.
- Pulse synchronous reset before use. Supply `arg0` and `arg1` with `start && ready`. Sample `result` and `error` on `done`. Reset cancels in-flight work. Failed jobs return zero with the error flag. x0 never receives a write. Two scratch registers leave 29 general registers and up to 254 simultaneous spill slots.

## Admission and limits

The supported entry is pure and finite, with two bounded, nonnegative signed-word inputs and an unrestricted integer return. The compiler accepts straight-line scalar assignments, helper calls, addition, subtraction, min, max, fused absolute difference, and the [recognized loop and recursion forms](ISA.md). The dispatch fabric also implements LT and EQ, but Boolean-return entries are outside this source contract. The planner limits expanded expressions to 512 nodes and inline nesting to 32 frames.

Finite-state recognition must establish a count-independent transition for every admitted seed. The compiler bounds helper arguments, partial sums and each scalar intermediate using exact integers. If an intermediate might overflow, compilation declines even if a later operation could discard it. Interval analysis can reject valid programs when correlated inputs have loose bounds. Unsupported effects, control flow or unproved domains produce diagnostics. Use the normal Raptor execution path for those programs.

## Reproduce the checks

In an executable checkout, install Icarus, RISC-V GNU binutils and Yosys with Xilinx simulation cells. The tests here use `riscv64-unknown-elf-` or `CROSS_COMPILE` for binutils. Run the Lean commands with Lean 4.33.1.

```sh

python3 certified/hardware/chip/test_boot.py
python3 certified/tests/chip.py
python3 certified/tests/chipmux.py
python3 certified/tests/chip_net.py
for f in proofs/structure/Chip*.lean; do lean -DwarningAsError=true "$f" || exit 1; done

```
