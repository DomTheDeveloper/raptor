# Automatic native optimization

Run these commands from the repository root on Linux with Node, Python, GCC and GMP installed.

```sh
./raptor cpu
./raptor build examples/automatic/jump.rap -o /tmp/jump
/tmp/jump 1000000 7 2
./raptor verify /tmp/jump
```

The executable prints `1500000500007`. The final command rebuilds the program and checks the executable against its receipt. The compiler chooses a checked expression for this recurrence. If an intermediate exceeds the chosen width, the original exact path is still available.

| Example | What the native compiler can do | Example input | Output |
|---|---|---|---:|
| [jump](RECJUMP.md) | Replace a tail recurrence with its finite difference expansion | 1000000 7 2 | 1500000500007 |
| [address](COMBINE.md) | Cancel equal polynomials and expose one scaled addition | 6 7 | 51 |
| [joined](JOINLOOPS.md) | Fuse independent reductions over the same input | RAPTOR | 559 |
| [reuse](SLOTS.md) | Give three non-overlapping arrays a single backing allocation | 5 | 2313 |
| [recover](FUNSHARE.md) | Share and cancel exact arithmetic across pure helper calls | 4294967295 18446744073709551615 | 4294967296 |

The [programs](../examples/automatic/) use ordinary Raptor syntax. No benchmark identifiers, timed user programs or compiler switches are required. The recognizers reject unsupported shapes. Checks, aliases, effects and bounded arithmetic can prevent simplification. Concurrently live distinct values cannot safely occupy the same bytes.

## Target selection

`./raptor cpu` displays the build host and native flags. The native C++ path uses the host ISA. On x86 it selects 512 bits when AVX2 and AVX-512 F, BW, DQ and VL are present, 256 bits for other AVX2 targets and 128 bits otherwise. Other architectures keep the compiler's native policy. An explicit SIMD path also checks the compiler feature macros. Generated binaries can require the build machine's ISA.

For an optional measurement, pin the process to a representative core and run `./raptor cpu --calibrate`. The tool checks the output of two fixed kernels on resident words and packed bytes. Seventeen paired measurements per kernel compare 256 and 512 bits, alternating order after two warmups. The geometric mean of the two median time ratios must exceed 1.03 for 512 bits to win. Otherwise a compatible machine uses 256 bits. The saved report is keyed by the CPU, compiler and probe source. A missing or invalid report leaves the hardware choice in force. The schedule is part of the build receipt and the precompiled header key. No per-program optimum is guaranteed.

The [Lean models](../proofs/structure/) cover specific arithmetic and loop transformations. Compiler heuristics and target selection are outside these models.

## Move fixed output into the executable

Write the loop normally. With the limit set to 100 in [fizz100.rap](../examples/automatic/fizz100.rap), the compiler can determine every printed line. Run these commands in the repository root.

```sh
./raptor build examples/automatic/fizz100.rap -o /tmp/fizz100
/tmp/fizz100
./raptor verify /tmp/fizz100
python3 -c 'import json; print(json.load(open("/tmp/fizz100.cert.json"))["ir"]["detail"]["precomputed"])'
```

The compiler's checked VM evaluates the function once and captures the lines in memory. Its receipt records 1,341 steps, 100 records, 413 bytes and their SHA-256. The native binary stores those bytes as a constant and sends them after argument validation. Linux x86-64 normally needs one output write. A short write advances by the number of bytes accepted. An interrupted write retries.

[fizz-singleton.rap](../examples/automatic/fizz-singleton.rap) has a parameter whose type permits exactly 100. That program still requires an argument and rejects 99. [Fizz.rap](../examples/Fizz.rap) accepts a variable limit and keeps the runtime computation.

The pass accepts one finite function with scalar control flow, exact integers and printing. Parameters must have nonnegative singleton domains within signed 64-bit range. It declines external input, unsupported operations, empty output, more than 256 syntax nodes, over 300,000 VM steps, observed integers above 4,096 bits or output above 65,536 bytes. Ordinary compilation remains available. The observable property here is the final successful byte stream. Intermediate line visibility, timing and write boundaries can change.
