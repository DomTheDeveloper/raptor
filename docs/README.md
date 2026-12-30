# Raptor documentation

Start with [your first program](guide.md). See [setup](../README.md#run-it) for the Linux toolchain. The main command is `./raptor`. Some technical guides invoke the lower-level Node frontend directly to inspect its analysis or run the reference interpreter.

## Language

The [source code tour](../examples/tour/README.md) has short programs you can run and modify. Start with the [basics](../examples/tour/README.md#basics) or jump to [compiler shortcuts](../examples/tour/README.md#compiler-shortcuts).

| Topic | Guide |
| --- | --- |
| Functions, locals and branches | [Accepted syntax](../certified/ACCEPTS.md) · [Checked errors](../certified/CHECKED-ERRORS.md) |
| Numbers and types | [Numeric types](../certified/NUMBERS.md) · [Type constructors](../certified/TYPE-VALUES.md) · [Arithmetic policies](../certified/POLICIES.md) · [Exact constants](../certified/EXACT.md) |
| Data and ownership | [Packed objects](../certified/FOUNDATION.md) · [Array ownership](../certified/PERCEUS.md) · [List growth](../certified/GROWTH.md) |
| Functions and effects | [Closures and pipelines](../certified/FUNCTIONAL.md) · [Projects and test providers](../certified/WORKSPACE.md) · [Plugins](../plugins/README.md) |
| Static analysis | [Bounds and safety](../certified/SAFETY.md) · [Termination modes](../certified/HALTING.md) · [Time and space](../certified/COST.md) |

## Build and verify

- [Builds, receipts and caches](builds.md) explains the CLI and the difference between reusing and replaying a build.
- [Proofs for checked programs](../certified/SOUNDNESS.md) defines the integer and array operations supported by `prove-sound`.
- [Function comparison](../certified/COMPARE.md) describes equivalence proofs, counterexamples and inconclusive outcomes.
- [Development and tests](../CONTRIBUTING.md) lists the local suites and toolchain versions.

## Compiler internals

| Stage | Source and examples |
| --- | --- |
| Recognizing a shortcut | [Work known at compile time](../examples/automatic/README.md) · [Live inputs](../examples/live/README.md) · [Repeated states](../examples/cycles/README.md) |
| Combining operations | [Kernel selection](../certified/SELECTION.md) · [Combining expressions](../certified/COMBINE.md) · [Loop fusion](../certified/FUSION.md) · [Joining loops](../certified/JOINLOOPS.md) |
| Reusing work | [Function sharing](../certified/FUNSHARE.md) · [Recursive jumps](../certified/RECJUMP.md) · [Reusing storage](../certified/SLOTS.md) |
| Native code | [Integer widths](../certified/WIDTHS.md) · [Call widths](../certified/CALL-WIDTHS.md) · [Processing columns](../certified/COLUMNS.md) |
| Hardware experiments | [Custom instructions](../certified/ISA.md) · [CPU and circuit generation](../certified/MACHINE.md) · [Processor generation](../certified/CHIP.md) |
