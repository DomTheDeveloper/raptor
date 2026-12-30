# Reproducing the Raptor language audit

This audit follows [Luke Hutchison’s checklist](https://github.com/ZedPL/language-debugging-checklist) on Linux x86-64. It concentrates on observable semantics, agreement between implementations and reproducible test failures. The baseline is Raptor commit `be861b3`.

## Run the tests

Follow the [build instructions](../README.md#run-it). Work in a trusted checkout. The extended tests compile and execute programs locally. Allow extra time and memory for GCC, GMP and the sanitizers. Run the two large commands separately on a small machine.

```sh
./raptor test --full
python3 scripts/lh-audit.py --all --log /tmp/raptor-audit.json
```

The JSON destination must be new. The runner saves each command, exit status, elapsed time and output. By default it starts one test at a time. With `--jobs 2` small suites overlap, while the largest native and solver tests run separately. A negative exit number records a signal. Investigate the cause and rerun that command on its own. An interrupted test provides no verdict.

For just the six focused suites, use `python3 scripts/lh-audit.py`. They also run at the end of the full check. The extended run includes those suites with a larger numerical corpus. Counts overlap across the commands.

## Regressions to keep

| Area | Examples and expected behavior |
| --- | --- |
| Tokens and types | Reject a keyword glued to a number. Check the operand of both negations. Only record constructors take named values. Preserve the result of a 2,032-operand subtraction. |
| Evaluation order | Evaluate both grid indices once. Construct all list elements and both range bounds in order. Preserve a leading `pop` when a later loop condition is false. Bind an effectful middle operand of a chained comparison to a local first. |
| Arrays | Apply a helper’s preconditions before copying its list argument. Preserve its caller’s length and check the contract at each call. |
| Arithmetic | A nonzero divisor with range 0 through 255 is at least 1. Apply wrap and clamp consistently to closed expressions. A mixed checked choice reports overflow or underflow using its result type. |
| Command line | Count arguments before adding fuel. Distinguish integer arrays, text bytes and decimal strings. Check embedded zero bytes, escaped surrogates, 5,000-digit integers, native error status and verified replay. |
| Project tests | Reject a blank expected integer. Recompute results for damaged entries, inlined recursive partners and changed inferred signatures. Preserve an exact integer on a cache hit. |
| Code generation | Retry the checked source loop if a rewritten range sum has intermediates too large for a word. Retain the input checks. Keep the exact arithmetic fallback available. |

The seven baseline failures in the supplemental JavaScript suites included stale expectations about the compiler’s intermediate forms. The revised tests separate required behavior from the stage under inspection. For example, a period of 60 can use 64 physical buckets. The tests check both the compact remainder table and the bucketed lookup, including values near the upper input bound. For a loop whose termination is unproved, the array suite checks the plain declaration’s refusal and exercises the explicit `mayhalt` variant with and without sufficient fuel.

## Inspect a compilation and compare implementations

```sh
out=$(mktemp -d)
node tests/lh_scaling.js --dump examples/live/pair-distance.rap > "$out/stages.json"
./raptor plan examples/live/pair-distance.rap > "$out/plan.json"
python3 tests/lh_backends.py --timed --keep "$out/bytes"
objdump -d -M intel --disassemble=scan_digits "$out/bytes/native.so"
objdump -d -M intel --disassemble=bench_digits "$out/bytes/c.so"
node tests/lh_scaling.js --strict
```

The stage dump covers tokens, parsed nodes, checked and optimized trees, and the regular C++ emitter. The public plan records the selected build path. The inspection API does not authorize execution of an unchecked tree.

The byte test uses 16 reductions. For each it covers 256 individual bytes plus 27 lengths at four offsets. It compares a checked VM without optimization, an independent C implementation at `-O3`, Raptor’s portable C output at `-O0` and `-O3`, and the native library. The timing mode alternates the C and native call order, discards warmup and reports the median of ten batches of 16 calls. These are warm calls on a particular CPU. Build times include different amounts of frontend work.

For scaling, use an idle pinned CPU where possible. The test compares 24 and 192 statements in two generated families. It measures cumulative stages and VM execution, checks both optimized and unoptimized answers and times a quadratic control. A ratio over 9.5 fails strict mode. Passing this small sample cannot establish an asymptotic bound.

## What remains outside this audit

The focused suites sample a subset of the [full checklist](https://github.com/ZedPL/language-debugging-checklist/blob/main/SKILL.md). They do not establish universal soundness, leak freedom or target parity. Separate work is needed for whole-tree coverage, independent multi-vendor review, full floating-point oracles, cross-platform execution, extensive profiling, leak analysis and hardware verification. The [contributor guide](../CONTRIBUTING.md) lists the additional toolchains for hardware, Wasm and theorem checking.
