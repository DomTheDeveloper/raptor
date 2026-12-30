# Local projects, service contracts and library builds

Run these examples from the repository root. The project uses the existing
Raptor frontend and VM. Use Python 3.11 or newer and Node.js.
[Anomaly's Blood](https://github.com/anomalyco/blood) inspired the service
providers, project testing, code navigation and incremental work.

## Read a function or run a project

```sh
./raptor map examples/services/properties.rap
./raptor show examples/services/properties.rap pages
./raptor effects examples/services/read.rap page_size
./raptor suite examples/services/raptor.json --jobs 2 --cache /tmp/my-raptor-tests
./raptor suite examples/services/raptor.json --only "round up"
```

The three inspection commands use the same JSON representation. Each function
lists parameter and result types, callers, direct calls, termination mode,
planned list slots and transitive VM services. The service names are
`Files` for file reads, `Input` for byte input and `Output` for printing or
writing integers. These facts describe the supported VM operations. They
do not certify purity of arbitrary native code or account for allocation.

The [example manifest](../examples/services/raptor.json) links local source
files in order. Raptor checks the combined program. Each entry in `allow` is
an optional upper bound on the VM services used by that function, including its
callees. An empty array rules out all three. Unlisted functions still get a
report. The example's `page_budget` calls `page_size`, so removing `Files` from
its contract fails even though only the helper reads a file.

Each test gets fresh providers. `provide.Files` maps names to text, byte arrays
or simulated errors such as `{"error":"ETIMEDOUT"}`. Absent names report a
missing file. The runner grants no host file reads to the VM. `provide.Input`
is a byte array. `provide.Output` can be `"fail"`. Expected `writes` are strings.
A test can use one of three forms.

* Supply `entry`, `args` and `expect` for an integer example. Use a decimal
  string for an expected integer outside JavaScript's safe range.
* Supply `property`, inclusive `ranges`, a `seed` and a positive number of
  `cases`. The function must return 1 for each generated tuple. A failure
  shows both the original and a smaller reproducer where possible. The
  deterministic shrinker moves individual arguments toward zero. It makes
  no global minimality claim.
* Supply a scalar `initial` state, integer `actions`, a deterministic `step`
  function of state and action, and an `invariant` returning 1. Breadth-first
  search checks the initial state too. It reports a shortest violating trace,
  an exhaustive reachable state count, or an inconclusive state limit. The
  latter two outcomes have different exit statuses. Model functions must
  use no VM services. State IDs must fit safe integers.

Independent tests run on up to `--jobs` workers. The runner joins them on
success and terminates them on timeout or failure. `--timeout` is milliseconds
per worker request, including its first compilation. The default is 30,000.
A suite fails on a test failure, timeout, VM error or incomplete exploration.

The optional trusted local cache reuses passing tests only. The key includes
the compiler, VM, runtime version, complete test including providers and
the source of every reachable function. Non-function top-level declarations
switch to a whole-source key. The program still goes through the checker.
These are local projects with the frontend's existing limits. There is no
package registry, version solver or general language-level task runtime.

## Export byte reductions

```sh
python3 bench/six/ports.py /tmp/raptor-programs
./raptor library /tmp/raptor-programs/*.rap -o /tmp/scans.so
./raptor library /tmp/raptor-programs/*.rap --target wasm -o /tmp/scans.wasm
./raptor library /tmp/raptor-programs/*.rap --watch --cache /tmp/raptor-objects -o /tmp/live.so
```

The last command builds once, rebuilds per newline on standard input and exits
at EOF. It returns one JSON result per request. The process retains checked
units and compiler configuration. Restart it after changing the toolchain.
An unchanged request checks the output hash. A failed edit leaves the previous
library in place. The optional object directory must be trusted and local.

Each input is a single certified function summing bytes or counting matches.
The first line declares the result using the existing `# ensure` form. For
compound predicates, use fully parenthesized `and` and `or` with comparisons
between the loop variable and a literal byte. The source generator includes
16 examples. Each export has the C signature
`uint64_t scan_NAME(const uint8_t *data, size_t length)`. The host supplies
readable memory. Null or lengths above 2³²−1 return UINT64_MAX. WebAssembly
uses an offset and length in linear memory and returns an i64. Use nonzero,
in-bounds offsets. WebAssembly needs Clang and wasm-ld.

The Linux x86-64 backend uses AVX-512F/BW and POPCNT when available.
It checks the classifier over 256 values before emission. A circular interval
or two case-paired intervals need just a few operations. Other sets use low
and high nibbles, or a collision-free permutation table on VBMI hosts.
Shared classifier loops are emitted once. The final memory access and the
classification both mask inactive lanes. The C backend covers other hosts,
unsupported table shapes and WebAssembly. These libraries target the build
host. General application export to WebAssembly remains open.

## Arithmetic and verification

For supported, bounded nonnegative integer loops the scalar compiler recognizes
digit sums, population counts, digit reversal and sums of first or second powers.
Digit reversal swaps pairs from an alphabet of at most 256 entries and removes
only the padding implied by the input width. The implementation keeps the
machine-word contract checks and the general exact fallback.

[ByteScan.lean](../proofs/ByteScan.lean) proves that a collision-free 64- or
128-slot table implements set membership and that counting with it agrees on
every input list. [ScalarFolds.lean](../proofs/ScalarFolds.lean) proves the
two polynomial sum identities over natural numbers. Translation from the
actual source, instruction selection, other digit identities, the ABI, and
the complete compiler are outside those theorems.

```sh
node tests/workspace.js
python3 tests/library.py
node tests/reductions.js
lean proofs/ByteScan.lean
lean proofs/ScalarFolds.lean
```
