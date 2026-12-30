# Optional compiler plugins

These two experimental packages are separate from the Raptor language and standard library. You can remove this directory and use stock Raptor. Neither package loads by default. Imports, declarations and build receipts cannot activate a plugin.

Run these commands from the repository root.

```sh
./raptor --plugin inverse run plugins/inverse/examples/inverse.rap --args '[144]'
./raptor --plugin perf check plugins/perf/examples/energy.rap
```

Pass each `--plugin NAME` before the command. For a file that uses both, use `./raptor --plugin inverse --plugin perf check program.rap`. The Node CLI takes the same flags. Plugin builds use the checked general frontend on one source file. They support watch mode. The separate multi-file incremental mode and specialized frontends do not run plugins.

For a saved build, repeat the same flags in the same order when using `verify` or `exec`. The build cache tracks the selected packages and their contents. An unrelated plugin change leaves stock builds alone.

```sh
./raptor --plugin inverse build plugins/inverse/examples/inverse.rap -o frame
./raptor --plugin inverse verify frame
```

## Keep a loop simple

[Energy](perf/examples/energy.rap) accepts a list of integers, keeps the positive values and sums their squares.

```python
from perf import single_pass, no_alloc

@single_pass
@no_alloc
pure def energy(xs: int[]):
    return sum(x*x for x in xs if x > 0)
```

```sh
./raptor --plugin perf check plugins/perf/examples/energy.rap
./raptor --plugin perf run plugins/perf/examples/energy.rap --args '[[-2,3,4]]'
```

The result is 25. Replacing the generator with a temporary list violates the storage contract. Calling a helper that scans the input twice violates the traversal contract. A diagnostic includes the rule and the offending line, plus the call path for a violation inside a helper.

### What the perf plugin checks

Import any combination of the following decorators. Each goes on its own line above a function. They can accompany `pure def`, `@pure` and `@effects(...)`.

| Rule | What the compiler checks |
| --- | --- |
| `single_pass` | At most one forward loop along any accepted path. The checker adds sequential scans and takes the maximum across exclusive branches. It conservatively rejects indexed reads, writes, nested loops, general while loops and recursion. |
| `constant_space` | A fixed bound on auxiliary Raptor storage slots. Fixed arrays can qualify. Growing lists, recursive calls and mutable input buffers are rejected. |
| `no_recursion` | No reachable recursive call, including mutually recursive helpers. |
| `no_division` | No division or remainder in the checked operations, including operations introduced by a VM rewrite. |
| `no_copy` | No aggregate buffer copies. Read-only inputs can be borrowed. A fresh fixed scratch array can qualify when it is the only buffer. Ambiguous materializations are rejected. |
| `no_alloc` | No new Raptor arrays, lists, records or private copies of mutable input buffers. |

These are structural checks on Raptor operations. The plugin runs them after lowering iterator expressions and again after VM optimization. It checks each concrete specialization of a higher-order function, including its callees. Unknown storage effects can cause conservative refusals. The checks count a scalar as one abstract slot regardless of its magnitude. They exclude external input validation, call-frame implementation, runtime bookkeeping, exact-integer memory, native instruction selection and physical execution time. In particular, GMP can allocate memory for an exact integer in a function marked `@no_alloc`. The decorators do not produce Lean proofs of physical resource use.

## Derive an inverse

[The offset example](inverse/examples/inverse.rap) declares a function and its inverse.

```python
def offset(frame):
    return 16 + 64*frame

frame = inverse(offset)
```

```sh
node certified/src/raptor --plugin inverse run plugins/inverse/examples/inverse.rap '[144]'
node certified/src/raptor --plugin inverse run plugins/inverse/examples/inverse.rap '[145]'
```

Every frame has a unique offset. Only some integers are offsets. The first call recovers frame 2. The second returns `NotFoundError`. A caller must handle or propagate that result.

```python
def lookup(position):
    match frame(position):
        ok(n):
            return n
        err(NotFound):
            return -1
```

Here the caller chooses a fallback. If negative frames are meaningful, preserve the distinction by returning `Result[int]` and using `return frame(position)?`.

For a plain integer function `a*x + b`, a slope of 1 or -1 gives a total inverse returning `int`. Other nonzero slopes give `Result[int]`. The plugin computes coefficients once from a supported expression and emits ordinary checked Raptor code. It never enumerates possible inputs.

* A proven collision produces `NotInjectiveError` with two different inputs and one output. Squaring integers loses the sign, so -1 and 1 both produce 1.
* An unsupported derivation produces `InverseUnknownError`. Cubing is injective over integers even though this version cannot derive its inverse.
* The current domain is one unbounded integer parameter and a single return expression. Bounded parameters, arithmetic policies, effects and general recursion are outside this derivation.

[Inverse.lean](inverse/proofs/Inverse.lean) proves the integer model's round trip, uniqueness, negative-slope behavior and precise condition for an absent inverse result. It also proves families of collision witnesses. The coefficient parser and code generator remain trusted.

## How the host loads packages

The compiler resolves a local name to `plugins/NAME/index.js`. Only enable packages you trust. Plugin code runs with the compiler's permissions. Keep dependencies inside the package so the build cache can track them.

The Node host selects packages once before loading the engine. The optional `prepare` hook receives tokenized rows and a diagnostic function. It can return a state object with replacement `rows`, or skip the source by returning nothing. The `expand` hook runs after effect annotations are parsed. The `inferred`, `ordered` and `lowered` hooks inspect functions at successive phases with that source's state. The `optimized` hook receives the final functions and diagnostic function. These hooks are experimental.

## Run the checks

```sh
python3 plugins/test_plugins.py
node plugins/perf/tests/syntax.js
node plugins/perf/tests/contracts.js --native
node plugins/inverse/tests/inverse.js --native
lean -DwarningAsError=true plugins/inverse/proofs/Inverse.lean
```
