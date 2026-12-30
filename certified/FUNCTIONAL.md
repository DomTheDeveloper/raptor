# Functional programming in Raptor

A function can take another function, return a closure, or use one to transform data. Raptor resolves the callable at compile time. Captured values can come from input at runtime.

## Start with a sum

```raptor
def calculate():
    return sum(x*x for x in range(1_000_000))
```

Run [this program](../examples/range-sums.rap) with `node certified/src/raptor run examples/range-sums.rap '[]'`. Raptor computes **333332833333500000** at compile time. The compiled function loads the result and returns.

With a runtime bound, the sum can still lose the loop.

```raptor
def even_squares(n):
    return sum(x*x for x in range(n) if x % 2 == 0)
```

For `n = 7` the values are 0, 2, 4 and 6. Their squares sum to **56**. Raptor counts the even indices, then evaluates four times the ordinary square sum at that count. Negative and empty ranges return zero. Checked native code uses one input bound when it can cover every intermediate. Larger values retry with exact integers.

With data supplied by a caller, keep the type simple.

```raptor
def energy(xs: int[]):
    return sum(x*x for x in xs if x > 0)
```

Raptor can infer the array here if you write `def energy(xs)`. The compiler can combine the filter, multiplication and sum into a single reduction. For ordinary integers on supported x86 targets, a short scan checks the complete vector blocks before narrowing. Wider inputs use checked scalar arithmetic. The [range tests](tests/range-sums.js) compare the optimized code with the reference interpreter.

## Pass a function

The [complete example](../examples/functional.rap) accepts a sequence of readings and a calibration offset.

```raptor
pure def add_by(offset: int) -> fn:
    return lambda x: x + offset

pure def square(x):
    return x * x

pure def score(readings: int[], transform: fn):
    return readings.iter().filter(|x| x > 0).map(transform).sum()

pure def demo(readings: int[], offset: int):
    let adjust = add_by(offset)
    let calibrated = compose(square, adjust)
    return score(readings, calibrated)
```

From the repository root run the program in the VM, check its effects and compile a native preview.

```sh
node certified/src/raptor run examples/functional.rap '[[-3,0,2,4],1]'
node certified/src/raptor check examples/functional.rap
node certified/src/raptor preview-native examples/functional.rap /tmp/readings
/tmp/readings '[-3,0,2,4]' 1
```

Both executions return **34**. The filter keeps 2 and 4. Adding 1 gives 3 and 5. Squaring produces 9 and 25. The sum is 34. The generated loop processes one reading at a time and needs constant extra storage.

## Functions and captures

```raptor
def twice(f: fn, x):
    return f(f(x))

def add(a, b):
    return a + b

def demo(n, delta):
    let shift = partial(add, delta)
    let triple = |x| 3 * x
    let step = compose(triple, shift)
    return twice(step, n)
```

- `fn` marks a statically supplied callback. For a direct call like `f(x)`, an unambiguous parameter can also be inferred. Write `fn` explicitly when forwarding it to another function. The older `Fn` spelling remains valid.
- Both `lambda x: 3 * x` and `|x| 3 * x` work. Use `lambda a,b: a-b` or `|a,b| a-b` for two arguments. The compiler checks the specialized calls for arity, types, arithmetic safety and termination.
- A bound closure takes a snapshot of captured values when it is defined. A later change to a local variable leaves the saved value intact. `partial(add, delta)` binds a leading argument once. `compose(f, g)` applies `g` first and then `f`.
- A function factory has a single returned lambda. Bind the result to a local before calling it or passing it on. A factory's declared effect bound also applies to the lifted callback.
- These functions are static values. The compiler emits ordinary direct calls with extra parameters for captured data. Runtime choice between unrelated functions, heap-resident callback objects and storing functions in arrays are outside this subset. An entry point takes concrete data. A generic helper must have a concrete call so the checker can validate its body. The existing function and expansion budgets apply.

## Choose a pipeline

These equivalent definitions sum the squares of the positive inputs. Each pipeline can be the whole right-hand side of an assignment or a return.

```raptor
def python_style(xs: int[]):
    return sum(map(lambda x: x*x, filter(lambda x: x > 0, xs)))

def rust_style(xs: int[]):
    return xs.iter().filter(|x| x > 0).map(|x| x*x).sum()

def comprehension(xs: int[]):
    return sum(x*x for x in xs if x > 0)
```

| Expression | Evaluation | Empty input |
|---|---|---|
| `xs.sum()` | Add values | 0 |
| `xs.product()` | Multiply values | 1 |
| `xs.filter(positive).count()` | Count retained values | 0 |
| `xs.any(positive)` | Stop on the first true result | false |
| `xs.all(positive)` | Stop on the first false result | true |
| `xs.fold(7, \|a,x\| a-x)` | Left fold in input order | 7 |
| `reduce(lambda a,x: a-x, xs, 7)` | Same left fold | 7 |

The iterator source can be a collection name, literal array or range. The optional `.iter()` just starts the chain. Each stage evaluates only when an item reaches it. The seed runs once. Callbacks with observable effects keep their order. Put nested iterator expressions in named helpers. For a guard such as `xs.filter(|x| x != 0).map(|x| 20 / x).sum()`, the arithmetic checker sees the condition before the division.

## Keep effects explicit

```raptor
@effects(write)
def trace(x):
    print(x)
    return x

pure def demo(x):
    return trace(x)
```

This fails with `EffectsError`. The diagnostic traces the write from `demo` through `trace` to `print`. Either remove the write or declare `@effects(write)` on a separate line above a plain `def demo`.

| Declaration | What the body and its callees may do |
|---|---|
| `pure def`, `@pure` or `@effects()` | Compute values, handle checked errors and modify private scratch storage |
| `@effects(read)` | Also read input or host-granted files |
| `@effects(write)` | Also print or write output |
| `@effects(mutate)` | Also modify caller-owned array parameters |

Combine names inside the parentheses to allow multiple effects. The annotation sets an upper bound. Host file access still requires a separate grant. The check follows the call graph, including specialized callbacks and recursive forwarding. It is conservative over branches and independent of termination and checked errors. Existing unannotated functions keep their ordinary behavior. This is a closed set of effects. There are no user-defined effect handlers or resumable continuations here.

## Evidence

The compiler can vectorize eligible scalar callbacks, including named predicates. It falls back when it cannot establish safe arithmetic across all lanes.

The [functional tests](tests/functional.js) compare specialized `twice(square, x)` with its directly written equivalent. The generated C++ matched exactly. In [iterator tests](tests/iterators.js), Python and Rust forms produced identical C++ and the same checked machine-word kernel as the handwritten loop. These comparisons apply to the tested cases. [Effect tests](tests/effectcheck.js) exercise transitive calls, recursive argument swaps, file grants and private copies.

The [Lean model](../proofs/functional/Functional.lean) proves ten results about filter/map fusion, composition, ordered folds, first-decision stopping, fallible lazy iteration and direct callback specialization. The proofs cover the models. The JavaScript passes and native emitter are tested separately.

```sh
for suite in functional iterators effectcheck range-sums plain-simd lowercase; do
    node "certified/tests/$suite.js" --native || exit 1
done
lean -DwarningAsError=true proofs/functional/Functional.lean
lean -DwarningAsError=true proofs/functional/RangeSums.lean
```
