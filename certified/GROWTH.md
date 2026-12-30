# Inferring and proving list capacities

Start with an empty list. The compiler can use arithmetic in a loop bound
to infer how much room the list needs.

```raptor
halt def collect(n: int[0..100]) -> int:
    var a = []
    for i in range(2*n + 3):
        a.append(i)
    return len(a)
```

At most 203 values can be appended. The program needs no size on `a`.
An explicit capacity of 202 fails the ordinary compiler check.

## Check a program

Run these commands from the repository root with Lean 4 on the path, or set
`LEAN` to the path of the Lean executable for the driver and tests.

```sh
./raptor prove-growth examples/expressions.rap
./raptor prove-growth examples/expressions.rap --emit > Growth.lean
lean Growth.lean
./raptor run examples/five-lists.rap --args '[100]'
```

The first command invokes Lean and prints JSON with loop bounds, input
intervals and list capacities after a successful check. The second only
exports a standalone Lean file. The third independently checks that file.
The [first example](../examples/expressions.rap) takes at most 1,201
iterations for `n*m + 1`, then five more for `range(n, n + 5)`. Only one
branch appends on each of those five iterations. The total is 1,206 slots.

## What changes

These are compiler slot counts for one append per iteration and
`n: int[0..100]`. They do not measure resident memory.

| Loop | Previous slots | Inferred slots |
| --- | ---: | ---: |
| `range(2*n + 3)` | 1,000,000 | 203 |
| `range(n*n)` | 1,000,000 | 10,000 |
| `range((n + 7)/8)` | 1,000,000 | 13 |
| `range(n, 0, -2)` | 1,000,000 | 50 |
| `range(n, n + 5)` | 1,000,000 | 5 |

Shared terms cancel in the last example even for an unrestricted integer
`n`. The [five-list example](../examples/five-lists.rap) previously exceeded
the four-million-slot limit per function. It now uses 101, 201, 301, 401
and 501 slots, totaling 1,505.

The Node compiler uses integer intervals from parameter types, leading
literal comparisons in `require`, input lengths, immutable bindings and
enclosing counters. It handles addition, subtraction, bounded products,
constant scaling, min and max, and nonnegative division or remainder by
a positive literal. Range steps can go in either direction.

Sequential costs add. Branches take the larger cost. Loops multiply the
body cost by the iteration bound. This can overestimate the peak. For
example, looping over `i` in `range(n)` and then over `range(i)` reserves
100 × 99 slots even though at most 4,950 appends occur. Clear and pop
do not reduce the budget. An empty list has a minimum of one storage slot.

## Proof boundary

The compiler still checks appends, indices and arithmetic independently.
Unsupported expressions can fall back to ordinary capacity inference.
Proof export requires a supported structured projection for every list in
the function, including a top-level initializer or copy. It can fail even
when the ordinary compiler accepts the program.

For each analyzed range, Lean checks that any prefix of its arithmetic
progression satisfying the supplied interval assumptions fits the trip
bound. For each list it checks that every execution in the
[growth model](../proofs/perceus/Perceus.lean) under those bounds fits its
capacity. A copy assumes its initial length fits the source bound.
The source translation, extraction of intervals, mapping to the model,
allocator and generated native code remain outside these theorems.

## Reproduce the tests

```sh
node tests/growth.js --lean
node tests/growth.js --native
```

The Lean test also changes the 203 trip bound to 202 and requires rejection.
The native test uses G++17, GMP, AddressSanitizer and UndefinedBehaviorSanitizer.
