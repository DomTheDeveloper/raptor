# Arrays and objects with automatic ownership

## Start with values

```raptor
halt def growing(x: int) -> int:
    var a = []
    a.append(x)
    a.append(100)
    var b = a
    b.append(3)
    b[0] = 99
    return a[0] + b[0] + b[2]
```

With input 42 this [program](../examples/growing.rap) returns 144. Raptor
infers space for two integers in a and three in b. Both start with the same
buffer. The append to b copies the two current elements because the return
will still read a. The subsequent assignment to b updates its buffer in place.
If the program only used b after the copy, ownership would transfer directly.

```raptor
object User:
    name: text
    age: int

halt def birthdays() -> int:
    var user = User("Dominic", 33)
    var other = user
    other.age = 34
    return user.age + other.age
```

This [object example](../examples/user-copy.rap) returns 67. The declaration
provides field names and types. Raptor infers the local bindings, layout,
sharing and releases. Flat and nested records with eligible copied locals
use private integer slots. Constrained fields can stay scalar so the checker
retains their ranges. Text fields currently hold ASCII literals from the
program. They support assignment, equality, length and printing. The compiler
interns them into private codes. Runtime text as an object input, recursive
object graphs and array-valued fields remain outside this feature.

## Size contracts

* Local literals and empty lists can omit their types and sizes. Updates
  include `append`, `pop`, `clear`, `replace` and indexed assignment. A
  `let` binding remains read-only. The compiler checks the logical length
  independently from allocated space.
* The [input example](../examples/append-last.rap) uses `int[]`. Unsized array
  interfaces use the existing limit of 1,000,000 elements. The local copy
  can infer 1,000,001 slots because it appends once. The compiler limits
  each function to 4,000,000 total list slots. Available memory still limits execution.
* The compiler tracks initial lengths, copies, bounded trips and appends.
  It can overestimate space. For an unknown trip count it tries a candidate
  capacity and still requires evidence that writes fit. An unrestricted
  integer loop bound can therefore cause a Capacity diagnostic. A range on
  the input or a checked guard can provide the missing evidence.
* Explicit fixed initial lengths and smaller upper bounds remain available.
  [This fixed-size example](../examples/perceus.rap) initializes 100,000
  elements. It takes one logical buffer on input 10 and two on input -10.

## Storage and lifetime

[The ownership pass](src/perceus.js) recognizes checked initialization loops
for full, compatible copies between local arrays declared in a function's
outer block. Growing arrays have their own length counters and capacities.
The pass removes the copy loop and preserves the length assignment.

1. A last-use copy moves one owner. Another copy increments the count.
2. The last use releases a reference. Conditional arms can release at different
   points. Loops retain owners across iterations.
3. A write evaluates its value and index before releasing final reads.
   A shared writer detaches and a unique writer reuses its storage.
4. The VM releases remaining owners on exit. Native code uses local C++
   shared pointers and scope cleanup, including a retry with GMP.

The CommonJS VM and both native emitters implement this optimization.
Small fixed arrays can stay on the stack. Scalarized values, narrower
representations, unsupported views, escaping arrays, deep recursion and
parallel groups can retain the original lowering. The compiler keeps
fuel-counted copy loops where removing them would change step accounting.
Metering and operation observers use the reference program. Rust Raptor
and the browser VM retain their existing ownership behavior.

The design adapts [Perceus by Reinking, Xie, de Moura and Leijen](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse-2/).
The [Lean model](../proofs/perceus/Perceus.lean) covers sequential ownership,
value preservation, reclamation and bounds for structured growth.
The [growth planner](GROWTH.md) uses the larger arm for supported conditionals
and can export a Lean proof of the inferred range and list bounds. The
fallback can sum both arms. Translation, allocation and C++ execution
remain outside the proof.

## Replay

From the repository root, use Node 18+, G++17, GMP and Lean.

```sh
./raptor run examples/growing.rap --args '[42]'
./raptor run examples/user-copy.rap --args '[]'
./raptor run examples/append-last.rap --args '[[12,17]]'
node tests/inference.js
node tests/perceus.js --native
node tests/objects.js --native
lean proofs/perceus/Perceus.lean
```

The native tests enable AddressSanitizer and UndefinedBehaviorSanitizer.
Differential VM tests check the logical allocation and release counts separately.

```js
const R = require('./certified/src/engine.js');
const source = require('node:fs').readFileSync('examples/growing.rap', 'utf8');
const rcStats = {};
console.log(R.run(source, [42], {rcStats}), rcStats);
```

The VM option `perceus:false` selects the original checked copy loop.
A logical release does not control when JavaScript collects the storage.
