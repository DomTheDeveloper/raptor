# Type values in Raptor

Give a type a name when that name helps explain your program. Ordinary functions can still leave types out.

```raptor
type pixel = u8[=4]

def alpha(rgba: pixel):
    return rgba[3]
```

`alpha([12, 24, 36, 255])` returns 255. A three-channel value fails the input check. The compiler knows index 3 exists before it runs the function.

## Reuse a shape

```raptor
type pair(t) = t[=2]
type stereo = pair(u8)
type point = pair(int)
```

`pair` is a type constructor. Give it an element type and it produces a two-element array type. Names are transparent aliases. Two names for the same shape have the same type.

## Pass a constructor to a function

```raptor
type pair(t) = t[=2]

def apply(f: type, t: type) -> type:
    return f(t)

type stereo = apply(pair, u8)

def mix(frame: stereo):
    return (frame[0] + frame[1]) / 2
```

In [this example](../examples/types.rap), `apply` receives `pair` itself. Calling `f(t)` produces `pair(u8)`. The compiler resolves that to two bytes and keeps just `mix` as a runtime function.

Run these commands from the repository root.

```sh
node certified/src/raptor run examples/types.rap '[[20,40]]'
node certified/src/raptor run examples/types.rap '[[20]]'
```

The first call returns `30`. The second returns `InvalidError` because one channel is missing.

## Return a constructor

```raptor
def specialize(make: type, T: type) -> type:
    return make(T)

type Bytes = specialize(buffer, u8)
type Header = Bytes(16)
type Packet = Bytes(1024)
```

`Bytes` still needs a capacity. Applying it to 16 or 1024 creates a concrete type suitable for a parameter or local variable. An empty packet is valid. To read its first element, require a nonempty packet or handle the empty case.

## Set bounds and arithmetic policies

```raptor
type hour = int{1..12}
type clock_hour = wrap hour

def tick(h: hour) -> clock_hour:
    return h + 1
```

An input of 13 fails validation. An input of 12 returns 1. The policy belongs to the result.

The [standard declarations](src/policies.rap) use the same syntax as user policies. For example, `policy Restart(x, lo, hi) = lo` defines a constructor. Pass it to `type clock(p) = p(hour)` and use `clock(Restart)` for a clock that restarts at 1 whenever the result leaves the interval. See [custom arithmetic](POLICIES.md) for when the compiler applies the policy, how it checks the replacement and how to inspect native code.

| Type expression | Meaning |
|---|---|
| `int{-20..50}` | Integer from −20 to 50 inclusive |
| `wrap hour` | Cycle through the interval |
| `clamp hour` | Stop at the nearest endpoint |
| `fit hour` | Require a proof that the value fits |
| `unlim hour` | Use unbounded integer arithmetic |
| `result(hour)` | Return an hour or a checked error |
| `int[=n]` | Exactly `n` elements |
| `int[n]` | At most `n` elements |
| `int[=2][=3]` | Two rows of three integers |

See [numbers and lengths](NUMBERS.md) for exact constants, validation and the [sample average](../examples/lengths.rap).

## Compile-time rules

- Declare types and type functions above the runtime functions that use them. Earlier integer constants, records and types are in scope.
- A function returning `type` takes `type` or compile-time `int` parameters and has one return expression. The shorter `type pair(T) = ...` form also accepts explicit parameter annotations. A constructor can be passed or returned before all its arguments have been supplied.
- A runtime annotation requires a concrete type. Raptor resolves type expressions during compilation. There are no runtime type objects or dynamic type calls. Ordinary variable names and calls are handled separately.
- Capacities and exact sizes are positive. Use `require len(xs) == 0` for an empty-only input. The parser rejects all six comparison operators in array length brackets. Use `int[1024]` for a capacity and `int[=1024]` for an exact size.
- Expansion has depth, work and token limits. Invalid applications and expansions over budget stop compilation. The usual checker still verifies indexing, assignment, return values and error handling.

## Verification

```sh
node certified/tests/lowercase.js
node certified/tests/type-values.js
node certified/tests/lengths.js
node certified/tests/types-native.js --native
node certified/tests/lengths-native.js --native
```

The native tests require a C++17 compiler with UBSan and GMP. They compare generated C++ against concrete annotations and check valid and invalid inputs on the VM and native executables.
