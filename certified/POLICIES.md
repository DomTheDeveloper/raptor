# Arithmetic policies in Raptor

A counter can restart at zero. A light channel can stop at full brightness. A game piece can bounce off a wall. Give each behavior a name and reuse the same arithmetic.

```raptor
policy Reset(x, lo, hi) = lo
policy Middle(x, lo, hi) = lo + (hi - lo) / 2
policy Reflect(x, lo, hi):
    return max(lo, 2 * hi - x) if x > hi else min(hi, 2 * lo - x)

type Channel(P) = P(u8)
type Pixel = Channel(Reflect)

def reflected(x: u8, step: u8) -> Pixel:
    return x + step
```

Here `x + step` produces the exact result. If it leaves 0 through 255, the compiler applies the policy on the return type. The policy receives that result as its first argument and the two inclusive endpoints as the others. With 250 and 10 the result is 260, five above 255. Reflect once to get 250. A larger excursion stops at the opposite edge.

## Run it

From the repository root, run [the example](../examples/policies.rap) in the VM or build a native preview with a C++17 compiler and GMP.

```sh
node certified/src/raptor run examples/policies.rap '[250,10]'
node certified/src/raptor run examples/policies.rap '[10,20]'
work=$(mktemp -d)
node certified/src/raptor preview-native examples/policies.rap "$work/demo"
"$work/demo" 250 10
```

| Return type | 250 + 10 | 10 + 20 | Rule |
|---|---:|---:|---|
| `Channel(Wrap)` | 4 | 30 | Cycle through 256 values |
| `Channel(Clamp)` | 255 | 30 | Stop at the nearest endpoint |
| `Channel(Reset)` | 0 | 30 | Restart at the low endpoint |
| `Channel(Middle)` | 127 | 30 | Use the lower middle value |
| `Channel(Reflect)` | 250 | 30 | Reflect once, then clamp |

Passing 256 as an external byte fails validation. A policy only changes arithmetic and conversions inside a checked program.

## Read the standard policies

The Node compiler loads [policies.rap](src/policies.rap) once. Each declaration creates a type constructor. The special meanings of identity and widening are part of the language.

```raptor
policy Fit(x, lo, hi) = x
policy Unlim(x, lo, hi) = int(x)
policy Clamp(x, lo, hi) = min(hi, max(lo, x))
policy Wrap(x, lo, hi) = lo + ((x - lo) % (hi - lo + 1) + (hi - lo + 1)) % (hi - lo + 1)
```

`Fit(u8)` asks the checker to establish that the value fits. For two arbitrary bytes the average fits, while their sum can reach 510. `Unlim(u8)` keeps that full sum. The second remainder in Wrap handles negative results, including intervals whose lower endpoint differs from zero. For example, `Wrap(Int(1, 12))` maps 0 to 12 and 13 to 1.

The compiler recognizes these expression trees even if you rename the policy and its parameters. It can reuse its existing range proofs and native arithmetic operations. Other pure rules expand into a local binding and a conditional. The input expression runs once, including any checked error or effect. If the range already fits, the policy adds no calculation. There is no runtime policy object or dynamic call. A custom calculation can still cost instructions.

## Choose when the rule applies

```raptor
policy Reset(x, lo, hi) = lo
type Counter = Reset(u8)

def at_return(x: u8) -> Counter:
    return (x + 10) / 2

def per_operation(x: Counter):
    return (x + 10) / 2
```

At 250, `at_return` yields 130. The final result fits. In `per_operation`, the bounded input and the fitting literal carry the policy into the addition. That sum resets to zero before division. Matching policy types propagate through arithmetic. Mixing a policy with an unbounded integer uses exact arithmetic until another typed boundary.

## Safety and limits

- Define the policy before runtime functions. Give it three distinct parameters and one expression, either after `=` or in one indented `return`. A policy takes a bounded integer type. Applying a second policy to an already configured type is rejected.
- Use integer literals, earlier integer constants, the parameters, `+`, `-`, `*`, `/`, `%`, two-argument `min` and `max`, or a conditional with integer comparisons and `and` or `or`. Policy expressions have a 128-node budget and a depth limit of 32. There are no loops, recursive calls, mutation or I/O in a policy body.
- The checker verifies the replacement at each use where overflow is possible. An out-of-range replacement such as `hi + 1` fails, and a possible division by zero is an error. Use [checked results](CHECKED-ERRORS.md) when the caller must decide how to handle failure.
- Strict scalar certification still requires exact or proven-fitting arithmetic. These native preview tests do not extend the Lean proofs. Older browser bundles need the policies module to parse custom declarations.

## Check the implementation

```sh
node certified/tests/policies.js
node certified/tests/policies-native.js --native
node certified/tests/policy-perf.js --verify
node certified/tests/policy-perf.js --json
node certified/tests/columns-mask.js --native
node certified/tests/column-arithmetic.js --native
```
