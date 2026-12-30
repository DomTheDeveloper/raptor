# Numbers in Raptor

What comes after 12 on a clock? The input must be a valid hour, and the answer should cycle back to 1.

```raptor
def clock(hour: int{1..12}) -> wrap int{1..12}:
    return hour + 1
```

`clock(11)` gives 12 and `clock(12)` gives 1. An external input of 13 fails validation. Only the **result** wraps here.

Run the [complete example](../examples/numbers.rap) from the repository root.

```sh
node certified/src/raptor run examples/numbers.rap '[]'
```

## Braces bound values

| Spelling | Meaning |
|---|---|
| `int` | An integer with no fixed machine width |
| `int{-20..50}` | One integer from −20 through 50, inclusive |
| `u8[=4]` | Exactly four integers, each from 0 through 255 |
| `u8[1024]` | Up to 1,024 integers, each from 0 through 255 |
| `int{1..12}.MAX` | The upper endpoint, 12 |
| `int{1..12}.MIN` | The lower endpoint, 1 |

The checked compiler accepts both `int{0..255}` and the original `int[0..255]`. They produce the same internal type. Indexing an array still uses square brackets. Plain bounded integers require proof that values fit when stored or returned. Use ordinary `int` for calculations that should keep growing beyond a fixed width.

## Array lengths

Name a collection once and use that name in each function signature.

```raptor
type pixel = u8[=4]
type readings = u8[1024]

def alpha(rgba: pixel):
    return rgba[3]

def average(samples: readings):
    require len(samples) > 0
    return sum(samples) / len(samples)
```

A `pixel` always has four channels, so index 3 is safe. A `readings` array can be empty, so `average` also requires at least one sample. The checker verifies internal calls and validates external inputs before running the body.

Use `int[]` when no specific length is needed. Write `int[n]` for up to `n` integers or `int[=n]` for exactly `n`. Sizes can use integer constants and arithmetic such as `32 * 32`. The storage limit is 1,000,000 elements, counting both dimensions of a grid together. Text lengths count UTF-8 bytes.

Comparisons inside length brackets are no longer accepted. State other conditions in the function, such as `require len(xs) >= 2` or `require len(xs) <= n`. See [type values](TYPE-VALUES.md) for reusable constructors and type functions.

Run the [array example](../examples/lengths.rap). The alpha channel is 255, so the average of 15, 30 and 255 is 100.

```sh
node certified/src/raptor run examples/lengths.rap '[]'
node certified/tests/lengths.js
node certified/tests/lengths-native.js --native
```

## Exact constants

```raptor
const third: num = 1 / 3
const diagonal: num = sqrt(2)

def area():
    assert exact(0.1 + 0.2 == 0.3)
    assert exact(third * 3 == 1)
    return exact(diagonal * diagonal)
```

The compiler resolves both assertions and reduces the return expression to 2. Ordinary integer division truncates, so `1 / 3 + 2 / 3` gives 0 while `exact(1 / 3 + 2 / 3)` gives 1.

`num` abbreviates `number` for compile-time constants. Values can contain fractions and radicals. The [exact evaluator](EXACT.md) accepts closed expressions and must establish an integer or a comparison before a value enters runtime code. For example, `return exact(third)` fails because one third is fractional. Runtime parameters cannot be declared as exact constants.

## What happens when a pixel gets brighter?

For a pixel value of 250, adding 10 goes past the brightest possible value, 255.

| Expression | Outcome |
|---|---|
| `250 + 10` or `unlim u8(250 + 10)` | 260 |
| `wrap int{0..255}(250 + 10)` | 4 |
| `clamp int{0..255}(250 + 10)` | 255 |
| `fit int{0..255}(250 + 10)` | Compile error because 260 exceeds 255 |
| `fit int{0..255}(250 + 5)` | 255 |

`wrap` cycles through the interval. `clamp` chooses the nearest endpoint when the result falls outside it. `unlim` removes the size restriction. `fit` checks the value at the conversion or storage site. The strict scalar profile rejects remaining wrapping and clamping operations.

If overflow is an expected possibility, return a checked result.

```raptor
def brighten(pixel: int{0..255}) -> Result[int{0..255}]:
    return pixel + 10
```

An input of 245 succeeds with 255. An input of 250 produces `OverflowError`. The example handles that case by name with `err(Overflow)`. See [checked errors](CHECKED-ERRORS.md) for propagation and recovery.

## Reproduce the checks

```sh
node certified/tests/optional-syntax.js
node certified/tests/numeric-syntax.js
node certified/tests/numeric-syntax.js --native
```

The first test compares generated kernel code for 192 ways of annotating the same coordinate calculation. The second checks exact expressions, malformed bounds, array lengths, errors and 8,200 wrapping and clamping cases. The optional native run requires a C++17 compiler and GMP. It checks each case against both the machine-word implementation and the arbitrary-precision fallback.
