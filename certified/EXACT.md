# Exact mathematics in checked Raptor

This prototype runs in the Node compiler. Two independent features share the goal of doing arithmetic once during compilation.

## What to write

`num` is a short spelling of `number` in constant declarations. Both use the same exact evaluator. See the [numeric examples](NUMBERS.md) for integer bounds and overflow behavior.

```raptor
const third: num = 1 / 3
const diagonal: num = sqrt(2)

def main():
    assert exact(third * 3 == 1)
    assert exact(0.1 + 0.2 == 0.3)
    assert exact(2 * diagonal == sqrt(8))
    assert exact(pi < 22 / 7)
    return exact((1 + diagonal) * (diagonal - 1))
```

All assertions here are discharged at compile time. The remaining body returns the integer 1. See [the executable example](../examples/exact-math.rap) for more identities.

Ordinary integer division truncates as before. For example, `1/3 + 2/3` evaluates to 0 and `exact(1/3 + 2/3)` evaluates to 1. Existing functions or constructors named `exact` keep the call syntax. Inside the mathematical expression, `sqrt`, `exp` and `log` denote mathematical operations. A constant named `pi` takes precedence over the built-in constant. A conflicting runtime parameter or local is diagnosed.

A `number` declaration currently holds a compile-time constant. It can refer to earlier exact or ordinary unsized integer constants. Expressions can carry fractions and irrational values internally. To cross into runtime code, the result must be a proven integer or comparison. This version does not change floating-point arithmetic or introduce a runtime representation for arbitrary reals.

## What the compiler can establish

- Decimal digits are parsed as a ratio of integers. Supported arithmetic includes addition, subtraction, multiplication, division and integer powers from 0 through 64. The zeroth power is 1 after checking the base.
- Square roots take nonnegative rational arguments. Products combine radicals. Terms merge when the ratio of their radicands is a rational square. This is checked with a greatest common divisor and integer square roots.
- Each value is a quotient of sparse sums. Equality subtracts by cross multiplication and checks for a zero numerator. Radicals from distinct square classes are linearly independent over the rationals. Powers of π are independent over algebraic coefficients by transcendence. A separate family uses linear independence of exponentials of distinct algebraic numbers over the algebraic numbers (Lindemann–Weierstrass). Mixing the two transcendental families is rejected.
- `log(exp(x))` simplifies for supported algebraic arguments. General logarithms are outside this version.
- Ordering uses the signs of numerator and denominator. When needed the compiler encloses roots and π with outward-rounded integer intervals. Machin's formula and alternating-series bounds supply the interval for π. An interval overlapping zero never establishes equality. Mixed-sign exponential sums can be rejected even when their order is mathematically known.
- Invalid subexpressions are diagnosed before cancellation. Both `0 * (1 / 0)` and `1 / (sqrt(8) - 2*sqrt(2))` fail inside `exact`. A negative square root also fails. Unsupported cases and exhausted budgets produce diagnostics, with no approximate answer. Limits include 64 terms per sum, 8,192-bit coefficient and radicand bounds, 2,048 fractional bits for ordering and 60,000 work units shared by the exact reader per parse.

## Faster integer functions

Ordinary functions with runtime inputs can benefit automatically.

```raptor
def f(x, y):
    return (x + y) * (x - y) - x*x + y*y + x
```

After checking the original function, the compiler can replace the return expression with `x`. The optimizer proposes a smaller integer polynomial. A separate verifier reads both trees independently of the coefficient map and derives upper degree bounds for each variable. It evaluates the full Cartesian product of 0 through each degree bound with integer arithmetic. Repeated univariate interpolation makes agreement on the grid sufficient for polynomial equality on every integer input.

Division is restricted to nonzero integer literals. The proposer requires divisibility of every numerator coefficient. The verifier additionally checks every intermediate division at each grid point. Inductively each rational polynomial quotient takes integer values on the grid covering its degrees, so its multivariate Newton coefficients are integers. The binomial basis then gives integer values on all integer inputs, including negative inputs. Truncation is therefore exact at every retained division. In particular, `(x / 3) * 3` stays unchanged.

Comparisons preserve the exact difference and hence the sign. A constant comparison selecting between two direct returns can remove the branch. Eligibility excludes calls and annotated arithmetic in the candidate tree. Unsupported shapes, excess proof work or no reduction in operation count leave the original expression in place. The maximum grid size is 128 points with a separate limit of 6,000 node visits by the grid evaluator. Programs with explicit cost claims and functions with service semantics skip this pass.

Use `engine.compile(source, {identities:false})` for a comparison without this pass. The check report records successful reductions. The implementation relies on the JavaScript checkers and the mathematical results above. It has no end-to-end Lean proof or physical memory certificate. An algebraic reduction alone says nothing about available RAM on an unknown target.

## Run the example and tests

```sh
node certified/src/raptor check examples/exact-math.rap
node certified/src/raptor run examples/exact-math.rap '[]'
node certified/tests/exact.js

```
