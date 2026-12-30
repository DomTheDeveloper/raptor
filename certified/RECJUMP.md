# Eliminating a tail recurrence

The checked native compiler can replace an entire tail-recursive call chain with a fixed number of arithmetic operations. For example,

```raptor
def go(n,x,d):
    if n <= 0:
        return x
    return go(n-1,x+d,d+3)
```

With `t = max(0,n)`, the result is `x + t*d + 3*t*(t-1)/2`. The compiler derives the coefficients from the simultaneous updates. It does not require a particular function name, parameter order or increment.

## How the rule works

The existing frontend rewrites a tail call into a countdown loop. Temporary bindings hold every next argument before any assignment. The new pass checks this complete shape and builds an affine map A over the column of arguments followed by a constant 1. The return expression is a row R. Let D = A − I. A positive initial counter n decremented by a positive literal s has exactly `t = 1 + (n-1)/s` integer steps. A nonpositive initial counter has zero steps.

Starting at R, the compiler repeatedly multiplies the row by D using exact integer coefficients. It accepts the optimization when some `R D^h` vanishes within the augmented state dimension. Since I and D commute, the binomial expansion gives

```text
R A^t v = sum over 0 ≤ k < h of choose(t,k) * (R D^k v)
```

Only the observable row must vanish. For instance, the coupled update `(x,d) ← (2*x-d,x)` has a linear result `x + t*(x-d)`. An unrelated expanding coordinate can disappear from the projection entirely. Code length depends on the number of coordinates and surviving terms. Runtime has no loop over t.

## Admission and fallback

The rule accepts at most eight scalar inputs and 192 expression visits, with signed 64-bit input values and bounded coefficients. Apart from the countdown, updated parameters must have unbounded integer semantics. A constrained countdown must admit the entire descending sequence through the final step. The counter update starts from a positive value, so its minimum result is `1-s`. Entry guards remain in force.

The pass declines calls with effects, service fuel, outstanding assertions or requirements, partial arithmetic, variable-times-variable products, unrecognized loops, and nonvanishing differences. The standalone CLI lowering without an exact retry target also declines. The normal checked kernel uses signed 128-bit products of signed 64-bit operands and explicit overflow checks for subsequent sums and products. On overflow, including a large binomial intermediate, or a result outside signed 64 bits, it leaves the output uncommitted and requests the existing exact path. This can happen even if cancellation makes the final result small.

## Test the implementation

Run the test from the repository root.

```sh
node certified/tests/recjump.js

```

The test uses UBSan and compares the generated code with the integer VM across accepted and refused examples.

## Dispatch by step count

The timing table above describes the initial wide jump. The current compiler takes a cheaper path for a nonpositive counter or a single update. A positive counter at most the decrement needs one transition. In that case the compiler adds the return projection and its first difference on the original state, narrowing only the final result. For certain quadratic recurrences it combines the zero and one guards.

When the first two rows each select a single coordinate and the second difference is a constant c, the compiler tries a checked 64-bit expression. It picks an upper count E no larger than 2^31 − 1 with E(E−1)|c|/2 at most 2^63 − 1. If a product or sum fails, the wide path retries before falling back to the exact execution. This matters when two individually large terms cancel.
