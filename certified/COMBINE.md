# Combining exact arithmetic into an address expression

The checked native path can simplify a scalar expression even when its earlier intermediates would exceed 64 bits. For example,

```raptor
def address(a:u32,b:u32):
    t = a * a + b * b + 2*a*b
    return t-(a+b)*(a+b) + a + 4*b + 17
```

The two squares cancel exactly. The remaining arithmetic is `a + 4*b + 17`. GCC and Clang on the tested x86-64 host select one `lea` for that arithmetic. The entry still checks arguments, writes a result and returns status. Instruction selection on other targets depends on the native compiler.

Each binding denotes a table of exact integer coefficients. A sorted string of input tokens identifies a monomial. Addition and subtraction combine equal keys, multiplication forms a convolution and zero coefficients disappear. A quotient is accepted only when its denominator reduces to a nonzero constant dividing every coefficient of the numerator. In that case truncation is exact. Rebinding installs a fresh table and preserves earlier bindings.

Admission requires bounded scalar inputs and straight-line, total arithmetic. The matcher declines constrained local stores, control flow, nontrivial arithmetic modes, helper calls and unresolved checks. The work limits include degree four, 64 simultaneous terms, 256-bit coefficient magnitudes and 4,096 term updates. Exceeding any budget leaves the ordinary compiler path available.

The output must have at most one base, one index scaled by 1, 2, 4 or 8, and a signed 32-bit displacement. The same input can occupy both slots. The range calculation checks the declared input endpoints and requires the result to fit both signed 64-bit storage and its return domain. The emitted expression uses signed 128-bit temporaries before narrowing. Even two maximum unsigned 64-bit inputs scaled by eight, plus the displacement, fit in that type.

## Replay

From the repository root, run `node certified/tests/combine.js`. The test includes VM comparisons, complete byte pairs, conservative refusals, UBSan and an x86-64 Linux assembly check. Set CXX to choose the C++ compiler.
