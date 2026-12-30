# Running Raptor on two input columns

When the input is already in arrays, the compiler can check many rows at once. This is useful for tight arithmetic loops where the argument checks and call overhead can take as long as the calculation. Use the ordinary scalar entry point for a single request. The batch interface is opt-in.

## Try four coordinates

Run these commands from the repository root with Node.js, Python 3 and a host C++17 compiler. Choose a fresh output directory each time.

```sh
python3 raptor columns examples/columns/coordinate.rap -o build/coordinates
python3 examples/columns/demo.py build/coordinates/columns.so
```

The [program](../examples/columns/coordinate.rap) maps each point to a single integer. Both coordinates must be between zero and one million inclusive.

```text
def coordinate(x, y):
    require 0 <= x <= 1_000_000
    require 0 <= y <= 1_000_000
    s = x + y
    return s * (s + 1) / 2 + y
```

The [demo](../examples/columns/demo.py) passes the four points (0, 0), (1, 3), (2, 1) and (3, 5). For the last point, the sum is 8, so the answer is 8 × 9 ÷ 2 + 5 = 41.

```text
Encoded coordinates [0, 13, 7, 41]
Rejected invalid final row. Output unchanged [0, 13, 7, 41]
```

On the second call the final y value is 1,000,001. The kernel rejects the batch before writing any results.

## What the compiler did

1. It checked the declared bounds and proved from the endpoints that the sum and the expression `s + 2*y` fit in 32 bits. It also checked that the numerator fits in a signed 64-bit word.
2. It rewrote the answer as `(uint64_t(s) * s + (s + 2u * y)) / 2u`. This lets the CPU compute the square and the offset independently. [Lean proof](../proofs/structure/TriangleColumn.lean)
3. It moved the input checks ahead of the output loop. For equal range widths, one unsigned maximum suffices even when the lower endpoints differ. Subtraction wraps a below-minimum input to a value larger than the allowed width. [Lean range proof](../proofs/structure/RangeCover.lean)
4. On Clang 16+ with AVX-512F enabled, full blocks of 32 can keep two independent maxima in vector registers until the final comparison. Other lengths take the general loop. The host compiler decides how to vectorize the result loop.

The four-row demo exercises the general path.

## Calling from C or C++

The build writes `columns.h`, `columns.cpp`, `columns.so` and a `columns.json` manifest with compiler settings, domains and SHA-256 hashes. Pass several source files to get one shared library. A file named `coordinate.rap` exports this C symbol.

```c
bool raptor_coordinate(const uint32_t *a, const uint32_t *b,
                       int64_t *out, size_t n);
```

- Both inputs may point at the same data. Output must be disjoint from both. The caller supplies live, properly aligned arrays with at least n elements and stable inputs for the entire call.
- A zero-length request succeeds, including with null pointers. For a nonempty batch a null pointer or an out-of-domain row returns false before any write. The caller is responsible for array lengths and separation.
- Each file must contain one eligible nonrecursive integer function with two bounded, nonnegative inputs fitting uint32 and a complete signed 64-bit lowering. The compiler rejects unsupported contracts and kernels that might need to restart with arbitrary precision. It does not silently drop bad rows.
- Set `CXX=clang++` or `CXX=g++` when building. The default is g++. The library targets the build CPU with `-march=native`. The optional `--vector-width` accepts 128, 256 or 512 as a compiler preference. The two narrower settings also disable the explicit 512-bit range check. Rebuild on the destination machine when CPU features differ.
- The measured time starts with the input columns ready and output allocated. If an application must transpose, copy, allocate or wait to fill a batch, include those costs when choosing between scalar and batch calls.

### Find the bad row

For details, include the generated `columns.h` and call the inline wrapper in place of the Boolean entry.

```c
RaptorColumnResult r = raptorcheck_coordinate(x, y, out, count);
if (r.code == RAPTOR_COLUMN_RANGE) {
    fprintf(stderr, "row %zu, argument %u is %lu (allowed %lu..%lu)\n",
            r.row, r.argument, (unsigned long)r.value,
            (unsigned long)r.lower, (unsigned long)r.upper);
}
if (r.code != RAPTOR_COLUMN_OK) return 1;
```

Include `<stdio.h>` for this example. The wrapper checks for nulls, size overflow and output overlap before calling the same kernel. It rescans inputs only on rejection, visiting rows in order and checking the first argument before the second. The demo's invalid point reports row 3, argument 2, value 1,000,001. The destination retains its previous contents.

The other codes are `RAPTOR_COLUMN_NULL`, `RAPTOR_COLUMN_SIZE`, `RAPTOR_COLUMN_OVERLAP` and `RAPTOR_COLUMN_INTERNAL`. The last indicates that the kernel failed despite valid ranges. Only a range error has a row index. Argument 3 denotes the output and 0 means no single argument. The wrapper assumes flat addresses and the same live, aligned, properly sized buffers as the kernel. Compile with `-Werror=unused-result` on GCC or Clang to reject ignored diagnostics. Published kernel timings exclude the extra wrapper checks.
