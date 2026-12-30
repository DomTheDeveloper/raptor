# Sharing arithmetic across pure helper calls

The compiler applies [checked width planning](CALL-WIDTHS.md) to supported straight-line internal calls. After each argument has been evaluated and checked, the planner can also reuse the same value computed by another helper. For example, this entry needs only the input guards and one addition.

```raptor
def product(x: u32, y: u64):
    return x * y
def recover(x: u32, y: u64):
    require y != 0
    return product(x,y) / y + 1
```

The product can need 96 bits. Bounding its quotient as though the denominator were independent of the numerator loses the upper bound on the result. The planner recognizes the identical nonzero operand at both sites, so the exact quotient is x. If the product has been clamped or wrapped, the expanded graph contains extra operations and this rule does not cancel across them.

## What gets shared

* Calls always retain argument order. Only addition, multiplication, minimum and maximum permit operand reversal.
* Exact inverse addition and subtraction can reuse an input. An exact product divided by the same proven nonzero factor returns the other factor, with remainder zero.
* Matching truncating quotient and remainder computations reconstruct the input as `(x / y) * y + x % y`, including for signed operands. The divisor must be nonzero.
* The planner visits both original operands and checks helper contracts even when a later step cancels their contributions. It records ordered intermediates and a live index list. The scalar emitter skips nodes outside the dependency graph of the final value. A failed plan leaves the original fallback available.

## Replay

Run `node certified/tests/funshare.js` to compare generated code against the expected result.
