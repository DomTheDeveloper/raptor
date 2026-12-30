# Widths across internal calls

A bounded entry can call helpers whose declared arguments and results are unbounded. After the existing whole-function lowerings and the ordinary width plan decline, the checked scalar emitter tries a single width plan for the reachable straight-line integer calls. The public argument guards and final result bounds still apply.

For example, an intermediate product can require 128 bits even though the inputs and the final result each fit in 64 bits.

```raptor
def product(x: u64, y: u64):
    return x * y

def high(x: u64, y: u64) -> u64:
    return product(x,y) / 18446744073709551615
```

If M is 2⁶⁴ − 1, each product is in [0, M²]. This fits in an unsigned 128-bit temporary, and the quotient lies in [0, M]. An ordinary helper with an unbounded integer return passes its result through a signed 64-bit output slot on the checked machine path. Products over its limit previously needed an exact retry. In the expanded plan the product stays in the wider temporary until after division.

Each call binds its evaluated arguments in a separate scope. Fresh operation indices keep earlier values intact across assignments. The planner reuses a completed pure call only for the same function and ordered argument references. It can also share the same operation on the same ordered operands. Explicit wrapping and clamping already appear as operations in the checked tree.

The planner starts from declared entry bounds and nonzero guards. It verifies argument domains, scalar requirements, local assignments, result domains and recorded fit limits against propagated intervals. It declines recursive or effectful calls, unresolved checks, control flow, unsupported expressions and graphs exceeding 256 expression visits. Failure leaves the existing lowering available. No helper is exposed through a new ABI. The single-function width report and batch export retain their existing scope.

Run `node certified/tests/call-width.js` for native versus VM comparisons, exhaustive byte inputs and conservative refusals. These are implementation tests. The source checker, translation into width plans, C++ generator and native toolchain remain trusted.

If emitting a helper separately fails because of a large literal, the compiler makes a second attempt with just the guarded entry and a complete width plan. It abandons the attempt if any required check cannot be established. The differential test covers this case with division by 2⁶⁴.

Run `node certified/tests/call-width-differential.js` to compare the generated kernels against the VM. The Lean model in `proofs/structure/CallPlan.lean` proves preservation of the checked value and validity of reused nodes for a successful derivation. It assumes sound facts about the operations and intervals supplied to the plan.
