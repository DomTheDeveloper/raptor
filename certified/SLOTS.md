# Local array storage reuse

The checked native path reuses storage after the last possible read or write. The optimization is automatic for eligible functions. The VM keeps the original logical arrays as the reference semantics.

```raptor
halt def main(x: int[0..127]) -> int:
    var a: int[=384] = x
    a[x] = 2*x
    let p = a[x]+a[127-x]
    var b: int[=192] = x + 7
    b[x] = p+1
    var t = 0
    for y in b:
        t += y
    var c: int[=320] = t
    c[x] = x
    return c[240] + c[x]
```

Here `p` holds the last scalar result computed from `a`. The loop finishes reading `b` before `c` is initialized. All three declarations use one 384-element owner. The emitted fixed vector payload drops from 7,168 to 3,072 bytes, excluding allocator metadata. The middle declaration sees only 192 elements. The original 384-element capacity remains available for the final declaration.

The slot test exercises the storage pass directly. In a default build, the compiler can also [precompute this example](../examples/automatic/reuse.rap) for all 128 inputs and emit a lookup table.

## Admission and lifetime

- Run the planner on the checked statements after ownership lowering. Only top-level fixed-size local integer arrays enter the candidate set. Count an entire branch or loop as one position, including tests, nested loops and both arms.
- Reuse the smallest suitable slot whose last use strictly precedes the next declaration. The incoming array must fit and have exactly the same C++ element type. Record the new last use and retain the first owner and capacity.
- Re-evaluate the initializer and its checks. Initialize the new logical range before use, except for an existing blank allocation where the frontend already guarantees definite initialization. Indexing uses the new logical length. The original owner remains live until scope exit.
- Exclude escaping whole values, helper arguments, shadowing, views, handoff to caller storage, RC-managed values, objects, grids, growing lists and nested declarations. The pass skips deep, service and resource-group functions. With more than 256 candidates it declines the best-fit search.

## Replay

From the repository root, run `node certified/tests/slots.js`. For address and undefined behavior instrumentation with GCC, set `ASAN=1`. The test checks live ranges, rejection of incompatible owners, full initialization after reuse, stack and vector storage, 1,280 VM comparisons and 30 invalid calls.
