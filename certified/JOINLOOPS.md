# Joining independent scans

The checked native backend can evaluate two to eight independent reductions in one traversal. It handles ordinary element loops, enumerate and range(len(...)) over text or bounded integer arrays. Existing closed forms and simpler scan specializations have priority.

```raptor
def score(data: text):
    total = 3
    for x in data:
        if x >= 15:
            total += x
    peak = 0
    for z in data:
        peak = max(peak,z)
    return total + peak
```

Each vector load of data supplies both the conditional sum and the maximum. Independent arrays can share a traversal if their lengths match. A disagreement returns control to the exact backend before any array load or output write. The standalone backend declines that case because it cannot retry. Read-only inputs may alias.

## Conditions

* Only a complete finite function with independent reduction states qualifies. Mutable input streams, user calls in the reduction, effects, cross-loop reads of finished totals and conflicting accumulator writes cause fallback.
* The matcher checks zero initialization, a strict length bound and an exact increment by one for indexed loops. Each loop gets fresh internal identities for its iteration-local variables. Moving an initializer ahead of the scans requires that it cannot use a previously written accumulator.
* The vectorizer validates the complete combined graph before emitting any code. It checks all conditionally evaluated terms for totality, computes bounds on partial sums, selects lane widths and processes the remaining elements with a scalar loop. It can still refuse a combined graph.

The argument for interleaving is that each iteration reads immutable inputs and modifies only its own scan's state. Two iterations from different scans commute. Repeated interchange produces the joined traversal while preserving each scan's own order. The bounds on each reduction then permit lane grouping. This reasoning assumes the matcher and vector lowering implemented those conditions correctly.

## Testing

Run `node certified/tests/joinloops.js` from the repository root. Set SANITIZE=1 to include address and undefined-behavior sanitizers. The test compares six kernels to the VM with scalar, AVX2-dispatched and native wide-preference builds and checks unequal lengths, invalid progression, dependencies and shared read-only buffers.
