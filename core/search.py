"""Cumulative optional search. An optimization allowance is never a build deadline."""

import re
from contextlib import nullcontext
from time import monotonic_ns

from . import polynomial
from .plan import digest, dumps


def duration(text):
    """Parse a duration exactly, without float overflow or silent truncation."""
    m = re.fullmatch(r"([0-9]{1,12})(?:\.([0-9]{1,9}))?(ns|us|ms|s|m|h)", text)
    if not m:
        raise ValueError("expected a duration like 500ms, 2s, 30m or 1h")
    scale = {"ns": 1, "us": 1000, "ms": 10**6, "s": 10**9, "m": 60*10**9, "h": 3600*10**9}
    fraction = m[2] or ""
    ns, remainder = divmod(int(m[1] + fraction) * scale[m[3]], 10**len(fraction))
    if remainder:
        raise ValueError("optimization budget must be a whole number of nanoseconds")
    return ns


def initial():
    return dict(granted_ns=0, spent_ns=0, elapsed_ns=0, cursor=0, best=0,
                score=None, exhausted=False, trials=[], samples={})


def valid(state):
    """Reject incompatible frontiers even if the envelope is intact."""
    def natural(n):
        return type(n) is int and n >= 0

    if not isinstance(state, dict) or state.keys() != initial().keys():
        return False
    if not all(natural(state[k]) for k in ("granted_ns", "spent_ns", "elapsed_ns", "cursor", "best")):
        return False
    if state["spent_ns"] > min(state["granted_ns"], state["elapsed_ns"]):
        return False
    trials, samples = state["trials"], state["samples"]
    if (type(state["exhausted"]) is not bool or not isinstance(trials, list)
            or len(trials) > 6 or not isinstance(samples, dict)):
        return False
    if state["cursor"] == 0:
        return not (trials or samples or state["best"]) and state["score"] is None
    if not natural(state["score"]):
        return False
    if not all(isinstance(t, list) and len(t) == 2 and natural(t[0])
               and t[0] < state["cursor"] and isinstance(t[1], str)
               and re.fullmatch("[0-9a-f]{64}", t[1]) for t in trials):
        return False
    ids = {i for i, _ in trials}
    return (state["best"] in ids and (not samples or (
        state["exhausted"] and set(samples) == set(map(str, ids | {0}))
        and all(natural(v) and v > 0 for v in samples.values()))))


def advance(source, state, grant, *, clock=monotonic_ns, checkpoint=None,
            milestone=None, every=256):
    """Resume a finite search. One bounded identity grid is the scheduling quantum."""
    if not grant:
        return 0
    state["granted_ns"] += grant
    start = clock()
    next_save = 1_000_000_000
    last = state["best"]
    while not state["exhausted"]:
        elapsed = clock() - start
        if elapsed >= grant:
            break
        if checkpoint and elapsed >= next_save:
            checkpoint(dict(state, elapsed_ns=state["elapsed_ns"] + elapsed,
                            spent_ns=state["spent_ns"] + elapsed))
            next_save = elapsed + 1_000_000_000
            continue
        index = state["cursor"]
        candidate = polynomial.explore(source, index)
        if candidate is None:
            state["exhausted"] = True
            break
        proposal, _, score = candidate
        if state["score"] is None or score < state["score"]:
            state.update(score=score, best=index, trials=[])
        # Bound checkpoint size independent of the factorial number of orders.
        if score == state["score"] and len(state["trials"]) < 6:
            token = digest(proposal.encode())
            if all(old != token for _, old in state["trials"]):
                state["trials"].append([index, token])
        state["cursor"] += 1
        if milestone and state["cursor"] % every == 0 and state["best"] != last:
            # A release is a normal compilation, outside the search allowance.
            pause = clock()
            milestone(state)
            if checkpoint:
                elapsed = pause - start
                checkpoint(dict(state, elapsed_ns=state["elapsed_ns"] + elapsed,
                                spent_ns=state["spent_ns"] + min(elapsed, grant)))
                next_save = elapsed + 1_000_000_000
            start += clock() - pause
            last = state["best"]
    left = grant - (clock() - start)
    if state["exhausted"] and not state["samples"] and state["cursor"] > 1 and left >= 100_000_000:
        from .nativeperf import measure
        # Distinct lowest-cost expressions. Timings can break cost ties only.
        ids = [i for i, _ in state["trials"]]
        shortlist = list(dict.fromkeys([0, *ids]))
        if len(shortlist) > 1:
            results = measure(source, shortlist, grant - (clock() - start))
            if results and set(results) == set(map(str, shortlist)):
                state["samples"] = results
                state["best"] = min(ids, key=lambda i: results[str(i)])
    elapsed = clock() - start
    state["elapsed_ns"] += elapsed
    state["spent_ns"] += min(elapsed, grant)
    return elapsed


def choose(paths, request, cache, grant, report, *, milestone=None, every=256):
    # Neither allowance nor timings enter the deterministic receipt. Only the
    # chosen strategy does. A clean verifier reconstructs it without search.
    key = ["search", digest(dumps(request))]
    # Readers can use the last atomic snapshot during a long search.
    with (cache.lock("performance", key) if grant else nullcontext(False)) as locked:
        state = cache.get("performance", key)
        saved = valid(state)
        if not saved:
            state = initial()
        prior = state["cursor"]
        options = request["options"]
        eligible = (len(paths) == 1 and not options.get("original")
                    and not options.get("incremental") and not request.get("plugins")
                    and options.get("profile", "auto") in ("auto", "general"))
        elapsed = 0
        if grant:
            source = paths[0].read_bytes() if eligible else b""
            if eligible and digest(source) != request["sources"][0]:
                raise ValueError("source changed before optimization")

            def save(snapshot):
                return locked and cache.put("performance", key, snapshot)

            elapsed = advance(source.decode(), state, grant, checkpoint=save,
                              milestone=milestone, every=every)
            if milestone:
                milestone(state)
            saved = save(state)
        report.update({k: v for k, v in state.items() if k != "trials"})
        report.update(budget_ns=grant, this_elapsed_ns=elapsed, resumed_at=prior,
                      persisted=saved, metric="weighted integer operations")
        if state["best"]:
            request["optimization"] = state["best"]
