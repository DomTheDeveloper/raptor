"""Deterministic optimization budget tests. Run with python3 -B tests/cache_search.py."""

from concurrent.futures import ThreadPoolExecutor
from functools import partial
import os
from pathlib import Path
import sys
import tempfile
from threading import Barrier
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core import search
from core.cache import Cache


SOURCE = "def f(x: int, y: int, z: int) -> int:\n    return x*y+x*z\n"


class SearchBudget(unittest.TestCase):
    def test_duration(self):
        for value, ns in [("0s", 0), ("1ns", 1), ("0.001us", 1), ("2.5ms", 2_500_000),
                          ("1.000000001s", 1_000_000_001), ("0.1m", 6 * 10**9),
                          ("999999999999h", 999999999999 * 3600 * 10**9)]:
            with self.subTest(value=value):
                self.assertEqual(search.duration(value), ns)
        for value in ("", "5", "-1s", "1.1ns", "1e6ns", "nan", "1ms extra"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                search.duration(value)

    def test_zero_grant(self):
        state = search.initial()
        self.assertEqual(search.advance(SOURCE, state, 0, clock=self.fail), 0)
        self.assertEqual(state, search.initial())

    def test_checkpoint_and_bounded_shortlist(self):
        snapshots = []
        state = search.initial()
        ticks = 0

        def candidate(source, index):
            nonlocal ticks
            ticks += 100_000_000
            return str(index), [], 10

        with patch.object(search.polynomial, "explore", candidate):
            search.advance(SOURCE, state, 2_500_000_000, clock=lambda: ticks,
                           checkpoint=snapshots.append)
        self.assertEqual([s["cursor"] for s in snapshots], [10, 20])
        self.assertEqual([s["spent_ns"] for s in snapshots], [10**9, 2*10**9])
        self.assertEqual(state["cursor"], 25)
        self.assertEqual(len(state["trials"]), 6)
        self.assertTrue(all(search.valid(s) for s in [*snapshots, state]))
        self.assertFalse(search.valid(dict(state, best=25)))
        self.assertFalse(search.valid(dict(state, spent_ns=3*10**9)))

    def test_measurement_breaks_baseline_tie(self):
        # Rank 0 and 1 have equal operation costs and different spellings.
        state = search.initial()
        with patch.object(search.polynomial, "explore",
                          side_effect=[("old", [], 2), ("new", [], 2), None]), \
                patch("core.nativeperf.measure", return_value={"0": 5, "1": 4}):
            search.advance(SOURCE, state, 10**9, clock=lambda: 0)
        self.assertEqual(state["best"], 1)
        self.assertTrue(search.valid(state))


class SearchHistory(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "f.rap"
        self.path.write_text(SOURCE)
        env = patch.dict(os.environ, RAPTOR_CACHE=str(self.path.parent / "cache"))
        env.start()
        self.addCleanup(env.stop)

        # Charge ten nanoseconds per candidate, including the end-of-search check.
        explore = search.polynomial.explore
        self.now = 0
        self.visited = []

        def timed(source, index):
            self.now += 10
            self.visited.append(index)
            return explore(source, index)

        for change in (patch.object(search.polynomial, "explore", timed),
                       patch.object(search, "advance", partial(search.advance, clock=lambda: self.now))):
            change.start()
            self.addCleanup(change.stop)

    def choose(self, grant, *, enabled=True, options=None):
        request = dict(options=options or {}, sources=[search.digest(SOURCE.encode())])
        report = {}
        search.choose([self.path], request, Cache(enabled), grant, report)
        self.assertEqual(request.get("optimization", 0), report["best"])
        self.assertEqual(report["budget_ns"], grant)
        return report

    def test_overrun_resume_and_exhaustion(self):
        first = self.choose(11)
        self.assertEqual(self.visited, [0, 1])
        self.assertEqual((first["cursor"], first["score"], first["best"]), (2, 4, 1))
        self.assertEqual((first["spent_ns"], first["this_elapsed_ns"]), (11, 20))

        warm = self.choose(0)
        self.assertEqual(warm["resumed_at"], 2)
        self.assertEqual(warm["this_elapsed_ns"], 0)
        for key in ("cursor", "best", "score", "granted_ns", "spent_ns", "elapsed_ns"):
            self.assertEqual(warm[key], first[key])

        second = self.choose(10)
        self.assertEqual(self.visited, [0, 1, 2])
        self.assertEqual((second["resumed_at"], second["cursor"]), (2, 3))
        self.assertEqual((second["granted_ns"], second["spent_ns"], second["elapsed_ns"]),
                         (21, 21, 30))

        done = self.choose(100)
        self.assertTrue(done["exhausted"])
        self.assertEqual((done["granted_ns"], done["spent_ns"], done["elapsed_ns"]),
                         (121, 71, 80))
        again = self.choose(100)
        self.assertEqual((again["resumed_at"], again["this_elapsed_ns"]), (7, 0))
        self.assertEqual(again["spent_ns"], 71)
        self.assertEqual(self.visited, list(range(8)))

    def test_measurement_uses_remaining_time_and_only_breaks_ties(self):
        grant = search.duration("1s")
        with patch("core.nativeperf.measure") as measure:
            measure.return_value = {"0": 1, "1": 5}
            partial_result = self.choose(grant)
            self.assertEqual(measure.call_args.args[2], grant - 80)
            self.assertEqual(partial_result["samples"], {})
            self.assertEqual(partial_result["best"], 1)
            # The baseline is fastest but has higher operation cost.
            measure.return_value = {"0": 1, "1": 5, "2": 3}
            complete = self.choose(grant)
            self.assertEqual(complete["best"], 2)
            self.assertEqual(complete["samples"], measure.return_value)
            self.assertEqual(self.choose(grant)["best"], 2)
            self.assertEqual(measure.call_count, 2)
            self.assertEqual(self.visited, list(range(8)))

    def test_isolated_histories(self):
        self.assertFalse(self.choose(0)["persisted"])
        self.choose(20)
        self.assertEqual(self.choose(0, options={"original": True})["best"], 0)
        fresh = self.choose(10, enabled=False)
        self.assertFalse(fresh["persisted"])
        self.assertEqual((fresh["resumed_at"], fresh["cursor"]), (0, 1))
        saved = self.choose(0)
        self.assertEqual((saved["cursor"], saved["granted_ns"]), (2, 20))

    def test_concurrent_grants(self):
        gate = Barrier(4, timeout=10)

        def run(_):
            gate.wait()
            return self.choose(10)["resumed_at"]

        with ThreadPoolExecutor(max_workers=4) as pool:
            self.assertEqual(sorted(pool.map(run, range(4))), [0, 1, 2, 3])
        saved = self.choose(0)
        self.assertEqual(self.visited, [0, 1, 2, 3])
        self.assertEqual((saved["cursor"], saved["granted_ns"], saved["spent_ns"]), (4, 40, 40))


if __name__ == "__main__":
    unittest.main()
