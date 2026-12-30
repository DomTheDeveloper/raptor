"""Run from the repository root with python3 -B tests/cache_store.py."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core.cache import Cache, inspect_cache
from core.scalar import rewrite


class CacheStore(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        env = patch.dict(os.environ, RAPTOR_CACHE=str(self.home / "cache"))
        env.start()
        self.addCleanup(env.stop)
        self.cache = Cache()
        self.layer = self.cache.root / "math"

    def test_disabled(self):
        off = Cache(enabled=False)
        with off.lock("math", "k") as locked:
            self.assertFalse(locked)
        self.assertFalse(off.put("math", "k", 1))
        self.assertFalse(off.root.parent.exists())
        self.assertTrue(self.cache.put("math", "k", 1))
        self.assertIsNone(off.get("math", "k"))
        off.merge({"math": {"hits": 1}})
        self.assertEqual(off.stats, self.cache.stats)

    def test_math_tracks_assumptions_across_edits(self):
        src = "def f(x: int, d: nonzero int) -> int:\n    return (x*d)/d\n"
        before, evidence = rewrite(src, cache=self.cache, namespace="compiler-A")
        self.assertTrue(evidence)
        self.assertTrue(before.endswith("return x\n"))
        edited = src.replace("def f", "def renamed").replace("x*d", "x * d")
        after, steps = rewrite(edited, cache=self.cache, namespace="compiler-A")
        self.assertEqual((after, steps), (before.replace("def f", "def renamed"), evidence))
        unsafe = edited.replace("nonzero ", "")
        self.assertEqual(rewrite(unsafe, cache=self.cache, namespace="compiler-A"), (unsafe, []))
        rewrite(edited, cache=self.cache, namespace="compiler-B")
        self.assertEqual(self.cache.stats["math"], {"hits": 1, "misses": 3})

    def test_corruption_is_a_miss_and_can_be_repaired(self):
        self.assertTrue(self.cache.put("math", "k", 1))
        path, = self.layer.glob("*.json")
        changed = dict(json.loads(path.read_bytes()), payload=2)
        for data in (b"{", json.dumps(changed).encode()):
            path.write_bytes(data)
            self.assertIsNone(self.cache.get("math", "k"))
            self.assertEqual(inspect_cache("verify")["invalid"], 1)
            self.assertTrue(self.cache.put("math", "k", 1))
        self.assertEqual(self.cache.get("math", "k"), 1)
        self.assertEqual(self.cache.stats["math"], {"hits": 1, "misses": 2})
        self.assertTrue(inspect_cache("verify")["ok"])

    def test_failed_replace_preserves_previous_entry(self):
        self.assertTrue(self.cache.put("math", "k", "old"))
        path, = self.layer.iterdir()
        with patch("core.cache.os.replace", side_effect=OSError) as replace:
            self.assertFalse(self.cache.put("math", "k", "new"))
            replace.assert_called_once()
        self.assertEqual(list(self.layer.iterdir()), [path])
        self.assertEqual(Cache().get("math", "k"), "old")

    def test_concurrent_updates(self):
        def increment(_):
            store = Cache()
            with store.lock("performance", "k") as locked:
                self.assertTrue(locked)
                count = store.get("performance", "k") or 0
                self.assertTrue(store.put("performance", "k", count + 1))

        with ThreadPoolExecutor(max_workers=6) as pool:
            list(pool.map(increment, range(32)))
        self.assertEqual(self.cache.get("performance", "k"), 32)
        self.assertEqual(inspect_cache("clean")["removed"], 1)
        self.assertEqual(len(list((self.cache.root / "performance").glob("*.lock"))), 1)

    def test_refuse_symlinks(self):
        self.assertTrue(self.cache.put("math", "k", 1))
        path, = self.layer.glob("*.json")
        outside = self.home / "outside"
        self.layer.rename(outside)
        self.layer.symlink_to(outside)
        for kind in ("directory", "file"):
            with self.subTest(kind=kind):
                if kind == "file":
                    self.layer.unlink()
                    self.layer.mkdir()
                    path.symlink_to(outside / path.name)
                self.assertIsNone(self.cache.get("math", "k"))
                self.assertFalse(self.cache.put("math", "k", 2))
                self.assertEqual(inspect_cache("clean")["removed"], 0)
                self.assertEqual(json.loads(path.read_bytes())["payload"], 1)


if __name__ == "__main__":
    unittest.main()
