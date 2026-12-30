"""Exercise all eight persistent caches. Run with python3 tests/cache_integration.py."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


RAPTOR = Path(__file__).resolve().parents[1] / "raptor"
SOURCE = ("def f(a: int, b: int, c: int, d: int, e: int) -> int:\n"
          "    return a*e+b*e+c*e+d*e\n")
LAYERS = {"source", "types", "safety", "math", "algorithm", "machine",
          "performance", "executable"}


class CacheIntegration(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.env = dict(os.environ, RAPTOR_CACHE=str(self.home / "cache"))
        self.source = self.home / "f.rap"
        self.source.write_text(SOURCE)

    def cli(self, *args, code=0):
        result = subprocess.run([sys.executable, RAPTOR, *args], cwd=self.home,
                                env=self.env, text=True, capture_output=True)
        self.assertEqual(result.returncode, code, (args, result.stderr, result.stdout))
        return result

    def report(self, *args, **kwargs):
        return json.loads(self.cli(*args, **kwargs).stdout)

    def build(self, name, *options):
        dest = self.home / name
        self.assertFalse(dest.exists())
        report = self.report("build", self.source, "-o", dest, *options)
        values = [-2, 11, 5, 4, 2**130]
        answer = subprocess.check_output([dest, *map(str, values)], text=True)
        self.assertEqual(int(answer), sum(values[:-1]) * values[-1])
        self.assertEqual(set(report["cache"]), LAYERS)
        return report

    def test_cache_lifecycle(self):
        cold = self.build("cold")
        self.assertEqual(cold["status"], "built")
        for layer in LAYERS:
            self.assertGreater(cold["cache"][layer]["misses"], 0, layer)

        def identical(name, status, *hits):
            result = self.build(name)
            self.assertEqual(result["status"], status)
            for layer in hits:
                self.assertGreater(result["cache"][layer]["hits"], 0, layer)
            self.assertEqual(result["sha256"], cold["sha256"])
            for suffix in ("", ".cert.json"):
                self.assertEqual((self.home / (name + suffix)).read_bytes(),
                                 (self.home / ("cold" + suffix)).read_bytes())

        identical("warm", "restored", "executable")
        root = Path(self.report("cache", "stats")["root"])
        self.assertEqual(root.parent, self.home / "cache")

        # Force a real lookup below the executable and check automatic repair.
        next((root / "executable").glob("*.json")).write_bytes(b"damaged")
        bad = self.report("cache", "verify", code=1)
        self.assertFalse(bad["ok"])
        self.assertEqual(bad["layers"]["executable"]["invalid"], 1)
        for headers in root.parent.glob("headers-*"):
            shutil.rmtree(headers)
        identical("relinked", "built", "algorithm", "machine")
        self.assertFalse(list(root.parent.glob("headers-*")))
        self.assertTrue(self.report("cache", "verify")["ok"])

        # A safety hit may skip type checking, which in turn can skip parsing.
        for layer, evict in (("safety", ()), ("types", ("safety",)),
                             ("source", ("safety", "types"))):
            for upper in ("executable", "algorithm", *evict):
                for file in (root / upper).iterdir():
                    if file.suffix in (".bin", ".json"):
                        file.unlink()
            identical(layer, "built", layer, "math", "machine")

        self.source.write_text(SOURCE.replace("a*e", "missing*e"))
        error = self.cli("build", self.source, "-o", "invalid", code=1)
        self.assertIn("raptor:", error.stderr)
        self.assertFalse((self.home / "invalid").exists())
        self.assertFalse((self.home / "invalid.cert.json").exists())
        self.source.write_text(SOURCE)

        first = self.build("first", "--optimize-budget", "10ms")["optimization"]
        second = self.build("second", "--optimize-budget", "30s")
        opt = second["optimization"]
        self.assertGreater(first["cursor"], 0)
        self.assertEqual(opt["resumed_at"], first["cursor"])
        self.assertEqual(opt["granted_ns"], 30_010_000_000)
        self.assertLessEqual(first["spent_ns"], opt["spent_ns"])
        self.assertLessEqual(opt["spent_ns"], opt["granted_ns"])
        self.assertGreater(second["cache"]["performance"]["hits"], 0)
        self.assertGreater(opt["best"], 0)
        resumed = self.build("resumed")
        self.assertEqual(resumed["status"], "restored")
        self.assertEqual(resumed["sha256"], second["sha256"])
        self.assertEqual(resumed["optimization"]["granted_ns"], opt["granted_ns"])
        self.assertEqual(resumed["optimization"]["resumed_at"], opt["cursor"])

        verified = self.report("cache", "verify")
        for layer in LAYERS:
            self.assertGreater(verified["layers"][layer]["entries"], 0, layer)
        cleaned = self.report("cache", "clean")
        self.assertEqual(cleaned["removed"], verified["entries"])
        self.assertEqual(self.report("cache", "stats")["entries"], 0)
        replay = self.report("verify", "resumed", "--source", self.source)
        self.assertEqual(replay["status"], "reproduced")
        self.assertEqual(replay["binary"], second["sha256"])
        self.assertEqual(self.report("cache", "stats")["entries"], 0)


if __name__ == "__main__":
    unittest.main()
