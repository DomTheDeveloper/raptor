"""Exercise opt-in behavior across compiler processes and the build cache."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
NODE = ["node", ROOT / "certified/src/raptor"]
CLI = [sys.executable, ROOT / "raptor"]
INV = ["--plugin", "inverse"]
PERF = ["--plugin", "perf"]
OFFSET = ROOT / "plugins/inverse/examples/inverse.rap"
ENERGY = ROOT / "plugins/perf/examples/energy.rap"


class PluginTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def invoke(self, *cmd, error=None):
        p = subprocess.run(cmd, cwd=self.work, text=True, capture_output=True, timeout=90)
        if error is None:
            self.assertEqual(p.returncode, 0, p.stderr)
        else:
            self.assertNotEqual(p.returncode, 0, p.stdout)
            self.assertIn(error, p.stderr)
        return p.stdout.strip()

    def test_stock_without_packages(self):
        src = self.work / "certified/src"
        shutil.copytree(ROOT / "certified/src", src)
        stock = ["node", src / "raptor"]
        ordinary = self.work / "ordinary.rap"
        ordinary.write_text("def inverse(x):\n    return x + 1\n")
        self.assertEqual(self.invoke(*stock, "run", ordinary, "[4]"), "5")
        self.invoke(*stock, *INV, "check", ordinary, error="Unknown compiler plugin")
        for example in (OFFSET, ENERGY):
            self.invoke(*stock, "check", example, error="SyntaxError")

    def test_explicit_selection(self):
        for flags, source in (([], OFFSET), ([], ENERGY), (INV, ENERGY), (PERF, OFFSET)):
            self.invoke(*NODE, *flags, "check", source, error="SyntaxError")
        self.assertEqual(self.invoke(*NODE, *PERF, "run", ENERGY, "[[-2,3,4]]"), "25")
        for flags in (INV + INV, ["--plugin", "../inverse"], ["--plugin", "missing"]):
            self.invoke(*NODE, *flags, "check", OFFSET, error="PluginError")

    def test_combined(self):
        src = self.work / "both.rap"
        src.write_text("from perf import no_recursion\n@no_recursion\npure " + OFFSET.read_text())
        for flags in (INV + PERF, PERF + INV):
            def run(value):
                return json.loads(self.invoke(*NODE, *flags, "run", src, json.dumps([value])))

            self.assertEqual(run(144), {"ok": True, "type": "int", "value": "2"})
            self.assertEqual(run(145)["error"], "NotFoundError")
        src.write_text("from perf import no_division\n@no_division\ndef half(x):\n"
                       "    return x/2\n" + OFFSET.read_text())
        self.invoke(*NODE, *INV, *PERF, "check", src, error="PerformanceError")

    def test_build_selection(self):
        dest = self.work / "program"
        build = ["build", OFFSET, "-o", dest]
        for expected in ("built", "reused"):
            self.assertEqual(json.loads(self.invoke(*CLI, *INV, *build))["status"], expected)
        for flags in ([], PERF, PERF + INV):
            self.invoke(*CLI, *flags, "verify", dest, error="different compiler plugins")
        verified = json.loads(self.invoke(*CLI, *INV, "verify", dest))
        self.assertEqual(verified["status"], "reproduced")
        self.invoke(*CLI, *build, error="SyntaxError")


if __name__ == "__main__":
    unittest.main()
