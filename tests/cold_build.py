"""Regression tests for the unified cold build. Run with python3 tests/cold_build.py."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.dont_write_bytecode = True

from core import scalar
from core.build import build, verify
from core.plan import plan


class ColdBuild(unittest.TestCase):
    def test_rewrite_admission(self):
        source = ROOT / "tests/exact.rap"
        with patch.object(subprocess, "Popen", wraps=subprocess.Popen) as spawn:
            ir, files = plan([source])
        fronts = [c for c in spawn.call_args_list if c.args[0][:2] == ["node", ROOT / "core/front.js"]]
        self.assertEqual(len(fronts), 1)
        self.assertNotEqual(files["optimized.rap"], source.read_bytes())
        self.assertIn("exact multiple", [step["rule"] for step in ir["obligations"]])

        # A bad proposal must be discarded together with its evidence.
        rejected = ROOT / "certified/rejected/divide.rap"
        with patch.object(scalar, "rewrite", return_value=(rejected.read_text(), [{"rule": "bad"}])):
            self.assertEqual(plan([source]), plan([source], original=True))

        # A valid proposal cannot rescue an inadmissible original.
        with patch.object(scalar, "rewrite", return_value=(source.read_text(), [])):
            with self.assertRaises(ValueError):
                plan([rejected], profile="general")

    def test_standalone(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, dest = Path(tmp) / "sum.rap", Path(tmp) / "sum"
            source.write_text(
                "def brightness(mask: text) -> int:\n"
                "    int total = 0\n"
                "    for pixel in mask:\n"
                "        total += pixel\n"
                "    return total\n"
            )
            with patch.dict(os.environ, RAPTOR_CACHE=str(Path(tmp) / "cache")), patch(
                "core.build.Headers", side_effect=AssertionError("unused precompiled header")
            ):
                first, status = build([source], dest, {})
                self.assertEqual(status, "built")
                self.assertEqual(first["ir"]["detail"]["arithmetic"], "checked standalone")
                self.assertEqual(subprocess.check_output([dest, "ABC"]), b"198\n")
                self.assertEqual(build([source], dest, {}), (first, "reused"))
                self.assertEqual(build([source], dest, {}, rebuild=True), (first, "built"))
                self.assertEqual(verify(dest, [source]), first)


if __name__ == "__main__":
    unittest.main()
