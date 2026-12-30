"""Exercise the quick start through the public CLI. Run with python3 tests/smoke.py."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class SmokeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        workspace = tempfile.TemporaryDirectory(prefix="raptor-smoke-")
        cls.addClassCleanup(workspace.cleanup)
        cls.out = Path(workspace.name).resolve()
        cls.env = dict(os.environ, RAPTOR_CACHE=str(cls.out / "cache"), TMPDIR=str(cls.out))
        cls.env.pop("RAPTOR_EXPERIMENTAL_FOLDS", None)

    def invoke(self, *args, tool="./raptor", error=None):
        cmd = [str(tool), *map(str, args)]
        result = subprocess.run(
            cmd, cwd=ROOT, env=self.env, text=True, capture_output=True, timeout=60
        )
        self.assertEqual(
            result.returncode, 0 if error is None else 1,
            f"{cmd!r}\nstdout: {result.stdout}\nstderr: {result.stderr}",
        )
        if error is not None:
            self.assertIn(error, result.stderr)
        return result.stdout.strip()

    def test_version(self):
        self.assertEqual(self.invoke("--version"), "Raptor 0.2")

    def test_range_sum(self):
        source = "examples/range-sums.rap"
        check = json.loads(self.invoke("check", source))
        self.assertEqual(check["entry"], "calculate")
        self.assertEqual(check["termination"], "halt")
        plan = json.loads(self.invoke("plan", source))
        expected = "333332833333500000"
        self.assertEqual(plan["detail"]["precomputed"]["value"], expected)
        self.assertEqual(self.invoke("run", source), expected)

    def test_build_run_and_verify(self):
        source = "examples/functional.rap"
        score = self.out / "score"
        build = json.loads(self.invoke("build", source, "-o", score))
        self.assertTrue((self.out / "score.cert.json").is_file())
        self.assertEqual(self.invoke("[-3,0,2,4]", "1", tool=score), "34")
        self.assertEqual(self.invoke("[-3,0,2,4]", "0", tool=score), "20")
        self.assertEqual(self.invoke("[]", "99", tool=score), "0")
        replay = json.loads(self.invoke("verify", score, "--source", source))
        self.assertEqual(replay["status"], "reproduced")
        self.assertEqual(replay["binary"], build["sha256"])
        self.invoke("verify", score, "--source", "examples/divide.rap", error="source mismatch")

    def test_live_loop(self):
        source = "examples/live/pair-distance.rap"
        exe = self.out / "pairs"
        self.invoke("build", source, "-o", exe)
        plan = json.loads(self.invoke("plan", source))
        self.assertEqual(plan["detail"]["symbolic"]["degree"], 4)
        for n in (0, 4, 100_000):
            expected = n*n*(n*n - 1)//12
            self.assertEqual(self.invoke(n, tool=exe), str(expected))
        self.invoke(100_001, tool=exe, error="InvalidError")
        self.invoke("verify", exe, "--source", source)

    def test_input_diagnostics(self):
        source = "examples/range-sums.rap"
        for bad in ("[1,", "{}"):
            self.invoke("run", source, "--args", bad, error="--args expects a JSON array")
        cost = json.loads(self.invoke("cost", source, "--json"))
        self.assertTrue(cost["ok"])
        self.assertEqual(cost["functions"][0]["name"], "calculate")
        artifact = self.out / "missing"
        artifact.write_bytes(b"unrelated")
        self.invoke("verify", artifact, error="missing build receipt")
        receipt = self.out / "missing.cert.json"
        for text in ("{", "null", '{"schema":"raptor.build.1"}'):
            receipt.write_text(text)
            self.invoke("verify", artifact, error="invalid build receipt")
        self.assertEqual(artifact.read_bytes(), b"unrelated")

    def test_checked_division(self):
        self.invoke("check", "certified/rejected/divide.rap", error="DivideByZeroError")
        command = ("run", "examples/divide.rap", "--args")
        self.assertEqual(self.invoke(*command, "[12,3]"), "4")
        self.invoke(*command, "[12,0]", error="InvalidError")

    def test_arithmetic_policies(self):
        output = self.invoke("run", "examples/policies.rap", "--args", "[250,10]")
        self.assertEqual(
            output.splitlines(),
            ["Wrap", "4", "Clamp", "255", "Reset", "0", "Middle", "127", "Reflect", "250"],
        )

    def test_packed_pixel(self):
        source = "examples/foundation.rap"
        pixel, = json.loads(self.invoke("layout", source, "Pixel"))
        self.assertEqual(pixel["bits"], 16)
        self.assertEqual(self.invoke("run", source, "--args", "[1,31,0,31]"), str(0xFC1F))


if __name__ == "__main__":
    unittest.main(verbosity=2)
