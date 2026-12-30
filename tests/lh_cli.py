"""Check the source/argv boundary against the VM, including rejected calls."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class Arguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        workspace = tempfile.TemporaryDirectory(prefix="raptor-arguments-")
        cls.addClassCleanup(workspace.cleanup)
        cls.base = Path(workspace.name)
        cls.env = dict(os.environ, RAPTOR_CACHE=str(cls.base / "cache"))
        cls.text = cls.base / "length.rap"
        cls.text.write_text("def length(data: text):\n    return len(data)\n")
        cls.total = cls.base / "total.rap"
        cls.total.write_text("def total(xs: int[8]):\n    return sum(xs)\n")

    def invoke(self, *args):
        return subprocess.run(args, cwd=ROOT, env=self.env, capture_output=True,
                              text=True, timeout=60)

    def parity(self, source, values, expected, fuel=10):
        args = json.dumps(values) if isinstance(values, list) else values
        vm = self.invoke("node", "certified/src/raptor", "run", source, args, str(fuel))
        cli = self.invoke("./raptor", "run", source, "--args", args, "--fuel", str(fuel))
        for r in (vm, cli):
            with self.subTest(command=r.args[0], case=args[:40]):
                if isinstance(expected, int):
                    self.assertEqual((r.returncode, r.stdout), (0, f"{expected}\n"), r.stderr)
                else:
                    self.assertEqual((r.returncode, r.stdout), (1, ""), r.stderr)
                    self.assertIn(expected, r.stderr)

    def test_text(self):
        for value, expected in [([65, 66, 67], 3), ([], 0), ([255, 128], 2),
                                ("é漢", 5), ("\ud800", 3), ("A\x00B", 3), ([0, 65], 2),
                                (123, "TypeMismatchError"), ([256], "InvalidError"),
                                ([-1], "InvalidError")]:
            self.parity(self.text, [value], expected)

    def test_integer_lists(self):
        self.parity(self.total, [["-0002", "+3", 4]], 5)
        self.parity(self.total, ["[1,2]"], "TypeMismatchError")
        self.parity(self.total, [["1,2"]], "NumberFormatError")
        self.parity(self.total, [[[]]], "InvalidError")
        huge = "9" * 5000
        self.parity(self.total, "[[" + huge + ",-" + huge + ",8]]", 8)

    def test_fuel_does_not_supply_a_missing_argument(self):
        source = "examples/open.rap"
        self.parity(source, [], "ArityError", 1)
        self.parity(source, [2], 0, 2)
        self.parity(source, [2], "FuelExhaustedError", 1)
        for fuel in ("-1", "9007199254740992"):
            invalid = self.invoke("./raptor", "run", source, "--args", "[2]", "--fuel", fuel)
            self.assertNotEqual(invalid.returncode, 0)
            self.assertIn("PolicyError", invalid.stderr)

    def test_binary_text_preserves_native_result_protocol(self):
        source = self.base / "quotient.rap"
        source.write_text("def f(t: text, n: int) -> Result[int]:\n    return (len(t) / n)?\n")
        for value in ("abc", "a\x00c"):
            for divisor in (1, 0):
                result = self.invoke("./raptor", "run", source, "--args", json.dumps([value, divisor]))
                if divisor:
                    self.assertEqual((result.returncode, result.stdout), (0, "3\n"), result.stderr)
                else:
                    self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                    self.assertIn("DivideByZeroError", result.stderr)

    def test_replay(self):
        exe = self.base / "length"
        build = self.invoke("./raptor", "build", self.text, "-o", exe)
        self.assertEqual(build.returncode, 0, build.stderr)
        result = self.invoke("./raptor", "exec", exe, "--args", "[[97,98]]")
        self.assertEqual((result.returncode, result.stdout), (0, "2\n"), result.stderr)


if __name__ == "__main__":
    unittest.main()
