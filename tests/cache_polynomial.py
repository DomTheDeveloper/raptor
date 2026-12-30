"""Run from the repository root with python3 tests/cache_polynomial.py."""

import ast
import itertools
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core import scalar
from core.polynomial import explore


def program(body, names="xyz"):
    params = ", ".join(f"{name}: int" for name in names)
    return f"def f({params}) -> int:\n    return {body}\n"


def expression(source):
    return scalar.parse(ast.parse(source).body[0].body[0].value)


class PolynomialSearch(unittest.TestCase):
    def test_common_factor(self):
        for op in "+-":
            src = program(f"x*y{op}x*z")
            self.assertEqual(explore(src, 0), (src, [], 7))
            alt, steps, cost = explore(src, 1)
            self.assertEqual(alt, program(f"(x * (y {op} z))"))
            self.assertEqual(cost, 4)
            self.assertEqual(steps[0]["points"], 8)
            self.assertEqual(steps[0]["variable_degrees"], dict(x=1, y=1, z=1))
            self.assertEqual(json.loads(json.dumps(steps)), steps)

    def test_baseline_is_scalar(self):
        src = program("x*x-x*x+y*1")
        self.assertEqual(explore(src, 0), (*scalar.rewrite(src), 0))
        self.assertIsNone(explore(src, 2))  # Only y survives normalization.

    def test_direct_resume(self):
        src = program("a*e+b*e+c*e+d*e", "abcde")
        with patch.object(scalar, "prove_identity", wraps=scalar.prove_identity) as prove:
            resumed = explore(src, 97)
            prove.assert_called_once()
        outputs = set()
        records = [(0, explore(src, 0)[2])]
        for index, order in enumerate(itertools.permutations("abcde"), 1):
            alt, steps, cost = explore(src, index)
            if index == 97:
                self.assertEqual((alt, steps, cost), resumed)
            self.assertEqual(steps[0]["order"], list(order))
            self.assertEqual(steps[0]["points"], 32)
            self.assertEqual(scalar.poly(expression(src)), scalar.poly(expression(alt)))
            self.assertEqual(scalar.cost(expression(alt)), cost)
            outputs.add(alt)
            if cost < records[-1][1]:
                records.append((index, cost))
        self.assertEqual(len(outputs), 120)
        self.assertIsNone(explore(src, 121))
        self.assertEqual(records, [(0, 15), (5, 12), (19, 9), (97, 6)])

    def test_exact_large_signed_values(self):
        src = program("x*x*y - x*y*y + 123456789012345678901234567890*z - 3")
        env = dict(x=-(1 << 4096), y=1 << 512, z=-37)
        for index in range(7):
            alt, _, _ = explore(src, index)
            self.assertEqual(scalar.apply(expression(src), env),
                             scalar.apply(expression(alt), env))

    def test_reject_unsupported(self):
        for src in [
            program("x/y"), program("x%y"), program("x**2"), program("x+y()"),
            program("read_byte()"), program("z + w"), program("True"),
            program("true", ["true"]), program("x + 0o12"), program("0xFF"),
            program("1_000*x"), program("1e5"), program("x", "xx"),
            program("f", "f"), program("x", "xé"), program("ｘ"),
            program("x").replace("x: int", "x: i64"),
            program("x").replace("x: int", "x"),
            program("x").replace("-> int", "-> bool"),
            program("x") + "    return y\n",
            program("+".join("abcdefghijklm"), "abcdefghijklm"),
        ]:
            with self.subTest(src=src):
                self.assertIsNone(explore(src, 0))
                self.assertIsNone(explore(src, 1))

    def test_bad_indices(self):
        for index in [-1, True, 1.0, 10**100]:
            self.assertIsNone(explore(program("x*y+x*z"), index))


if __name__ == "__main__":
    unittest.main()
