"""Check optimized live loops against independent Python integer arithmetic."""

import ctypes as C
import itertools
import json
import os
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from core.polynomial import explore


LIVE = ROOT / "examples" / "live"
EMIT = r"""
const R=require('./certified/src/engine'),fast=require('./certified/src/fast');
const cases=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
for(const [name,source] of Object.entries(cases)){
  const fs=R.compile(source),f=fs.at(-1),symbol='raptor_'+name;
  const kernel=fast(fs,symbol);
  const jumped=kernel.includes('Polynomial jump');
  if(!kernel||((jumped||!!f.rangeSum)!==(name!=='double_it')))throw Error(name);
  const args=f.params.map((p,i)=>'a'+i);
  console.log(kernel);
  console.log('extern "C" bool '+name+'('+args.map(x=>'int64_t '+x).join(',')+
    ',int64_t *out){return '+symbol+'_try('+args.join(',')+',out);}');
}
"""


def scalar_cases():
    rng = Random(1973)
    inputs = [(0, 0, 0), (1, -1, 2), (2**63-1, -2**63, 2**64),
              (2**257, -2**123, 2**511), (2**41, -2**48, 39)]
    inputs.extend(tuple(rng.randrange(-10**12, 10**12) for _ in range(3)) for _ in range(5))

    def generate(depth):
        if depth == 0 or not rng.randrange(5):
            key = rng.choice(["x", "y", "z", str(rng.randrange(-500, 500))])
            return key, [row["xyz".index(key)] if key in "xyz" else int(key) for row in inputs]
        left, a = generate(depth-1)
        right, b = generate(depth-1)
        op = rng.choice("+-**")
        values = [x+y if op == "+" else x-y if op == "-" else x*y for x, y in zip(a, b)]
        return f"({left}{op}{right})", values

    cases = []
    for _ in range(300):
        expr, expected = generate(rng.randint(2, 4))
        src = f"def f(x: int, y: int, z: int) -> int:\n    return {expr}\n"
        for rank in range(7):  # Scalar pass followed by up to 3! Horner orders.
            candidate = explore(src, rank)
            if candidate is None:
                break
            cases.append([candidate[0], list(map(str, expected))])
    return [list(map(str, row)) for row in inputs], cases


class Horner(unittest.TestCase):
    def test_exact_replacements(self):
        inputs, cases = scalar_cases()
        self.assertGreater(len(cases), 1000)
        # Keep exact integers as strings across JSON. Disable the VM's own
        # optimization pass so it cannot hide a mistake in a replacement.
        script = """
const assert=require('node:assert/strict');
const [inputs,cases]=JSON.parse(require('node:fs').readFileSync(0,'utf8'));
const VM=require('./certified/src/vm'),R=require('./certified/src/engine');
for(const [src,expected] of cases){
  const fs=R.compile(src,{optimize:false});
  inputs.forEach((row,i)=>{
    const actual=VM.execute(fs,row.map(BigInt));
    assert(actual.ok,src);
    assert.equal(actual.value,BigInt(expected[i]),src+' at '+row);
  });
}
"""
        subprocess.run(["node", "-e", script], cwd=ROOT, text=True, timeout=60,
                       input=json.dumps([inputs, cases]), check=True)


class LiveLoops(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        workspace = tempfile.TemporaryDirectory(prefix="raptor-polynomial-")
        cls.addClassCleanup(workspace.cleanup)
        cls.base = Path(workspace.name)
        cls.env = dict(os.environ, RAPTOR_CACHE=str(cls.base / "cache"))
        programs = {
            "distance": (LIVE / "pair-distance.rap").read_text(),
            "pay": (LIVE / "shift-pay.rap").read_text(),
            "panel": (LIVE / "panel.rap").read_text(),
            "sampling": (LIVE / "sampling.rap").read_text(),
            "trajectory": (LIVE / "trajectory.rap").read_text(),
            "powers": (LIVE / "recursive-power.rap").read_text(),
            "mirror": (LIVE / "reversal.rap").read_text(),
            "rotation": (LIVE / "three-phase.rap").read_text(),
            "signed_sum": """def delta(n: int[-32..32], y: int[-12..12]):
    total = y
    for i in range(n):
        for j in range(i):
            total += (i-j)*y-j*j
    return total
""",
            "inclusive": """def stride(a: int[-50..50], b: int[-50..50]):
    total = 7
    t = a
    while t <= b:
        total -= (t+2)*(t+2)
        t += 3
    return total
""",
            "filtered": """def descending(n: int[-100..100]):
    return sum(x*x-2*x for x in range(13,n,-2) if (x+1)%3 != 0)
""",
            "double_it": """def twice(n: int[0..70]):
    total = 1
    for i in range(n):
        total = total*2
    return total
""",
        }
        code = subprocess.check_output(
            ["node", "-e", EMIT], cwd=ROOT, input=json.dumps(programs),
            env=cls.env, text=True, timeout=60,
        )
        library = cls.base / "loops.so"
        subprocess.run(
            [os.environ.get("CXX", "g++"), "-std=c++17", "-O3", "-fPIC", "-shared",
             "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
             "-x", "c++", "-", "-o", library],
            input=code, check=True, text=True, timeout=60,
        )
        cls.lib = C.CDLL(str(library))

    def check(self, name, *args, expected=None):
        fn = getattr(self.lib, name)
        fn.restype = C.c_bool
        fn.argtypes = [C.c_int64] * len(args) + [C.POINTER(C.c_int64)]
        out = C.c_int64(79)
        ok = fn(*args, C.byref(out))
        self.assertEqual((ok, out.value), (expected is not None,
                         79 if expected is None else expected), (name, args))

    def test_every_distance(self):
        # Append one row of distances at a time. No division or closed form.
        total = row = 0
        for n in range(100_001):
            self.check("distance", n, expected=total)
            row += n*n
            total += row
        for n in (-(1 << 63), -1, 100_001, (1 << 63)-1):
            self.check("distance", n)

    def test_signed(self):
        for n, y in itertools.product(range(-32, 33), range(-12, 13)):
            total = y + sum((i-j)*y-j*j for i in range(n) for j in range(i))
            self.check("signed_sum", n, y, expected=total)
        for a, b in itertools.product(range(-50, 51), repeat=2):
            total = 7 - sum((t+2)**2 for t in range(a, b+1, 3))
            self.check("inclusive", a, b, expected=total)
        for n in range(-100, 101):
            total = sum(x*x-2*x for x in range(13, n, -2) if (x+1) % 3)
            self.check("filtered", n, expected=total)

    def test_upper_bounds(self):
        # A row at distance d appears on each side of the diagonal.
        panel = sum(2*(50_000-d)*d*d for d in range(1, 50_000))
        self.check("panel", 50_000, 50_000, expected=panel)
        self.check("sampling", 0, 1_000_000, expected=sum(
            t*t for t in range(0, 1_000_000, 3)))
        self.check("sampling", 1_000_000, 0, expected=0)
        position = energy = 0
        for speed in range(100, 100+4*4000, 4):
            position += speed
            energy += position*position
        self.check("trajectory", 4000, 100, 4, expected=energy)
        self.check("powers", 3_000_000, expected=sum(i*i for i in range(1, 3_000_001)))
        rates = (1_000_000, 37, 11)
        for n in range(10**12-2, 10**12+1):
            self.check("mirror", n, 1000, 27, expected=-973 if n % 2 else 1000)
            self.check("rotation", n, *rates, expected=sum(
                rate*((n+2-i)//3) for i, rate in enumerate(rates)))

    def test_period_and_fallback(self):
        for n in (0, 1, 2, 3, 10**12-1, 10**12):
            self.check("pay", n, 999_999, 2,
                       expected=((n+1)//2)*999_999 + (n//2)*2)
        for args in ((1, -1, 2), (1, 0, 1_000_001), (10**12+1, 1, 1)):
            self.check("pay", *args)
        # Non-polynomial recurrence. Preserve the output on a GMP retry.
        for n in range(71):
            self.check("double_it", n, expected=2**n if n < 63 else None)

    def test_standalone_helpers(self):
        source = LIVE / "signal-energy.rap"
        exe = self.base / "energy"
        subprocess.run(["./raptor", "build", source, "-o", exe], cwd=ROOT,
                       env=self.env, stdout=subprocess.PIPE, check=True, timeout=60)
        ir = json.loads((self.base / "energy.cert.json").read_text())["ir"]
        self.assertEqual(ir["detail"]["symbolic"]["helpers"], ["sample", "squared"])
        for n, gain, bias in [(0, 0, 0), (1, 50, 1000), (17, 5, 7), (100_000, 50, 1000)]:
            total = sum((gain*i + bias)**2 for i in range(n))
            result = subprocess.check_output([exe, str(n), str(gain), str(bias)],
                                             text=True, timeout=5)
            self.assertEqual(result, f"{total}\n")
        for args in [(-1, 1, 0), (100_001, 0, 0), (1, 51, 0), (0, 0, 1001)]:
            result = subprocess.run([exe, *map(str, args)], capture_output=True,
                                    text=True, timeout=5)
            self.assertEqual((result.returncode, result.stdout, result.stderr),
                             (1, "", "InvalidError\n"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
