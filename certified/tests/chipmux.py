"""Exercise the generated multi-unit dispatch port without a CPU or assembler.

Run python3 certified/tests/chipmux.py with Node and Icarus Verilog on PATH.
"""
import json
import operator
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
from core.chip import fabric

ALU = {"ADD": operator.add, "SUB": operator.sub, "MIN": min, "MAX": max,
       "LT": operator.lt, "EQ": operator.eq, "ABS.DIFF": lambda a, b: abs(a-b)}
MASK = (1 << 64) - 1
MIN, MAX = -(1 << 63), (1 << 63) - 1


def vectors():
    rng = random.Random(39071)
    rows = []

    def emit(unit, a, b, result, *, rd=5, rs1=3, rs2=4, opcode=11, f3=0, cancel=0):
        insn = unit << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | rd << 7 | opcode
        hold = rng.randrange(8) if not cancel else 3
        rows.append((insn, a & MASK, b & MASK, (result or 0) & MASK,
                     int(result is None), hold, cancel))

    # Cancel during a long operation, then reuse the same unit immediately.
    # Also flush a blocked success and a blocked fault.
    for unit in (0, 1):
        emit(unit, 10**12, 13, None, cancel=1)
        emit(unit, 1, 0, 7 if unit == 0 else 11)
    emit(2, 1, 1, 2, cancel=2)
    emit(1, 1, 31, None, cancel=2)

    emit(2, MAX, 1, None, rd=0)
    emit(3, MIN, 1, None, rd=0)
    for unit in (0, 1, 2):
        for op in (0, 0x0a, 0x2b, 0x7f):
            emit(unit, 12, 9, None, opcode=op)
        for f3 in range(1, 8):
            emit(unit, 12, 9, None, f3=f3)
    for unit in range(2 + len(ALU), 128):
        emit(unit, 12, 9, None)

    for unit in (0, 1):
        emit(unit, -1, 3, 0 if unit else 3, rs1=0)
        emit(unit, 1, -1, 11 if unit else 7, rs2=0)
        emit(unit, 1, 0, 11 if unit else 7, rd=0)
        for a, b in ((10**12 + 1, 0), (-1, 0), (0, 31), (1, -1)):
            emit(unit, a, b, None)

    # Mix latencies and destinations. Model both Scout recurrences directly.
    mixed = []
    for seed in range(31):
        x = y = seed
        total = 0
        for n in range(65):
            if n in (0, 1, 2, 7, 64):
                mixed.extend([(0, n, seed, x), (1, n, seed, total)])
            x = (x*x + 7) % 31
            y = (y*y + 11 if y < 16 else 5*y + 17) % 31
            total += y

    for unit, fn in enumerate(ALU.values(), 2):
        emit(unit, -1, 3, fn(0, 3), rs1=0)
        emit(unit, -1, 3, fn(-1, 0), rs2=0)
        emit(unit, -1, 3, fn(-1, 3), rd=0)
        for a in (MIN, -1, 0, 1, MAX):
            for b in (MIN, -1, 0, 1, MAX):
                value = fn(a, b)
                mixed.append((unit, a, b, value if MIN <= value <= MAX else None))
    rng.shuffle(mixed)
    for row in mixed:
        emit(*row, rd=rng.randrange(32))
    return rows


def run(d):
    source = ROOT / "examples/chip/scout.rap"
    plan = json.loads(subprocess.check_output(
        ["node", ROOT / "certified/src/chip.js", source, d], timeout=30))
    units = plan["units"]
    assert [u["op"] for u in units] == ["STATE.ADVANCE", "ORBIT.SUM", "ADD"]
    # Keep both real graph units and add the remaining fabric ALU operations.
    for op in list(ALU)[1:]:
        units.append({"id": len(units), "op": op})
    (d / "mux.v").write_text(fabric(units))
    rows = vectors()
    with (d / "vectors.txt").open("w") as f:
        for row in rows:
            print(*(f"{v:x}" for v in row), file=f)
    subprocess.run(["iverilog", "-g2012", "-s", "chipmux_tb", "-o", "sim",
                    "unit0.v", "unit1.v", "mux.v", HERE / "chipmux_tb.v"],
                   cwd=d, check=True, timeout=30)
    result = subprocess.run(["vvp", "sim"], cwd=d, stdout=subprocess.PIPE, text=True, timeout=30)
    expected = f"PASS {len(rows)} requests, {sum(row[-1] != 0 for row in rows)} cancelled"
    if result.returncode or expected not in result.stdout:
        raise RuntimeError(result.stdout)
    print(result.stdout.splitlines()[0])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder))
