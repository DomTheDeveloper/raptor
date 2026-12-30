"""Compare Scout RTL and its functional XC7 netlist with a source-level oracle.

Run python3 certified/tests/chip_net.py with Yosys and Icarus Verilog on PATH.
"""
import json
from pathlib import Path
import subprocess
import tempfile

from chip import HERE, ROOT, LIMIT, simulate, vector, walk


def oracle(n, seed):
    if not (0 <= n <= LIMIT and 0 <= seed < 31):
        return vector(n, seed)

    def rotor(x):
        return (x*x + 11 if x < 16 else 5*x + 17) % 31

    x, _ = walk(n, seed, lambda v: (v*v + 7) % 31)
    _, left = walk(n, seed, rotor)
    _, right = walk(n, x, rotor)
    return vector(n, seed, left + right, x, left, right)


def check(d):
    subprocess.run([ROOT / "raptor", "chip", ROOT / "examples/chip/scout.rap", "-o", d],
                   check=True, stdout=subprocess.DEVNULL, timeout=30)
    plan = json.loads((d / "chip.json").read_text())
    subprocess.run(["yosys", "-q", "-p",
                    "read_verilog -sv processor.v; "
                    "synth_xilinx -family xc7 -flatten -top raptor_chip; check -assert; "
                    "rename raptor_chip raptor_chip_xc7; write_verilog -noattr mapped.v; "
                    "write_file cells_sim.v +/xilinx/cells_sim.v"],
                   cwd=d, check=True, timeout=180)
    subprocess.run(["iverilog", "-g2012", "-s", "chip_net_tb", "-o", "sim",
                    f"-DWORDS={plan['instructions']}", f"-DCALLS={len(plan['calls'])}",
                    "processor.v", "mapped.v", "cells_sim.v", HERE / "chip_tb.v",
                    HERE / "chip_net_tb.v"], cwd=d, check=True, timeout=60)
    counts = (0, 1, 3, 17, 999, 750000000001, LIMIT, LIMIT + 1)
    rows = [oracle(n, seed) for n in counts for seed in range(32)]
    rows.extend([oracle(-1, 0), oracle(1, 1 << 40), oracle(LIMIT - 1, 30)])
    simulate(d, rows, trace=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp) / "scout-xc7")
