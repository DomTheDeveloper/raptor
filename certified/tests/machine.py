"""Compare both x86-64 targets and streamed RTL against source-level oracles.

Run python3 certified/tests/machine.py [--synth] [--build] on x86-64 Linux with Node, GCC, GNU
binutils and Icarus Verilog. Add --synth for XC7 logic simulation with Yosys.
Add --build for g++ and GMP on the normal compiler path.
"""
import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXAMPLES = ROOT / "examples/chip"
MAX = (1 << 63) - 1
MASK = (1 << 64) - 1
LIMIT = 10**12


def compile_machine(src, d, cpu="native", reject=None):
    args = [sys.executable, ROOT / "raptor", "machine", src, "-o", d]
    if cpu != "native":
        args.extend(["--cpu", cpu])
    p = subprocess.run(args, capture_output=True, text=True, timeout=30)
    if reject:
        assert p.returncode and reject in p.stderr and "Traceback" not in p.stderr, p
        assert not d.exists()
        return
    assert p.returncode == 0, p.stderr
    info = json.loads(p.stdout)
    assert info == json.loads((d / "machine.json").read_text())
    assert info["cpu"]["cpu"] == cpu
    assert info["source_sha256"] == hashlib.sha256(src.read_bytes()).hexdigest()
    assert set(info["sha256"]) == {"machine.S", "machine.o", "machine.so", "machine.bin",
                                   "disassembly.txt", "phase.v", "table.json"}
    for name, digest in info["sha256"].items():
        assert hashlib.sha256((d / name).read_bytes()).hexdigest() == digest
    # Verify that the bytes tested via ctypes are the exported raw image.
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", "machine.so", "linked.bin"],
                   cwd=d, check=True, timeout=10)
    assert (d / "linked.bin").read_bytes() == (d / "machine.bin").read_bytes()
    assert (d / "machine.bin").stat().st_size == info["code"]["image_bytes"]
    return info


def check_cpu(d, rows):
    word = ctypes.c_int64
    run = ctypes.CDLL(str(d / "machine.so")).raptor_run
    run.argtypes = [word, word, ctypes.POINTER(word)]
    run.restype = ctypes.c_bool
    valid = next(row for row in rows if not row[3])
    assert not run(valid[0], valid[1], None)
    for a, b, expected, bad in rows:
        sentinel = 0x6543210123456789
        out = word(sentinel)
        ok = run(a, b, ctypes.byref(out))
        assert ok == (not bad) and out.value == (sentinel if bad else expected), (
            d.name, a, b, expected, bad, ok, out.value)


def check_rtl(d, rows, mapped=False):
    with (d / "vectors.txt").open("w") as f:
        for row in rows:
            print(*(f"{v & MASK:x}" for v in row), file=f)
    rtl = ["phase.v"]
    if mapped:
        subprocess.run(["yosys", "-q", "-p",
                        "read_verilog -sv phase.v; synth_xilinx -family xc7 "
                        "-flatten -top raptor_phase; check -assert; "
                        "write_verilog -noattr mapped.v; write_file cells_sim.v +/xilinx/cells_sim.v"],
                       cwd=d, check=True, timeout=180)
        rtl = ["mapped.v", "cells_sim.v"]
    subprocess.run(["iverilog", "-g2012", "-s", "machine_tb", "-o", "sim",
                    *rtl, HERE / "machine_tb.v"], cwd=d, check=True, timeout=30)
    p = subprocess.run(["vvp", "sim"], cwd=d, capture_output=True, text=True, timeout=180)
    assert p.returncode == 0 and f"PASS {len(rows)} jobs" in p.stdout, p.stdout + p.stderr


def exercise(tmp, src, seeds, lo, hi, oracle, period, bits, quotient, reversed_args=False, synth=False):
    # Include counts near powers of two and the last full period even when
    # the source permits all 63 nonnegative bits. Probe every seed.
    rng = random.Random(2841)
    counts = set(range(lo, lo + 64)) | set(range(hi - 16, hi + 1))
    counts.update((1 << i) + offset for i in range(hi.bit_length()) for offset in (-1, 0, 1))
    counts = sorted(n for n in counts if lo <= n <= hi)
    rows = []
    for s in seeds:
        for n in counts + [rng.randint(lo, hi) for _ in range(32)]:
            rows.append((n, s, oracle(n, s), 0))
        for n in sorted({lo - 1, hi + 1 if hi < MAX else -1, -1, -(1 << 63)}):
            rows.append((n, s, 0, 1))
    for s in sorted({seeds[0] - 1, seeds[-1] + 1, -1, 1 << 40, MAX}):
        rows.extend([(lo, s, 0, 1), (hi, s, 0, 1)])
    if reversed_args:
        rows = [(s, n, v, bad) for n, s, v, bad in rows]
    rng.shuffle(rows)

    for cpu in ("native", "x86-64"):
        d = tmp / f"{src.stem}-{cpu}"
        info = compile_machine(src, d, cpu)
        code = info["code"]
        assert info["phase"]["period"] == period
        assert info["phase"]["count"] == int(reversed_args)
        assert code["element_bits"] == bits
        bmi2 = quotient == "mul" and "BMI2" in info["cpu"]["features"]
        assert code["quotient"] == ("mulx" if bmi2 else quotient)
        assert code["required"] == (["BMI2"] if bmi2 else [])
        check_cpu(d, rows)
        if cpu == "native":
            native = d
        else:
            for name in ("phase.v", "table.json"):
                assert (native / name).read_bytes() == (d / name).read_bytes()
            check_rtl(d, rows)
            if synth:
                check_rtl(d, rows, mapped=True)
                print(src.stem, "PASS", len(rows), "jobs on XC7 netlist", flush=True)
    print(src.stem, "PASS", len(rows), "jobs each on native, x86-64 and RTL", flush=True)


def doubling(step):
    """Compose 2**k source steps, keeping the end state and total visited."""
    powers = [[(step(s), step(s)) for s in range(31)]]
    for _ in range(1, LIMIT.bit_length()):
        prev = powers[-1]
        powers.append([(prev[s][0], total + prev[s][1]) for s, total in prev])

    def walk(n, s):
        total = 0
        for k, table in enumerate(powers):
            if n & (1 << k):
                s, delta = table[s]
                total += delta
        return s, total
    return walk


def normal_build(tmp, loss):
    def raptor(*args):
        return subprocess.check_output([sys.executable, ROOT / "raptor", *args], timeout=120)
    scout = EXAMPLES / "scout.rap"
    program = tmp / "cli"
    raptor("build", scout, "-o", program)
    assert json.loads(raptor("verify", program))["status"] == "reproduced"
    assert subprocess.check_output([program, str(LIMIT), "7"], timeout=3).strip() == b"36000000000012"
    for n, j in (("-1", "0"), ("0", "31"), (str(LIMIT+1),"7")):
        job = subprocess.run([program, n, j], capture_output=True, timeout=3)
        assert job.returncode and b"InvalidError" in job.stdout + job.stderr
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", program, tmp/"raw"], check=True)
    assert (tmp/"raw").read_bytes().count((tmp/"scout-x86-64/machine.bin").read_bytes()) == 1
    for name, source, opts in [("old",scout,["--original"]), ("large",EXAMPLES/"flight.rap",[])]:
        out = tmp/name
        raptor("emit", source, "-o", out, *opts)
        assert "raptor_joint_phase" not in (out/"main.cpp").read_text()
    out = tmp/"loss-cli"
    raptor("emit", loss, "-o", out)
    assert "raptor_joint_phase" in (out/"main.cpp").read_text()
    for choice in ("-march=native", "-mno-bmi2"):
        subprocess.run(["g++", "-std=c++17", "-O3", choice, "main.cpp", "-pthread",
                        "-lgmpxx", "-lgmp", "-o", "loss"], cwd=out, check=True, timeout=90)
        assert int(subprocess.check_output([out/"loss","5",str(LIMIT)], timeout=3)) == -9998*LIMIT
    print("PASS default CLI, verified rebuild, exact .text payload, guards, fallback and reversed arguments")


def suite(tmp, synth=False, build=False):
    chain = doubling(lambda x: (x*x + 7) % 31)
    rotor = doubling(lambda x: (x*x + 11 if x < 16 else 5*x + 17) % 31)

    def scout(n, s):
        return rotor(n, s)[1] + rotor(n, chain(n, s)[0])[1]

    exercise(tmp, EXAMPLES / "scout.rap", range(31), 0, LIMIT, scout, 4, 16, "shift", synth=synth)

    # Disjoint cycles with opposite signs require a common period of 15.
    loss = tmp / "loss.rap"
    loss.write_text(f"""def loss(seed: int[0..7], n: int[0..{LIMIT}]):
    x = seed
    total = 0
    for i in range(n):
        if x < 3:
            x = (x + 1) % 3
            total += x + 10003
        else:
            x = 3 + (x - 2) % 5
            total += x - 10003
    return total

def run(seed: int[1..7], n: int[2..{LIMIT}]):
    return loss(seed, n)
""")

    def signed(n, s):
        if s < 3:
            return (n // 3)*3 + sum((s+i+1) % 3 for i in range(n % 3)) + 10003*n
        return (n // 5)*10 + sum((s-2+i) % 5 for i in range(n % 5)) - 10000*n

    exercise(tmp, loss, range(1, 8), 2, LIMIT, signed, 15, 32, "mul", reversed_args=True)

    step = f"""def step(n: int[0..{MAX}], seed: int[0..6]):
    if n <= 0:
        return seed
    return step(n-1, (seed+1) % 7)

def run(n: int[0..{MAX}], seed: int[0..6]):
"""
    wide = tmp / "wide.rap"
    wide.write_text(step + "    return step(n, seed) - n + 1099511627776\n")
    exercise(tmp, wide, range(7), 0, MAX, lambda n, s: (s+n) % 7 - n + (1 << 40),
             7, 64, "div")

    # A single column, large seed base and negative 41-bit gain.
    single = tmp / "single.rap"
    single.write_text("""def tally(n: int[0..1000000], seed: int[0..1]):
    x = seed
    total = 0
    for i in range(n):
        x = (x + 1) % 1
        total += x - 1099511627776
    return total

def run(n: int[0..1000000], seed: int[8589934592..8589934592]):
    return tally(n, seed - 8589934592)
""")
    exercise(tmp, single, [1 << 33], 0, 10**6, lambda n, s: -(n << 40), 1, 64, "shift")

    nonlinear = tmp / "nonlinear.rap"
    nonlinear.write_text(step + "    return min(step(n, seed), n)\n")
    compile_machine(nonlinear, tmp / "reject", reject="different slopes")
    compile_machine(EXAMPLES / "flight.rap", tmp / "reject", reject="joint expansion too large")
    compile_machine(EXAMPLES / "split.rap", tmp / "reject", reject="finite-state operation")
    print("PASS nonlinear, oversized and graph-free programs rejected")
    if build:
        normal_build(tmp, loss)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    cli = argparse.ArgumentParser()
    cli.add_argument("--synth", action="store_true")
    cli.add_argument("--build", action="store_true")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        suite(Path(folder), args.synth, args.build)
