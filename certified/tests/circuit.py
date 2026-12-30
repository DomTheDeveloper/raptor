"""Run with python3 certified/tests/circuit.py [--synth] and Icarus on PATH.

--synth also builds and simulates a flattened XC7 Scout netlist with Yosys.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from chip import HERE, ROOT, LIMIT, MASK, MAX, HEADER, vector, vm_check, walk


def compile_rtl(src, d, target="circuit", reject=False):
    opts = ["--parallel"] if target == "circuit" else []
    job = subprocess.run([ROOT / "raptor", target, src, "-o", d, *opts],
                         capture_output=True, text=True, timeout=30)
    if reject:
        assert job.returncode and job.stderr.strip() and "Traceback" not in job.stderr, job
        return
    assert job.returncode == 0, job.stderr
    info = json.loads(job.stdout)
    assert info == json.loads((d / (target + ".json")).read_text())
    assert info["top"] == "raptor_" + target
    assert info["source_sha256"] == hashlib.sha256(src.read_bytes()).hexdigest()
    for file, digest in info["sha256"].items():
        assert hashlib.sha256((d / file).read_bytes()).hexdigest() == digest
    if target == "circuit":
        assert set(info["sha256"]) == {"circuit.v", "graphs.json"}
        assert info["graph_instances"] == len(info["instances"])
        assert info["graph_instances"] + info["alu_nodes"] == len(info["calls"])
    return info


def simulate(d, rows, top="raptor_circuit", trace=False):
    if top == "raptor_chip":
        rtl = ["processor.v"]
    elif top == "raptor_circuit_xc7":
        subprocess.run(["yosys", "-q", "-p",
                        "read_verilog -sv circuit.v; "
                        "synth_xilinx -family xc7 -flatten -top raptor_circuit; check -assert; "
                        "rename raptor_circuit raptor_circuit_xc7; write_verilog -noattr mapped.v; "
                        "write_file cells_sim.v +/xilinx/cells_sim.v"],
                       cwd=d, check=True, timeout=180)
        rtl = ["mapped.v", "cells_sim.v"]
    else:
        rtl = ["circuit.v"]
    if trace:
        rtl.append("-DTRACE")
    subprocess.run(["iverilog", "-g2012", "-s", "circuit_tb", "-o", "sim",
                    "-DDUT=" + top, *rtl, HERE / "circuit_tb.v"], cwd=d, check=True, timeout=60)
    with (d / "vectors.txt").open("w") as f:
        for row in rows:
            print(*(f"{n & MASK:x}" for n in row), file=f)
    run = subprocess.run(["vvp", "sim"], cwd=d, text=True, stdout=subprocess.PIPE, timeout=120)
    match = re.search(rf"PASS {len(rows)} jobs, max (\d+) cycles", run.stdout)
    assert run.returncode == 0 and match, run.stdout
    print(d.name, top, match.group(), flush=True)
    return int(match[1])


def examples(name, size, threshold, offset, synth):
    src = ROOT / "examples/chip" / (name + ".rap")

    def oracle(n, s):
        if name == "split":
            return vector(n, s, 4*abs(n-s) + abs(2*n-s))
        seed, _ = walk(n, s, lambda x: (x*x + 7) % size)

        def rotor(x):
            return (x*x + 11 if x < threshold else 5*x + offset) % size

        _, left = walk(n, s, rotor)
        _, right = walk(n, seed, rotor)
        return vector(n, s, left + right, seed, left, right)

    has_graphs = name != "split"
    limit = LIMIT if has_graphs else 10**6
    seeds = sorted({0, 1, threshold-1, threshold, size-1})
    rows = [oracle(n, s) for n in (0, 1, 2, 3, 17, 31, 64, 127) for s in seeds]
    vm_check(src, rows)
    rows.extend(oracle(n, s) for s in (range(size) if has_graphs else seeds)
                for n in (limit-1, limit))
    rows.extend([vector(-1, 0), vector(0, -1), vector(1, size), vector(limit+1, 0), oracle(1, 1)])
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder) / name
        info = compile_rtl(src, d)
        compile_rtl(src, d, reject=True)
        assert info == json.loads((d / "circuit.json").read_text())
        assert info == compile_rtl(src, d.parent / "repeat")
        assert (info["graph_depth"], info["graph_instances"]) == ((2, 3) if has_graphs else (0, 0))
        if has_graphs:
            assert [i["requires"] for i in info["instances"]] == [[], [], ["v0"]]
        else:
            assert info["reuse"] == 1 and info["alu_nodes"] == 6
        cycles = simulate(d, rows, trace=has_graphs)
        assert cycles == (48 if has_graphs else 1)
        if synth and name == "scout":
            assert simulate(d, rows, "raptor_circuit_xc7") == cycles
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder) / name
        cpu = compile_rtl(src, d, "chip")
        assert all(cpu[k] == info[k] for k in ("units", "calls", "output", "ranges"))
        old = simulate(d, rows, "raptor_chip")
        assert old > cycles
        assert old == (90 if has_graphs else 27)


def extra(tmp):
    src = tmp / "signed.rap"
    src.write_text(HEADER + """    a = x - y
    return min(a, 2) + max(x - y, 0) - 81985529216486895
""")
    rows = [vector(x, y, min(x-y, 2) + max(x-y, 0) - 81985529216486895)
            for x, y in ((2, 40), (20, 1), (10, 10), (2, 1), (20, 40))]
    rows.extend([vector(1, 1), vector(2, 0), vector(21, 1), vector(20, 41)])
    assert compile_rtl(src, tmp / "signed")["reuse"] == 1
    vm_check(src, rows)
    assert simulate(tmp / "signed", rows) == 1

    # Exercise both signed endpoints and a direct literal output even though
    # an earlier checked addition is still present in the schedule.
    for name, body, rows in (
        ("floor", f"    return x - {MAX-37} - y\n", [vector(2, 40, -MAX-1)]),
        ("ceiling", f"    return x + {MAX-20}\n", [vector(20, 1, MAX)]),
        ("literal", f"    a = x + y\n    return -{MAX}\n", [vector(20, 1, -MAX)]),
    ):
        src = tmp / (name + ".rap")
        src.write_text(HEADER + body)
        compile_rtl(src, tmp / name)
        vm_check(src, rows)
        assert simulate(tmp / name, rows) == 1

    # Two independent producers, two consumers through distinct ALU paths,
    # reversed count/seed arguments and a repeated call shared by both users.
    src = tmp / "fanout.rap"
    src.write_text("""def step(s: int[0..30], n: int[0..1000]):
    if n <= 0:
        return s
    return step((s+1) % 31, n-1)

def run(n: int[0..1000], s: int[0..30]):
    a = step(s, n)
    b = step(0, n)
    c = step(min(a,b), n)
    d = step(max(step(s,n),b), n)
    return a + c - d
""")
    info = compile_rtl(src, tmp / "fanout")
    assert info["reuse"] == 1 and info["graph_instances"] == 4
    assert [i["requires"] for i in info["instances"]] == [[], [], ["v0", "v1"], ["v0", "v1"]]
    rows = []
    for n in (0, 1, 15, 30, 31, 63, 1000):
        for s in (0, 1, 15, 30):
            a, b = (s+n) % 31, n % 31
            rows.append(vector(n, s, a + (min(a,b)+n) % 31 - (max(a,b)+n) % 31))
    vm_check(src, rows)
    simulate(tmp / "fanout", rows)

    for body in ("    return x * y\n", f"    a = x + {MAX}\n    return 0\n",
                 "    print(x)\n    return x + y\n", f"    return x - {MAX} - y\n"):
        src.write_text(HEADER + body)
        compile_rtl(src, tmp / "reject", reject=True)
        assert not (tmp / "reject").exists()
    print("PASS unsafe and unsupported programs rejected")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--synth", action="store_true")
    args = cli.parse_args()
    examples("scout", 31, 16, 17, args.synth)
    examples("flight", 1009, 512, 77, args.synth)
    examples("split", 1000001, 500000, 0, args.synth)
    with tempfile.TemporaryDirectory() as folder:
        extra(Path(folder))
        for name, backend in [("scout","phase"), ("flight","parallel"), ("split","parallel")]:
            src = ROOT / "examples/chip" / (name + ".rap")
            d = Path(folder) / name
            r = subprocess.check_output([ROOT / "raptor", "circuit", src, "-o", d], timeout=30)
            info = json.loads(r)
            assert info["backend"] == backend
            assert info == json.loads((d / "circuit.json").read_text())
            for file, digest in info["sha256"].items():
                assert hashlib.sha256((d / file).read_bytes()).hexdigest() == digest
            other = Path(folder) / (name + "-forced")
            if backend == "phase":
                subprocess.run([ROOT / "raptor", "machine", src, "--cpu", "x86-64", "-o", other],
                               stdout=subprocess.DEVNULL, check=True, timeout=30)
                assert info["top"] == "raptor_phase" and info["initiation_interval"] == 1
                assert (d / "table.json").read_bytes() == (other / "table.json").read_bytes()
                ref = other / "phase.v"
            else:
                compile_rtl(src, other)
                assert info["top"] == "raptor_circuit" and info["reason"]
                ref = other / "circuit.v"
            assert (d / "circuit.v").read_bytes() == ref.read_bytes()
            print("PASS", name, "automatic selection", backend)
