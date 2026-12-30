"""Compile source to self-contained RV64 RTL, assemble its ROM, and run jobs.

Requires Icarus Verilog and RISC-V GNU binutils (override CROSS_COMPILE).
Run with python3 certified/tests/chip.py from any working directory.
"""
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREFIX = os.environ.get("CROSS_COMPILE", "riscv64-unknown-elf-")
LIMIT = 10**12
MASK = (1 << 64) - 1
MAX = (1 << 63) - 1


def compile_chip(src, d, reject=False):
    job = subprocess.run([ROOT / "raptor", "chip", src, "-o", d],
                         capture_output=True, text=True, timeout=30)
    if reject:
        assert job.returncode and job.stderr.strip() and "Traceback" not in job.stderr, job
        return
    assert job.returncode == 0, job.stderr
    info = json.loads(job.stdout)
    assert info == json.loads((d / "chip.json").read_text())
    assert info["top"] == "raptor_chip"
    assert info["source_sha256"] == hashlib.sha256(src.read_bytes()).hexdigest()
    assert set(info["sha256"]) == {"boot.S", "boot.hex", "processor.v", "graphs.json"}
    for file, digest in info["sha256"].items():
        assert hashlib.sha256((d / file).read_bytes()).hexdigest() == digest

    units = json.loads((d / "graphs.json").read_text())
    assert len(units) == len(info["units"])
    for index, unit in enumerate(units):
        meta = info["units"][index]
        assert unit["id"] == meta["id"] == index and unit["op"] == meta["op"]
        if "graph" in unit:
            graph = unit["graph"]
            encoded = json.dumps(graph, separators=(",", ":")).encode()
            assert hashlib.sha256(encoded).hexdigest() == unit["digest"] == meta["digest"]
            assert len(graph["next"]) == meta["states"] and graph["limit"] == meta["count_max"]

    def run(*args):
        subprocess.run(args, cwd=d, check=True, timeout=30)

    run(PREFIX + "as", "-march=rv64i", "-mabi=lp64", "boot.S", "-o", "boot.o")
    run(PREFIX + "objcopy", "-j", ".text", "-O", "binary", "boot.o", "boot.bin")
    words = [int(w, 16) for w in (d / "boot.hex").read_text().splitlines()]
    assert (d / "boot.bin").read_bytes() == b"".join(w.to_bytes(4, "little") for w in words)
    assert len(words) == info["instructions"] and words[-1] == 0x00100073
    assert [w >> 25 for w in words if w & 0x707f == 0x0b] == [c[1] for c in info["calls"]]
    run("iverilog", "-g2012", "-s", "chip_tb", "-o", "sim",
        f"-DWORDS={len(words)}", f"-DCALLS={len(info['calls'])}", "processor.v", HERE / "chip_tb.v")
    return info


def simulate(d, rows, trace=False):
    with (d / "vectors.txt").open("w") as f:
        for row in rows:
            print(*(f"{n & MASK:x}" for n in row), file=f)
    cmd = ["vvp", "sim"]
    if trace:
        cmd.append("+trace_calls")
    result = subprocess.run(cmd, cwd=d, stdout=subprocess.PIPE, text=True, timeout=120)
    assert result.returncode == 0 and f"PASS {len(rows)} jobs," in result.stdout, result.stdout
    print(d.name, result.stdout.splitlines()[0], flush=True)


def vm_check(src, rows):
    # Send decimal strings so even 64-bit operands avoid JavaScript Number.
    script = """
const fs = require('node:fs'), VM = require('./certified/src/vm');
const fns = require('./certified/src/engine').take(fs.readFileSync(process.argv[1], 'utf8'));
for (const [x,y,want] of JSON.parse(fs.readFileSync(0, 'utf8'))) {
    const r = VM.execute(fns, [BigInt(x),BigInt(y)]);
    if (!r.ok || r.value !== BigInt(want))
        throw Error('VM mismatch at '+[x,y]+', expected '+want+', got '+r.value);
}
"""
    cases = [list(map(str, row[:3])) for row in rows if not row[3]]
    subprocess.run(["node", "-e", script, src], cwd=ROOT, input=json.dumps(cases),
                   text=True, check=True, timeout=30)
    print(src.stem, "PASS", len(cases), "exact VM comparisons", flush=True)


def walk(n, x, step):
    """Count a repeated state's complete laps, then step through the remainder."""
    seen, total = {}, 0
    while n and x not in seen:
        seen[x] = n, total
        x = step(x)
        total += x
        n -= 1
    if n:
        before, prefix = seen[x]
        laps, tail = divmod(n, before - n)
        total += laps * (total - prefix)
        for _ in range(tail):
            x = step(x)
            total += x
    return x, total


def vector(a, b, answer=None, chain=0, left=0, right=0):
    return a, b, answer if answer is not None else 0, int(answer is None), chain, left, right


def example(tmp, name, size, threshold, offset):
    src = ROOT / "examples/chip" / (name + ".rap")
    d = tmp / name
    info = compile_chip(src, d)
    assert [u["op"] for u in info["units"]] == ["STATE.ADVANCE", "ORBIT.SUM", "ADD"]
    assert info["calls"] == [["v0", 0, "arg0", "arg1"], ["v1", 1, "arg0", "arg1"],
                             ["v2", 1, "arg0", "v0"], ["v3", 2, "v1", "v2"]]
    assert info["output"] == "v3"
    compile_chip(src, d, reject=True)
    assert json.loads((d / "chip.json").read_text()) == info

    def rotor(x):
        return (x*x + 11 if x < threshold else 5*x + offset) % size

    advance, orbit, _ = json.loads((d / "graphs.json").read_text())
    assert advance["graph"]["next"] == [(i*i + 7) % size for i in range(size)]
    assert orbit["graph"]["next"] == [rotor(i) for i in range(size)]
    assert orbit["graph"]["weight"] == [str(rotor(i)) for i in range(size)]

    def oracle(n, seed):
        # Model source expressions directly, without reading generated graphs.
        x, _ = walk(n, seed, lambda v: (v*v + 7) % size)
        _, left = walk(n, seed, rotor)
        _, right = walk(n, x, rotor)
        return vector(n, seed, left + right, x, left, right)

    rng = random.Random(837)
    rows = [oracle(n, seed) for seed in (0, 1, threshold-1, threshold, size-1)
            for n in (*range(16), 31, 32, 33, 63, 64, 65, 127, 255)]
    vm_check(src, rows)
    for seed in range(size):
        rows.extend(oracle(n, seed) for n in (LIMIT, LIMIT-1, rng.randrange(LIMIT)))
    rows.extend(oracle(1 << bit, rng.randrange(size)) for bit in range(LIMIT.bit_length()))
    rows.extend(vector(a, b) for a, b in ((-1, 0), (LIMIT+1, 0), (0, size), (0, -1),
                                          (1 << 63, 1), (1, 1 << 40)))
    rows.append(oracle(LIMIT, size-1))
    simulate(d, rows, trace=True)

HEADER = "def run(x: int[2..20], y: int[1..40]):\n"


def extra_programs(tmp):
    def check(name, source, rows):
        src = tmp / (name + ".rap")
        src.write_text(source)
        info = compile_chip(src, tmp / name)
        vm_check(src, rows)
        simulate(tmp / name, rows)
        return info

    points = [(2, 40), (20, 1), (10, 10), (2, 1), (20, 40)]
    alu = HEADER + """    a = x - y
    b = min(a, 2)
    c = max(x - y, 0)
    return b + c + -2049
"""
    rows = [vector(x, y, min(x-y, 2) + max(x-y, 0) - 2049) for x, y in points]
    rows += [vector(x, y) for x, y in ((1, 2), (21, 2), (2, 0), (2, 41), (-1, -1))]
    assert check("signed", alu, rows)["reuse"] == 1

    # Expand two levels of helpers. Reversing the arguments to the second
    # absolute difference should reuse the result of the first.
    edges = (0, 1, 17, 500000, 999999, 1000000)
    rows = [vector(x, y, 4*abs(x-y) + abs(2*x-y)) for x in edges for y in edges]
    split = check("split", (ROOT / "examples/chip/split.rap").read_text(), rows)
    assert split["reuse"] == 1 and split["expanded"] == 4
    assert [u["op"] for u in split["units"]] == ["SUB", "ABS.DIFF", "ADD"]
    assert len(split["calls"]) == 6
    near = HEADER + "    return max(x,y) - min(y,3)\n"
    rows = [vector(x, y, max(x,y)-min(y,3)) for x, y in points]
    assert all(u["op"] != "ABS.DIFF" for u in check("near", near, rows)["units"])

    # Force both inputs to a custom operation to come from spilled values.
    wide = 81985529216486895
    live = "".join(f"    t{i} = x + {i}\n" for i in range(1, 41))
    expr = " + ".join(f"t{i}" for i in range(40, 0, -1))
    source = HEADER + live + f"    return {expr} + y + {wide}\n"
    rows = [vector(x, y, 40*x + 820 + y + wide) for x, y in points]
    assert check("spill", source, rows)["spills"] > 10

    # The interval admission rule must include both representable endpoints.
    source = HEADER + f"    a = x + {MAX-20}\n    return {wide}\n"
    check("ceiling", source, [vector(x, 1, wide) for x in (4, 5, 20)])
    source = HEADER + f"    return x - {MAX-37} - y\n"
    check("floor", source, [vector(2, y, 39-MAX-y) for y in (40, 39, 1)])

    source = """def step(seed: int[0..30], n: int[0..1000]):
    if n <= 0:
        return seed
    return step((seed + 1) % 31, n - 1)
"""
    rows = [vector(s, n, (s+n) % 31) for s in (0, 30) for n in (0, 1, 30, 31, 1000)]
    rows += [vector(31, 1), vector(0, 1001)]
    check("reversed", source, rows)

    # Two different callees with the same graph and parameters share hardware
    # and one execution. Different arguments still require a separate issue.
    source += "\n" + source.replace("step", "again") + """
def combined(n: int[0..1000], s: int[0..30]):
    a = step(s, n)
    b = again(s, n)
    c = step(0, n)
    return a + b - c
"""
    rows = [vector(n, s, 2*((s+n) % 31) - n % 31)
            for n in (0, 1, 31, 67, 1000) for s in (0, 15, 30)]
    shared = check("shared", source, rows)
    assert shared["reuse"] == 1 and len(shared["units"]) == 3
    assert [c[1] for c in shared["calls"]] == [0, 0, 1, 2]


def rejections(tmp):
    valid = HEADER + "    return x + y\n"
    examples = [
        valid.replace("int[2..20]", "int"),
        valid.replace("2..20", "-1..20"),
        valid.replace("2..20", f"0..{MAX+1}"),
        valid.replace("x + y", f"x + {MAX+1}"),
        HEADER + f"    a = x + {MAX-4}\n    return 0\n",
        HEADER + f"    return x - {MAX} - y\n",
        f"def f(a: int[0..{MAX}], b: int[0..1]):\n    return min(a+b,b)\n",
        HEADER + f"    return max(x,-{MAX}) - min(x,-{MAX})\n",
        "def tiny(n: int[0..4]):\n    return n + 1\n\n" + HEADER + "    return tiny(x)\n",
        valid + "# invalid UTF-8 byte \\xff",
        valid.replace("x + y", "x * y"),
        valid.replace("x + y", "x"),
        HEADER + "    print(x)\n    return x + y\n",
        HEADER + "    if x < y:\n        return x + y\n    return x - y\n",
        (ROOT / "examples/chip/scout.rap").read_text().replace("total += x", "total += i"),
        (ROOT / "examples/chip/scout.rap").read_text().replace("total += x", "total += x * 999999999999999999"),
    ]
    for text in examples:
        src = tmp / "reject.rap"
        src.write_bytes(text.encode().replace(b"\\xff", b"\xff"))
        compile_chip(src, tmp / "reject", reject=True)
        assert not (tmp / "reject").exists()
    print("PASS", len(examples), "unsupported or unsafe programs rejected")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        example(tmp, "scout", 31, 16, 17)
        example(tmp, "flight", 1009, 512, 77)
        extra_programs(tmp)
        rejections(tmp)
