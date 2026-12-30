"""Exercise one build API, replay compiler output and reject mutated evidence."""

import argparse
import csv
import json
import os
import re
import subprocess as sp
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.dont_write_bytecode = True
from core.build import build, receipt, verify
from core.plan import plan
from core.scalar import prove_identity

E = ROOT / "examples"


def options(profile="auto", inc=False):
    return dict(profile=profile, incremental=inc, original=False)


def refuse(fn, *args):
    try:
        fn(*args)
    except (ValueError, RuntimeError):
        return
    raise RuntimeError("accepted invalid case " + str(fn))


def call(dest, *args, fail=False):
    p = sp.run([dest, *map(str, args)], capture_output=True, timeout=15)
    if (p.returncode == 0) == fail:
        raise RuntimeError((dest, args, p.stderr, p.stdout))
    return p.stdout.decode().strip()


def kept(tmp):
    """What one build leaves for the next saves time and changes nothing."""
    from core import headers

    home, dest, src = tmp / "cache", tmp / "kept", E / "channel.rap"
    os.environ["RAPTOR_CACHE"] = str(home)
    used = []
    use = headers.Headers.use

    def watched(self, *args):
        used.append(use(self, *args))
        return used[-1]

    headers.Headers.use = watched

    def make():
        used.clear()
        c, _ = build([src], dest, options(), True)
        assert len(used) == 1
        return c["binary"], bool(used[0])

    plain, first = make()
    assert not first or home.exists()
    assert make() == (plain, True)
    [folder] = home.glob("headers-*")
    big, text, made = (folder / n for n in ("pre.h.gch", "pre.h", "made.json"))
    # Damage: of the same size, of another size, other headers, another g++ option.
    good = big.read_bytes()
    big.write_bytes(good[:4096] + bytes(len(good) - 4096))
    assert make()[0] == plain
    big.write_bytes(good[:-1])
    assert make()[0] == plain and make() == (plain, True)
    text.write_text("#error foreign\n")
    assert make()[0] == plain and make() == (plain, True)
    c = json.loads(made.read_bytes())
    c["uses"][0][2] += 1
    made.write_text(json.dumps(c))
    assert make()[0] == plain and make() == (plain, True)
    home.chmod(0o777)  # others could have written this
    assert make() == (plain, False)
    home.chmod(0o700)
    os.environ["RAPTOR_CACHE"] = "/proc/raptor"
    assert make() == (plain, False)
    os.environ["RAPTOR_CACHE"] = str(home)
    # The report about time and memory.
    raptor = [ROOT / "raptor", "build", tmp / "report.rap", "-o", tmp / "report"]
    raptor[2].write_text("halt def main(n: int) -> int:\n    var s: int = 0\n    for i in range(9):\n        s = s + i * n\n    return s\n")
    say = lambda: json.loads(sp.run(raptor, capture_output=True, check=True).stdout)["proved"]
    first = say()
    [report] = (home / "reports").iterdir()
    assert first and json.loads(report.read_bytes()) == first == say()
    report.write_text("[1]")
    assert say() == first
    report.write_text('["Forged."]')
    report.chmod(0o666)
    assert say() == first
    # Both constant bounds 9 and 90 fold to the same cost. A dynamic
    # bound changes the work and must invalidate the old source report.
    raptor[2].write_text(raptor[2].read_text().replace("range(9)", "range(n)"))
    sp.run(["rm", str(tmp / "report"), str(tmp / "report.cert.json")], check=True)
    updated = say()
    assert updated != first
    assert len(list((home / "reports").iterdir())) == 2
    assert updated == say()
    headers.Headers.use = use
    print("PASS kept headers and reports: same programs, and damaged or foreign ones are not used.")


def run(tmp, output):
    start = time.perf_counter_ns
    art = {}
    rows = []

    def compile_case(name, paths, opt):
        target = tmp / name
        t = start()
        c, s = build(paths, target, opt)
        t1 = start()
        assert s == "built"
        _, s2 = build(paths, target, opt)
        t2 = start()
        assert s2 == "reused"
        verify(target, paths)
        t3 = start()
        ir = c["ir"]
        v = [
            name,
            ir["profile"],
            ir["abi"],
            target.stat().st_size,
            len(ir["obligations"]),
            *["%.3f" % ((b - a) / 1e6) for a, b in [(t, t1), (t1, t2), (t2, t3)]],
        ]
        print(*v, flush=True)
        rows.append(v)
        art[name] = target

    originals = sorted(E.glob("*.rap")) + [
        ROOT / "images/examples/blur.rap",
        ROOT / "mazes/src/route.rap",
    ]
    cpu = Path("/proc/cpuinfo").read_text().split("\n\n")[0]
    have_grid = all(flag in cpu.split() for flag in ("avx512vbmi", "avx512bw", "avx512vl"))
    excluded = {"deadlock"}
    for path in originals:
        if path.stem == "route" and not have_grid:
            # Test the backend's precise refusal on AVX2-only hosts.
            # Admission must still succeed without writing an unusable ELF.
            assert plan([path])[0]["abi"] == "graph"
            try:
                build([path], tmp / "route", options())
            except ValueError as error:
                assert str(error) == "this graph schedule requires x86 AVX-512 VBMI/BW/VL"
            else:
                raise AssertionError("accepted unsupported graph ISA")
            assert not (tmp / "route").exists() and not receipt(tmp / "route").exists()
            excluded.add("route")
            print("PASS graph ISA refusal. Native route execution unavailable on this CPU.")
            continue
        if path.stem == "deadlock":
            refuse(plan, [path])
            continue
        compile_case(path.stem, [path], options())
    assert len(rows) == len(originals) - len(excluded) >= 30
    assert set(art) == {p.stem for p in originals} - excluded
    for p in sorted((ROOT / "certified/rejected").glob("*.rap")):
        refuse(plan, [p])
    for p in sorted((ROOT / "bench/general/bytes").glob("*.rap")):
        compile_case(p.stem, [p], options())
    inputs = [
        E / (f + ".rap")
        for f in "canceled flat invoice rescale revenue risk units".split()
    ]
    compile_case("report", [E / "invoice.rap"], options("reports"))
    compile_case("shared", inputs, options())
    compile_case("updates", inputs, options(inc=True))
    compile_case("exact", [ROOT / "tests/exact.rap"], options())
    compile_case("cancel", [ROOT / "tests/cancel.rap"], options())
    assert call(art["damp"], 100, 3) == "10"
    assert call(art["divide"], -11, 2) == "-5"
    call(art["divide"], 1, 0, fail=True)
    assert call(art["scan"], "[11,0,31]") == "42"
    assert call(art["seat"], "[42,0,1,2]", 1) == "42"
    assert call(art["settle"], 40) == "42"
    assert call(art["channel"], -257) == "255"
    assert call(art["squares"], 10) == "285"
    assert call(art["squares"], -100) == "0"
    # Without a halting proof, the last argument may be a step limit.
    assert call(art["open"], 7, 1000) == "0"
    assert call(art["open"], 7, 7) == "0"
    call(art["open"], 7, 6, fail=True)
    assert call(art["open"], 7) == "0"
    call(art["forever"], 1, 1000, fail=True)
    inp = tmp / "input.csv"
    inp.write_text("3,7\n-1,2\n")
    for k in ["invoice", "report", "revenue", "rescale"]:
        assert call(art[k], inp) == "19"
    assert call(art["shared"], inp).split() == ["0", "30", "19", "19", "19", "5", "2"]
    for x in (0, 1, -4, 2**63, -(2**64), 10**900):
        for y in (1, -1, 2**64 + 3, -(10**500)):
            assert int(call(art["exact"], x, y)) == x
            assert int(call(art["cancel"], x, y)) == x
    call(art["exact"], 1, 0, fail=True)
    for k in ("exact", "cancel"):
        assert len(json.loads(receipt(art[k]).read_bytes())["ir"]["obligations"]) > 1

    def cli(k, *args):
        return call(ROOT / "raptor", "exec", art[k], *args)

    inp.write_bytes(bytes([93]) * 600 * 512)
    img = tmp / "out.raw"
    cli("blur", "--input", inp, "--output", img)
    assert img.read_bytes() == bytes([93]) * 474 * 386
    inp.write_bytes(b"x\n\ny\n")
    assert cli("lines", "--input", inp) == "3"
    if have_grid:
        grid = [
            [j for j in [i - 1, i + 1] if 0 <= j < 63 and i // 9 == j // 9]
            for i in range(63)
        ]
        assert json.loads(cli("route", "--args", json.dumps([grid, 0, 8, 9]))) == list(
            range(9)
        )
        assert json.loads(cli("route", "--args", json.dumps([grid, 0, 9, 9]))) == []
        call(
            ROOT / "raptor",
            "exec",
            art["route"],
            "--args",
            json.dumps([grid, 0, 256, 9]),
            fail=True,
        )
    reject = tmp / "wrong.rap"
    for src in [
        "def err(a: int, b: int) -> int:\n    return (a * b) / b\n",
        "def err(a: int) -> int:\n    return 0 * (1 / 0)\n",
        (ROOT / "mazes/src/route.rap").read_text().replace("popleft()", "pop()"),
    ]:
        reject.write_text(src)
        refuse(plan, [reject])
    refuse(prove_identity, ("*", "x", "x"), ("+", "x", "x"))
    # The specialized front ends take the halting keywords too.
    for old, new, path in [
        ("finite def", "halt def", ROOT / "mazes/src/route.rap"),
        ("def", "halt def", ROOT / "images/examples/blur.rap"),
    ]:
        named = tmp / ("halt_" + path.name)
        named.write_text(path.read_text().replace(old, new, 1))
        assert plan([named])[0]["profile"] == plan([path])[0]["profile"]
    # The report front ends read halt and mayhalt, and refuse a claim that is false for them.
    for path in [*sorted(E.glob("*.rap"))]:
        text = path.read_text()
        if not re.search(r"^halt def", text, re.M) or path.stem == "deadlock":
            continue
        ir, files = plan([path])
        for word, same in [("", True), ("mayhalt ", True), ("nohalt ", False)]:
            named = tmp / ("word_" + path.name)
            named.write_text(re.sub(r"(?m)^halt (?=def)", word, text))
            if not same:
                refuse(plan, [named])
                continue
            other = plan([named])[1]
            for name in files:
                if name != "plan.json":
                    assert re.sub(rb"(?m)^(halt|mayhalt) (?=def)", b"", files[name]) == re.sub(
                        rb"(?m)^(halt|mayhalt) (?=def)", b"", other[name]
                    ), (path, name)
    # A claim never costs an optimization.
    for word in ["", "halt ", "mayhalt ", "finite ", "open "]:
        named = tmp / "word.rap"
        for body, rule in [("x * 3 + x * 5", "integer polynomial"), ("x", "direct exact projection")]:
            named.write_text(word + "def f(x: int) -> int:\n    return " + body + "\n")
            assert plan([named])[0]["obligations"][-1]["rule"] == rule, (word, body)
    target = art["damp"]
    cert = receipt(target)
    original = cert.read_bytes()
    changed = json.loads(original)
    changed["ir"]["entry"] = "forged"
    cert.write_text(json.dumps(changed))
    refuse(verify, target)
    from core.plan import digest, dumps

    changed["plan_hash"] = digest(dumps(changed["ir"]))
    cert.write_text(json.dumps(changed))
    refuse(verify, target)
    cert.write_bytes(original)
    refuse(verify, target, [E / "channel.rap"])
    target.write_bytes(target.read_bytes() + b"!")
    refuse(verify, target)
    print(
        "PASS builds and clean replays",
        len(rows),
        "including all supported originals, overlap, wrappers, mutations and domain boundaries.",
    )
    if output:
        with open(output, "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(
                [
                    "program",
                    "profile",
                    "abi",
                    "bytes",
                    "obligations",
                    "clean_ms",
                    "reuse_ms",
                    "verify_ms",
                ]
            )
            w.writerows(rows)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without Python -O")
    p = argparse.ArgumentParser()
    p.add_argument("--output")
    with tempfile.TemporaryDirectory() as folder:
        kept(Path(folder))
        run(Path(folder), p.parse_args().output)
