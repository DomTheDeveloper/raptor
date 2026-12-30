"""Compare original and optimized integer arithmetic on the current CPU."""

import argparse
import csv
import os
import statistics as st
import subprocess as sp
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.dont_write_bytecode = True
from core.plan import plan


def quick(w, output=None):
    rows = []
    for name in ["exact", "cancel"]:
        for version in ["before", "after"]:
            src = ROOT / "tests" / (name + ".rap")
            ir, f = plan([src], original=version == "before")
            (w / (version + ".cpp")).write_bytes(
                b"#define main hidden_"
                + version.encode()
                + b"\n"
                + f["main.cpp"]
                + b"\n#undef main\n"
                + (
                    'extern "C" bool '
                    + version
                    + "(const Z& a,const Z& b,Z& o){return raptor_run_into(a,b,o).empty();}\n"
                ).encode()
            )
        sp.run(
            [
                "g++",
                "-O3",
                "-march=native",
                "-fno-lto",
                "-std=c++17",
                "before.cpp",
                "after.cpp",
                ROOT / "bench/paired.cpp",
                "-lgmpxx",
                "-lgmp",
                "-o",
                "trial",
            ],
            check=True,
            cwd=w,
        )
        s = sp.check_output([w / "trial"], cwd=w, text=True)
        raw = list(csv.reader(s.splitlines()))
        for bits in [15, 256, 4096]:
            data = [(float(a), float(b)) for k, i, n, a, b in raw if int(k) == bits]
            old = st.median(a for a, b in data)
            new = st.median(b for a, b in data)
            print(
                f"{name} up to {bits} bits, {old:.2f} -> {new:.2f} ns/value, {st.median(a / b for a, b in data):.3f}x paired, {sum(b < a for a, b in data)}/25 faster"
            )
        rows.extend([[name, *r] for r in raw])
    if output:
        with output.open("x", newline="") as f:
            writer = csv.writer(f)
            writer.writerow("name bits trial calls old_ns new_ns".split())
            writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="save raw samples to a new CSV file")
    cpu_set = os.sched_getaffinity(0)
    parser.add_argument("--cpu", type=int, default=min(cpu_set), help="logical CPU for this run")
    args = parser.parse_args()
    if args.cpu not in cpu_set:
        parser.error("select an available CPU")
    if args.out and (args.out.exists() or not args.out.parent.is_dir()):
        parser.error("choose a new file in an existing directory")
    os.sched_setaffinity(0, {args.cpu})
    try:
        with tempfile.TemporaryDirectory() as d:
            quick(Path(d), args.out)
    except (OSError, sp.CalledProcessError, ValueError) as e:
        sys.exit(f"raptor bench: {e}")


if __name__ == "__main__":
    main()
