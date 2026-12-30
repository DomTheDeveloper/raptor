#!/usr/bin/env python3
"""Run focused Raptor regressions and optional extended suites with a JSON evidence log."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
# These run separately under ./raptor test --full. Include both functional
# and range-sums again because we also run their native variants here.
COVERED = set("""article catalog foundation policies vectors relations halting keywords
safety everyday recurse sums growth accepts smart cost least tight theory decided
marks rooms workspace""".split())
# The RTL simulator and WebAssembly driver need optional toolchains.
SPECIAL = {"orbitrtl", "policy-perf", "storage-perf", "kernel", "leap"}
# These hold several compiler images or compile large native translation
# units. Run them one at a time, including when --jobs is greater than one.
SERIAL = {"lh-numeric", "arrays", "kernel", "leap"}


def commands(all_tests):
    yield ["node", "certified/tests/lh-syntax.js", "--native"]
    yield ["node", "certified/tests/lh-numeric.js", "--native"] + (["--extended"] if all_tests else [])
    for file in ("lh_cli", "lh_polynomial", "lh_backends"):
        yield [sys.executable, f"tests/{file}.py"]
    yield ["node", "tests/workspace.js"]
    if not all_tests:
        return
    for name in ("column-blocks", "column-diagnostics", "columns"):
        yield [sys.executable, f"certified/tests/{name}.py"]
    for folder in ("certified/tests", "tests"):
        for p in sorted((ROOT / folder).glob("*.js")):
            if p.stem in COVERED | SPECIAL or p.name.startswith("lh"):
                continue
            args = ["--native"] if "'--native'" in p.read_text() else []
            yield ["node", "--max-old-space-size=560", str(p.relative_to(ROOT)), *args]
    for suite in ("policy-perf", "storage-perf"):
        yield ["node", "certified/tests/" + suite + ".js", "--verify"]
    # kernel.js reloads the compiler repeatedly. Partition families, preserving
    # all cold, warm and reversed compilation orders within each family.
    for part in range(4):
        yield ["node", "--max-old-space-size=640", "certified/tests/kernel.js", f"{part}/4"]
    yield ["node", "--max-old-space-size=640", "certified/tests/leap.js"]


def run(command):
    start = time.monotonic()
    proc = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, errors="replace")
    record = dict(command=["python3" if c == sys.executable else c for c in command],
                  exit=proc.returncode, seconds=round(time.monotonic() - start, 3),
                  stdout=proc.stdout, stderr=proc.stderr)
    print("PASS" if not record["exit"] else "FAIL", shlex.join(record["command"]),
          record["seconds"], flush=True)
    if record["exit"]:
        print(f"exit {record['exit']}", proc.stdout[-1000:], proc.stderr[-1600:],
              file=sys.stderr, flush=True)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="also run extended numerics, column checks and standalone JS suites")
    parser.add_argument("--jobs", type=int, default=1, help="workers for smaller tests, default 1")
    parser.add_argument("--log", type=Path, help="write a new JSON file with per-command outcomes and output")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    for name in ("PYTHONOPTIMIZE", "RAPTOR_EXPERIMENTAL_FOLDS"):
        os.environ.pop(name, None)
    with tempfile.TemporaryDirectory(prefix="raptor-audit-") as tmp:
        os.environ["RAPTOR_CACHE"] = tmp
        small, large = [], []
        for command in commands(args.all):
            (large if any(Path(c).stem in SERIAL for c in command) else small).append(command)
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            results = list(pool.map(run, small))
        results.extend(map(run, large))
    failures = sum(r["exit"] != 0 for r in results)
    if args.log:
        with args.log.open("x") as f:
            json.dump(dict(failures=failures, results=results), f, indent=2)
            f.write("\n")
    print(f"{len(results)-failures}/{len(results)} commands passed")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
