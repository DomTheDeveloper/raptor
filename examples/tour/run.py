"""List the examples or check their expected outputs with the public Raptor CLI."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shlex
import subprocess
import sys


TOUR = Path(__file__).resolve().parent
ROOT = TOUR.parents[1]


def catalog():
    """Keep every program visible in the tour and covered by at least one case."""
    found = {}
    sections = ("basics", "collections", "pixels", "shortcuts")
    for section in sections:
        folder = TOUR / section
        for name, info in json.loads((folder / "cases.json").read_text()).items():
            path = folder / (name + ".rap")
            if name in found or not info["cases"] or not path.is_file():
                sys.exit(f"Duplicate, missing or untested example {name}")
            found[name] = (path, info)
    unlisted = set(TOUR.rglob("*.rap")) - {path for path, _ in found.values()}
    if unlisted:
        sys.exit(f"Missing cases for {sorted(unlisted)}")
    return found


def check(item):
    path, info = item
    for args, answer in info["cases"]:
        inputs = json.dumps(args, separators=(",", ":"))
        cmd = ["./raptor", "run", str(path.relative_to(ROOT)), "--args", inputs]
        try:
            run = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=90)
        except subprocess.TimeoutExpired:
            sys.exit(f"Timed out after 90 seconds running {shlex.join(cmd)}")
        if run.returncode or run.stdout.strip() != str(answer):
            sys.exit(f"{shlex.join(cmd)}\nExpected {answer}, got {run.stdout.strip()!r} "
                     f"(exit {run.returncode})\n{run.stderr}")
    return path.stem, len(info["cases"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", nargs="?", help="one example or section, omit for a list")
    parser.add_argument("--all", action="store_true", help="run every example")
    args = parser.parse_args()
    programs = catalog()
    if args.all and args.name:
        parser.error("choose one name or --all")
    if not args.all and not args.name:
        for name, (path, info) in programs.items():
            print(f"{path.parent.name:12} {name:20} {info['title']}")
        return
    selected = [v for k, v in programs.items()
                if args.all or args.name in (k, v[0].parent.name)]
    if not selected:
        parser.error(f"unknown name {args.name!r}, run without arguments to list examples")
    count = 0
    with ThreadPoolExecutor(max_workers=2) as workers:
        for name, cases in workers.map(check, selected):
            print(f"PASS {name} ({cases})", flush=True)
            count += cases
    suffix = "" if len(selected) == 1 else "s"
    print(f"Passed {count} cases across {len(selected)} program{suffix}.")


if __name__ == "__main__":
    main()
