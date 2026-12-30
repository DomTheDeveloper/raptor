"""Command line for the shared verifier and its native targets."""

import argparse
import ctypes as C
import hashlib
import json
import math
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from consolidation.profiles import PROFILES

from . import plugins, search
from .cache import inspect_cache
from .build import build, verify
from .headers import recall, remember
from .plan import ROOT, need, node, plan


def out(x):
    print(json.dumps(x, indent=2))


def progress(event):
    print(json.dumps(event), file=sys.stderr, flush=True)


def graph(lib, args):
    class Row(C.Structure):
        _fields_ = [("edges", C.c_uint8 * 4), ("degree", C.c_uint)]

    class Graph(C.Structure):
        _fields_ = [("rows", Row * 128), ("size", C.c_uint)]

    need(
        isinstance(args, list) and len(args) == 4,
        "expected [adjacency,start,goal,width]",
    )
    edges, s, t, width = args
    need(
        isinstance(edges, list)
        and len(edges) <= 128
        and all(type(x) == int and 0 <= x < 128 for x in (s, t, width)),
        "bad graph arguments",
    )
    g = Graph()
    g.size = len(edges)
    for i, a in enumerate(edges):
        need(
            isinstance(a, list)
            and len(a) <= 4
            and all(type(x) == int and 0 <= x < g.size for x in a),
            "invalid neighbor",
        )
        g.rows[i].degree = len(a)
        g.rows[i].edges[:] = a + [i] * (4 - len(a))
    f = lib.raptor_grid_checked
    f.restype = C.c_uint
    buf = (C.c_uint8 * 128)()
    n = f(C.byref(g), s, t, buf, (C.c_uint8 * 128)(), width)
    need(n <= 128, "grid does not satisfy the checked graph ABI")
    print(json.dumps(list(buf[128 - n :])))


class LongDecimal(str):
    """An integer JSON token too large for Python's decimal conversion limit."""


def argument_array(text):
    """Check the CLI shape before a potentially expensive build or replay."""
    try:
        args = json.loads(text, parse_int=lambda s: int(s) if len(s) <= 640 else LongDecimal(s))
    except json.JSONDecodeError as e:
        raise ValueError(f"--args expects a JSON array. {e.msg} at line {e.lineno}, column {e.colno}") from e
    except (ValueError, RecursionError) as e:
        raise ValueError(f"--args could not be decoded: {e}") from e
    need(isinstance(args, list), "--args expects a JSON array, for example '[257]'")
    return args


def native_arguments(types, args):
    """Convert checked JSON arguments without conflating text, lists and numbers."""
    need(len(args) == len(types), f"ArityError: expected {len(types)} arguments, got {len(args)}")

    def decimal(value):
        if type(value) in (int, LongDecimal):
            return str(value)
        need(type(value) is str, "InvalidError: expected an exact integer")
        need(re.fullmatch(r"[+-]?[0-9]+", value),
             "NumberFormatError: expected a decimal integer")
        return value

    def byte(value):
        digits = decimal(value)
        magnitude = digits.lstrip("+-").lstrip("0") or "0"
        need(len(magnitude) <= 3 and int(magnitude) <= 255 and
             (not digits.startswith("-") or magnitude == "0"), "InvalidError: expected a byte in 0..255")
        return int(magnitude)

    call = []
    for kind, value in zip(types, args):
        if kind.startswith("text"):
            need(type(value) in (str, list), "TypeMismatchError: expected text or a byte array")
            # Match the VM's TextEncoder on unpaired JSON surrogate escapes.
            data = (re.sub(r"[\ud800-\udfff]", "\ufffd", value).encode("utf-8")
                    if type(value) is str else bytes(map(byte, value)))
            call.append(data)
        elif kind.startswith("int["):
            need(type(value) is list, "TypeMismatchError: expected a list of integers")
            call.append("[" + ",".join(map(decimal, value)) + "]")
        else:
            call.append(decimal(value))
    return call


def execute(dest, record, a):
    ir = record["ir"]
    args = a.values
    abi = ir["abi"]
    dest = dest.resolve()
    if abi in ("ledger", "rows", "bundle"):
        need(a.input and not args, "provide --input pairs.csv")
        call = [str(a.input)]
    elif abi == "integer":
        call = native_arguments(ir["detail"]["parameters"], args)
        if any(isinstance(value, bytes) and b"\0" in value for value in call):
            # POSIX argv cannot carry embedded NULs. The reference VM receives
            # the original JSON and the same checked source from the receipt.
            with tempfile.TemporaryDirectory() as tmp:
                source = Path(tmp) / "program.rap"
                source.write_bytes(record["source_text"][0].encode())
                raise SystemExit(subprocess.call([
                    "node", ROOT / "certified/src/raptor", *plugins.flags(),
                    "run", source, a.args, str(a.fuel), "--native-output",
                ]))
        if ir["detail"].get("mode") in ("mayhalt", "nohalt", "somehalt", "splithalt"):
            call.append(str(a.fuel))
    elif abi == "series":

        def arg(v):
            if type(v) == str:
                return v
            if type(v) == int or (
                isinstance(v, list) and all(type(i) == int for i in v)
            ):
                return json.dumps(v, separators=(",", ":"))
            raise ValueError("expected integer, string or list of integers")

        call = [arg(x) for x in args]
    elif abi == "vm":
        call = [a.args, str(a.fuel)]
    elif abi == "graph":
        return graph(C.CDLL(str(dest)), args)
    elif abi in ("image", "bytes"):
        need(a.input and not args, "provide --input RAW")
        x = Path(a.input).read_bytes()
        lib = C.CDLL(str(dest))
        if abi == "bytes":
            val = C.c_uint64()
            lib.raptor_bytes.restype = C.c_bool
            need(
                lib.raptor_bytes(x, C.c_size_t(len(x)), C.byref(val)) == 1,
                "byte reduction refused input",
            )
            print(val.value)
            return
        need(a.output and not a.output.exists(), "provide a new --output gray.raw")
        n = math.prod(ir["detail"]["output"])
        y = C.create_string_buffer(n)
        need(
            lib.raptor_image(x, C.c_size_t(len(x)), y, C.c_size_t(n)) == 1,
            "input size mismatch",
        )
        with a.output.open("xb") as f:
            f.write(y.raw)
        return
    else:
        raise ValueError(
            "stateful library. Call nano_one/nano_many via core/updates/abi.h"
        )
    raise SystemExit(subprocess.call([dest, *call]))


class Limits:
    """The proved time and memory, worked out beside the build. A proof that takes more than
    ten seconds after the build has finished is left out. A finished one is kept for the next
    build of the same program with the same compiler."""

    def __init__(self, files, enabled=True):
        self.enabled = enabled
        self.job, self.known = None, None
        if len(files) == 1:
            ask = json.dumps(dict(src=files[0].read_text(), mode="proved"))
            code = [ROOT / "core/front.js", *sorted((ROOT / "certified/src").glob("*.rap")), *sorted((ROOT / "certified/src").glob("*.js"))]
            text = ask.encode() + b"".join(p.read_bytes() for p in code) + plugins.fingerprint()
            self.key = hashlib.sha256(text).hexdigest()
            self.known = recall(self.key) if enabled else None
            if self.known is not None:
                return
            self.job = subprocess.Popen(
                ["node", ROOT / "core/front.js", *plugins.flags()],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
            )
            try:
                self.job.stdin.write(ask)
                self.job.stdin.close()
            except BrokenPipeError:
                pass
            self.job.stdin = None

    def stop(self):
        if self.job and self.job.poll() is None:
            self.job.kill()
            self.job.communicate()

    def show(self, abi):
        if abi not in ("integer", "vm"):
            return {}
        if self.known is not None:
            return dict(proved=self.known)
        if not self.job:
            return {}
        try:
            text = self.job.communicate(timeout=10)[0]
            if self.job.returncode:
                return {}
            lines = json.loads(text)
            if self.enabled:
                remember(self.key, lines)
            return dict(proved=lines)
        except (subprocess.TimeoutExpired, ValueError):
            return dict(proved="Not finished in time. raptor cost takes the time it needs.")


def print_rewrite(file):
    from .scalar import rewrite

    source = sys.stdin.read() if file == "-" else Path(file).read_text()
    checked = node(source, "scalar")["g"]
    need(checked["ok"], checked.get("message") or checked.get("code"))
    candidate, steps = rewrite(source)
    if steps and not node(candidate, "scalar")["g"]["ok"]:
        candidate = source
    print(candidate, end="")


def main():
    cli = argparse.ArgumentParser(
        prog="raptor",
        description="Check, compile and run Raptor programs.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""Try it from the repository root
  ./raptor check examples/range-sums.rap
  ./raptor run examples/range-sums.rap
  ./raptor run examples/channel.rap --args '[257]'
  ./raptor build examples/channel.rap -o build/low
  ./raptor verify build/low --source examples/channel.rap

Run ./raptor COMMAND --help for command options.""",
    )
    cli.add_argument("--version", action="version", version="Raptor 0.2")
    cli.add_argument("--plugin", action="append", default=[], metavar="NAME",
                     help="enable a trusted local compiler plugin for this invocation (repeatable)")
    sub = cli.add_subparsers(title="commands", dest="cmd", metavar="COMMAND", required=True)
    for name, summary in (
        ("check", "check source and report the entry point and obligations"),
        ("run", "build a temporary program and run it"),
        ("build", "compile a program and save its build receipt"),
        ("verify", "rebuild an artifact and compare its receipt"),
        ("exec", "verify a local artifact and run it"),
        ("plan", "show the compilation plan as JSON"),
        ("emit", "write generated sources and the plan to a new directory"),
    ):
        p = sub.add_parser(name, help=summary, description=summary)
        if name in ("exec", "verify"):
            p.add_argument("artifact", type=Path, help="artifact with an adjacent .cert.json receipt")
            if name == "verify":
                p.add_argument(
                    "--quick",
                    action="store_true",
                    help="local hashes only, skip the clean rebuild",
                )
                p.add_argument("--source", type=Path, action="append", help="match the original source (repeatable)")
        else:
            p.add_argument("files", type=Path, nargs="+", metavar="FILE", help="Raptor source file or report bundle")
            p.add_argument("--profile", choices=["auto", *PROFILES], default="auto",
                           help="select a source profile (default: auto)")
            p.add_argument("--incremental", action="store_true", help="compile an incremental report bundle")
            p.add_argument(
                "--original",
                action="store_true",
                help="disable scalar rewrites and fast CSV scanning",
            )
        if name == "build":
            p.add_argument("--releases", type=Path, metavar="DIR",
                           help="save complete, versioned local snapshots in DIR")
            p.add_argument("--release-every", type=int, default=256, metavar="N",
                           help="consider upgrades every N search candidates and at completion")
            p.add_argument("--progress", action="store_true",
                           help="stream JSON ready and upgrade events to stderr")
            p.add_argument("--optimize-budget", type=search.duration, default=0, metavar="TIME",
                           help="additional optional search time, e.g. 10ms, 2s, 1m or 1h")
            p.add_argument("--no-cache", action="store_true",
                           help="bypass persistent build results and optimization history")
            p.add_argument("--rebuild", action="store_true", help="force a fresh build")
            p.add_argument("--watch", action="store_true",
                           help="build once and on each stdin line, reporting JSON receipts")
            p.add_argument(
                "--direct-cli", action="store_true",
                help="require Linux x86-64 direct startup for text or bounded integers",
            )
            p.add_argument("-o", "--out", type=Path, help="artifact path (default: first input stem)")
        if name == "emit":
            p.add_argument("-o", "--out", type=Path, required=True, help="new output directory")
        if name in ("exec", "run"):
            p.add_argument("--args", default="[]", metavar="JSON",
                           help="JSON array of arguments, e.g. '[257]' or '[[2,4],1]' (default: [])")
            p.add_argument("--fuel", default=1000000, type=int, help="step limit for supported programs")
            p.add_argument("--input", type=Path, help="CSV or raw input file")
            p.add_argument("--output", type=Path, help="new raw image file")
    rewrite = sub.add_parser("rewrite", help="print checked arithmetic simplifications")
    rewrite.add_argument("file", metavar="FILE", help="Raptor source file, or - for standard input")
    test = sub.add_parser("test", help="run CLI and language checks in isolation")
    test.add_argument("--full", action="store_true",
                      help="include cache, plugin and native integration tests")
    cost = sub.add_parser("cost", help="inspect source time and space bounds")
    cost.add_argument("source", type=Path)
    cost.add_argument("--json", action="store_true", help="print machine-readable bounds")
    bench = sub.add_parser("bench", help="compare original and optimized arithmetic")
    bench.add_argument("--out", type=Path, metavar="CSV", help="save raw timings in a new CSV file")
    bench.add_argument("--cpu", type=int, help="logical CPU for this run")
    lint = sub.add_parser("lint", help="preview checked exact arithmetic simplifications")
    lint.add_argument("file", type=Path)
    lint.add_argument("--json", action="store_true", help="machine-readable diagnostics and diff")
    lint.add_argument("--optimize-budget", type=search.duration, default=0, metavar="TIME",
                      help="search for cheaper polynomial expressions before suggesting edits")
    edits = lint.add_mutually_exclusive_group()
    edits.add_argument("--check", action="store_true", help="exit 1 when a suggestion is available")
    edits.add_argument("--fix", action="store_true", help="save a backup and apply checked suggestions")
    cache = sub.add_parser("cache", help="inspect or clear the eight local compiler caches")
    cache.add_argument("action", choices=["stats", "verify", "clean"])
    layout = sub.add_parser("layout", help="show the checked bit layout of finite objects")
    layout.add_argument("source", type=Path)
    layout.add_argument("record", nargs="?")
    cert = sub.add_parser("certify", help="check the pure terminating scalar subset and find input witnesses")
    cert.add_argument("source", type=Path)
    cpu = sub.add_parser("cpu", help="inspect native target and optional vector measurements")
    cpu.add_argument("--calibrate", action="store_true", help="compare two checked SIMD widths on this CPU")
    for name in ("map", "effects", "show"):
        inspect = sub.add_parser(name, help="show inferred VM services, callers and storage")
        inspect.add_argument("source", type=Path)
        inspect.add_argument("function", nargs="?")
    suite = sub.add_parser("suite", help="run project tests, properties and finite models")
    suite.add_argument("manifest", type=Path)
    suite.add_argument("--jobs", type=int, default=1)
    suite.add_argument("--timeout", type=int, default=30000, help="milliseconds per test")
    suite.add_argument("--only")
    suite.add_argument("--cache", type=Path)
    library = sub.add_parser("library", help="build checked text reductions for native or WebAssembly")
    library.add_argument("files", nargs="+", type=Path)
    library.add_argument("--target", choices=["native", "wasm"], default="native")
    library.add_argument("--watch", action="store_true", help="rebuild on each input line until EOF")
    library.add_argument("--cache", type=Path, help="trusted local object cache")
    library.add_argument("-o", "--out", type=Path, required=True)
    cols = sub.add_parser("columns", help="map checked integer functions over two uint32 columns")
    cols.add_argument("files", nargs="+", type=Path)
    cols.add_argument("-o", "--out", type=Path, required=True)
    cols.add_argument("--vector-width", type=int, choices=[128, 256, 512])
    chip = sub.add_parser("chip", help="generate an RV64 processor and specialized instruction units")
    chip.add_argument("source", type=Path)
    chip.add_argument("-o", "--out", type=Path, required=True, help="new output directory")
    circuit = sub.add_parser("circuit", help="select a pipelined or parallel dataflow circuit")
    circuit.add_argument("source", type=Path)
    circuit.add_argument("-o", "--out", type=Path, required=True)
    circuit.add_argument("--parallel", action="store_true", help="disable periodic fusion")
    sub.add_parser("target", help="inspect the native x86-64 compiler target and caches")
    machine = sub.add_parser("machine", help="lower a periodic composition to CPU assembly, binary and RTL")
    machine.add_argument("source", type=Path)
    machine.add_argument("-o", "--out", type=Path, required=True)
    machine.add_argument("--cpu", choices=["native", "x86-64"], default="native")
    isa = sub.add_parser("isa", help="discover a virtual instruction and export its implementation")
    isa.add_argument("source", type=Path)
    isa.add_argument("--rtl", type=Path, help="write a custom-0 RV64 instruction unit")
    isa.add_argument("--asm", type=Path, help="write the matching RV64 assembly wrapper")
    isa.add_argument("--spec", type=Path, help="write the finite transition graph")
    isa.add_argument("--header", type=Path, help="write a checked C++ kernel")
    isa.add_argument("--native", type=Path, help="build a shared library for orbits or byte classification")
    isa.add_argument("--sum", action="store_true", help="inspect a byte-pair reduction without native export")
    rtl = sub.add_parser("emit-rtl", help="lower checked scalar functions to synchronous Verilog")
    rtl.add_argument("source", type=Path)
    rtl.add_argument("-o", "--out", type=Path, required=True)
    debug = sub.add_parser("debug", help="trace checked source statements in the reference VM")
    debug.add_argument("source", type=Path)
    debug.add_argument("--args", default="[]")
    debug.add_argument("--limit", type=int, default=1000000)
    debug.add_argument("--step", action="store_true", help="wait for Enter, c to continue, or q to quit")
    widths = sub.add_parser("widths", help="show checked scalar and vector widths")
    widths.add_argument("source", type=Path)
    batch = sub.add_parser("emit-batch", help="export a packed C++ batch function with CPU dispatch")
    batch.add_argument("source", type=Path)
    batch.add_argument("-o", "--out", type=Path, required=True)
    growth = sub.add_parser("prove-growth", help="check range and list bounds in Lean")
    growth.add_argument("source", type=Path)
    growth.add_argument("--emit", action="store_true", help="write standalone Lean source without checking")
    sound = sub.add_parser("prove-sound", help="check a Raptor soundness proof in Lean")
    sound.add_argument("source", metavar="FILE")
    sound.add_argument("--output", metavar="NAME.lean", help="save the generated Lean source")
    sound.add_argument("--args", metavar="JSON", help="supply a JSON array of program arguments")
    compare = sub.add_parser("compare", help="check two Raptor functions or find a counterexample")
    compare.add_argument("left", metavar="LEFT.rap")
    compare.add_argument("right", metavar="RIGHT.rap")
    compare.add_argument("--output", metavar="NAME.lean", help="save a successful equivalence proof")
    if len(sys.argv) == 1:
        cli.print_help()
        return
    a = cli.parse_args()
    if a.cmd in ("run", "exec"):
        a.values = argument_array(a.args)
        need(0 <= a.fuel <= 2**53 - 1, "PolicyError: --fuel must be in 0..9007199254740991")
    plugins.select(a.plugin)
    if plugins.selected and a.cmd not in {
        "check", "plan", "emit", "build", "run", "exec", "verify", "certify",
        "prove-sound", "compare", "widths", "emit-batch",
    }:
        cli.error(f"{a.cmd} does not support compiler plugins")
    if a.cmd == "rewrite":
        return print_rewrite(a.file)
    if a.cmd == "lint":
        from .lint import lint_file
        result = lint_file(a.file, a.optimize_budget, a.fix)
        if a.json:
            out(result)
        else:
            for item in result["findings"]:
                print(f"{a.file}:{item['line']} {item['code']} {item['message']}")
            if result["diff"]:
                print(result["diff"], end="")
            if result.get("backup"):
                print("Saved original in", result["backup"])
            if not result["findings"]:
                print("No supported arithmetic simplifications found.")
        if a.check and result["findings"]:
            raise SystemExit(1)
        return
    if a.cmd == "cache":
        info = inspect_cache(a.action)
        out(info)
        return 0 if info["ok"] else sys.exit(1)
    if a.cmd == "layout":
        args = ["node", ROOT / "certified/src/layout.js", a.source]
        if a.record:
            args.append(a.record)
        raise SystemExit(subprocess.run(args).returncode)
    if a.cmd == "certify":
        raw = a.source.read_bytes()
        need(0 < len(raw) <= 262144, "invalid source size")
        report = node(raw.decode("utf-8"), "certify")
        report["source_sha256"] = hashlib.sha256(raw).hexdigest()
        out(report)
        if not report.get("ok"):
            raise SystemExit(1)
        return
    if a.cmd == "columns":
        from .columns import build_columns
        out(build_columns(a.files, a.out, a.vector_width))
        return
    if a.cmd == "cpu":
        from .build import host
        from .cpu import target, options
        info = host()
        choice = info["vector"]
        if a.calibrate:
            try:
                choice = target(info["cpu"], info["versions"]["g++"], calibrate=True)
            except (subprocess.SubprocessError, OSError) as error:
                raise ValueError("CPU measurement failed: " + str(error)) from error
        out(dict(cpu=info["cpu"][:1], compiler=info["versions"]["g++"],
                 vector=choice, flags=["-march=native", *options(choice)]))
        return
    if a.cmd == "target":
        from .machine import target
        out(target())
        return
    if a.cmd == "machine":
        from .machine import generate
        out(generate(a.source, a.out, a.cpu))
        return
    if a.cmd == "circuit":
        from .circuit import generate
        out(generate(a.source, a.out, parallel=a.parallel))
        return
    if a.cmd == "chip":
        from .chip import generate
        out(generate(a.source, a.out))
        return
    if a.cmd == "isa":
        from .isa import export
        out(export(a))
        return
    if a.cmd == "emit-rtl":
        sys.exit(subprocess.call(["node", ROOT / "certified/src/rom.js", a.source, a.out]))
    if a.cmd == "debug":
        sys.exit(subprocess.call(["node", ROOT / "certified/src/debug.js", a.source, a.args,
                                  str(a.limit), "step" if a.step else "trace"]))
    if a.cmd in ("widths", "emit-batch"):
        cmd = ["node", ROOT / "certified/src/raptor", *plugins.flags(), a.cmd, a.source]
        if a.cmd == "emit-batch":
            cmd.append(a.out)
        sys.exit(subprocess.call(cmd))
    if a.cmd in ("suite", "effects", "map", "show"):
        cmd = ["node", ROOT / "core/workspace.js", a.cmd]
        if a.cmd == "suite":
            opts = dict(jobs=a.jobs, timeout=a.timeout, only=a.only,
                        cache=str(a.cache) if a.cache else None)
            cmd += [a.manifest, json.dumps(opts)]
        else:
            cmd += [a.source, a.function or ""]
        raise SystemExit(subprocess.call(cmd))
    if a.cmd == "library":
        raise SystemExit(subprocess.call(["node", ROOT / "core/bytes/library.js",
            a.target, a.out, a.cache or "", "watch" if a.watch else "build", *a.files]))
    if a.cmd == "prove-growth":
        cmd = ["node", ROOT / "certified/src/prove-growth.js", a.source]
        if a.emit:
            cmd.append("--emit")
        raise SystemExit(subprocess.call(cmd))
    if a.cmd == "prove-sound":
        cmd = ["node", ROOT / "certified/src/soundness.js", *plugins.flags(), a.source]
        if a.output is not None:
            cmd.extend(["--output", a.output])
        if a.args is not None:
            cmd.extend(["--args", a.args])
        raise SystemExit(subprocess.call(cmd))
    if a.cmd == "compare":
        cmd = ["node", ROOT / "certified/src/compare.js", *plugins.flags(), a.left, a.right]
        if a.output is not None:
            cmd.extend(["--output", a.output])
        raise SystemExit(subprocess.call(cmd))
    if a.cmd == "test":
        flags = ["--full"] if a.full else []
        sys.exit(subprocess.call(["bash", ROOT / "check.sh", *flags], cwd=ROOT))
    if a.cmd == "cost":
        flags = ["--json"] if a.json else []
        sys.exit(subprocess.call(["node", ROOT / "certified/src/raptor", "cost", a.source, *flags]))
    if a.cmd == "bench":
        cmd = [sys.executable, ROOT / "bench/run.py"]
        if a.out is not None:
            cmd.append(f"--out={a.out}")
        if a.cpu is not None:
            cmd.append(f"--cpu={a.cpu}")
        sys.exit(subprocess.call(cmd))
    if a.cmd in ("verify", "exec"):
        c = verify(a.artifact, getattr(a, "source", None), getattr(a, "quick", False))
        if a.cmd == "exec":
            return execute(a.artifact, c, a)
        return out(
            dict(
                status="hashes only" if a.quick else "reproduced",
                profile=c["ir"]["profile"],
                binary=c["binary"],
            )
        )
    opts = dict(profile=a.profile, incremental=a.incremental, original=a.original)
    if getattr(a, "direct_cli", False):
        opts["direct_cli"] = True
    if a.cmd in ("plan", "check", "emit"):
        ir, files = plan(a.files, **opts)
        if a.cmd == "plan":
            return out(ir)
        if a.cmd == "emit":
            a.out.mkdir(parents=True, exist_ok=False)
            for n, b in files.items():
                (a.out / n).write_bytes(b)
            (a.out / "ir.json").write_text(json.dumps(ir, indent=2) + "\n")
        summary = dict(status="checked", profile=ir["profile"], entry=ir["entry"],
                       abi=ir["abi"], admitted=ir["admitted"])
        # Report the checked source interface even if a later lowering can
        # eliminate a case. Other frontends have their own error semantics.
        for obligation in ir["obligations"]:
            if obligation.get("rule") == "source admission" and "frontend" in obligation:
                checked = obligation["frontend"]
                summary.update(termination=checked["mode"], fallible=checked["fallible"],
                               errors=checked["errors"])
                break
        return out(summary)
    if a.cmd == "run":
        with tempfile.TemporaryDirectory() as d:
            dest = Path(d) / "program"
            c, status = build(a.files, dest, opts)
            return execute(dest, c, a)
    dest = a.out or Path(a.files[0].stem)
    if a.release_every <= 0:
        cli.error("--release-every requires a positive integer")
    stream = a.progress or (a.optimize_budget and sys.stderr.isatty())
    publishing = dict(releases=a.releases, every=a.release_every,
                      notify=progress if stream else None)
    if a.watch:
        from .watch import watch
        return watch(a.files, dest, opts, a.rebuild, a.optimize_budget, a.no_cache, **publishing)
    beside = Limits(a.files, not a.no_cache)
    report = {}
    try:
        c, status = build(a.files, dest, opts, a.rebuild, budget=a.optimize_budget,
                          no_cache=a.no_cache, report=report, **publishing)
        out(
            dict(
                status=status,
                artifact=str(dest),
                profile=c["ir"]["profile"],
                abi=c["ir"]["abi"],
                sha256=c["binary"],
                **report,
                **beside.show(c["ir"]["abi"]),
            )
        )
    finally:
        beside.stop()
