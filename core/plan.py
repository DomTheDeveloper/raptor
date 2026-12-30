"""Typed admission, optimization and obligation checking at the profile boundary."""

import hashlib
import json
import re
import subprocess
import warnings

from consolidation.profiles import ROOT, adapt, graph, ledger, reducer

from . import plugins, proofs, scalar
from .proofs import need


def digest(b):
    return hashlib.sha256(b).hexdigest()


def dumps(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":")).encode()


def run(args, input=None, cwd=None):
    p = subprocess.run(args, cwd=cwd, input=input, capture_output=True)
    if p.returncode:
        raise ValueError(
            (p.stderr + p.stdout).decode(errors="replace")[:1600]
            or str(args[0]) + " failed"
        )
    return p.stdout


def node(s, mode="probe"):
    return json.loads(
        run(["node", ROOT / "core/front.js", *plugins.flags()], dumps(dict(src=s, mode=mode)))
    )


class Ahead:
    """Probe the original and emit checked code in one JS process during Python admission."""

    def __init__(self, s, original, direct_cli=False, worker=None, *, cache=None,
                 namespace=None, choice=0):
        self.read = s
        self.cache = cache
        with warnings.catch_warnings():  # nobody has checked the program yet
            warnings.simplefilter("ignore")
            if choice:
                from .polynomial import explore
                proposal = explore(s, choice)
                need(proposal is not None and not original, "invalid polynomial selection")
                self.source, self.steps, _ = proposal
            elif original:
                self.source, self.steps = s, []
            else:
                self.source, self.steps = scalar.rewrite(s, cache=cache, namespace=namespace)
        request = dict(src=s, mode="direct" if direct_cli else "auto", plan=True)
        if cache is not None and cache.enabled:
            request["cache"] = dict(root=str(cache.root), namespace=namespace)
        if self.source != s:
            request["candidate"] = self.source
        if worker is not None:
            self.reply = worker.send(request)
            self.job = None
            return
        self.job = subprocess.Popen(
            ["node", ROOT / "core/front.js", *plugins.flags()],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        try:
            self.job.stdin.write(dumps(request))
            self.job.stdin.close()
        except BrokenPipeError:
            pass
        self.job.stdin = None

    def result(self, s):
        need(s == self.read, "source changed during compilation")
        if self.job is None:
            reply = self.reply
        else:
            out, err = self.job.communicate()
            need(not self.job.returncode, (err + out).decode(errors="replace")[:1600])
            reply = json.loads(out)
        if self.cache is not None:
            self.cache.merge(reply.pop("cacheStats", {}))
        return reply

    def stop(self):
        if self.job is None:
            return
        if self.job.poll() is None:
            self.job.kill()
        self.job.communicate()


def attempt(fn, s, errors, k):
    try:
        return fn(s)
    except (ValueError, SyntaxError, RecursionError) as e:
        errors[k] = str(e)[:200]
        return None


def older(s):
    """The archived graph front end spells halt def as finite def."""
    return re.sub(r"(?m)^(halt|mayhalt) +def\b", "finite def", s)


def dispatch(s, profile, ahead=None):
    good = {}
    err = {}
    for k, fn in [
        ("ledger", ledger.compile_source),
        ("reports", lambda x: reducer.translate(x.encode())),
    ]:
        a = attempt(fn, s, err, k)
        if a:
            good[k] = a

    def graph_ir(src):
        src = older(src)
        try:
            return graph.analyze(src), src
        except ValueError:
            narrowed = adapt(src)
            return graph.analyze(narrowed), narrowed

    a = attempt(graph_ir, s, err, "graph")
    if a:
        good["graph"] = a

    p = ahead.result(s) if ahead else node(s)
    g = p["g"]
    if any(line.strip().startswith("# ensure result ==") for line in s.splitlines()):
        need(p["bytes"], "unproved byte reduction directive")
    if g["ok"] or p["bytes"]:
        good["general"] = p
    else:
        line = f" at line {g['line']}." if g.get("line") else ""
        err["general"] = str(g.get("code", "")) + line + " " + str(g.get("message", ""))
    if p["i"]:
        good["image"] = p
    else:
        err["image"] = p["imageError"]

    if profile == "auto":
        if set(good) == {"ledger", "reports"}:
            profile = "ledger"
        elif len(good) == 1:
            profile = next(iter(good))
        elif good:
            raise ValueError("select --profile from " + ", ".join(good))
        else:
            # When nothing matches, lead with the ordinary language diagnostic.
            # Explicit --profile still gives the requested frontend's error.
            raise ValueError(err["general"].strip() or "no profile accepted this source")
    need(profile in good, profile + " rejected input. " + str(err.get(profile)))
    return profile, good[profile], sorted(good)


def plan(paths, profile="auto", incremental=False, original=False, direct_cli=False, *,
         worker=None, cache=None, namespace=None, choice=0):
    if plugins.selected:
        need(len(paths) == 1 and not incremental and profile in ("auto", "general"),
             "compiler plugins require one general Raptor source")
        profile = "general"
    ahead = None
    if len(paths) == 1 and not incremental and profile in ("auto", "general"):
        s = paths[0].read_bytes()
        if 0 < len(s) <= 262144:
            ahead = Ahead(s.decode(), original, direct_cli, worker, cache=cache,
                          namespace=namespace, choice=choice)
    try:
        ir, files = planned(paths, profile, incremental, original, ahead)
        if direct_cli:
            need(
                ir["abi"] == "integer" and ir["detail"].get("runtime") == "linux-x86_64-direct",
                "--direct-cli requires a standalone text or bounded-integer program on Linux x86-64",
            )
        return ir, files
    finally:
        if ahead:
            ahead.stop()


def planned(paths, profile, incremental, original, ahead):
    need(1 <= len(paths) <= 32, "supply one to 32 source files")
    raw = [p.read_bytes() for p in paths]
    for path, data in zip(paths, raw):
        need(data, f"{path} is empty. Write at least one function.")
        need(len(data) <= 262144, f"{path} exceeds the 256 KiB source limit")
    src = [s.decode() for s in raw]
    s = src[0]
    if len(src) > 1 or incremental:
        need(
            profile in ("auto", "reports"),
            "only report bundles accept multiple sources or updates",
        )
        profile = "reports"
    k, obj, matches = dispatch(s, profile, ahead)
    checks = []
    files = {}
    flags = []
    meta = {}
    entry = None
    if k == "general":
        g = obj["g"]
        if obj["bytes"]:
            b = obj["bytes"]
            checks.append(b["report"])
            if b.get("cli"):
                abi = "integer"
                entry = b["report"]["function"]
                files["scan.s"] = b["cli"]["code"].encode()
                files["driver.cpp"] = (ROOT/"certified/src/linux_cli.h").read_bytes() + b"""
extern "C" uint64_t raptor_scan(const uint8_t *, size_t);
extern "C" __attribute__((used)) int raptor_main(long argc, char **argv) {
    if (argc != 2) return error("ArityError");
    const size_t n = byte_length(argv[1]);
    if (n > UINT32_MAX) return error("HostLimitError");
    return decimal_line(raptor_scan(reinterpret_cast<const uint8_t *>(argv[1]), n), false);
}
"""
                meta = dict(runtime="linux-x86_64-direct", scan=b["cli"]["kind"],
                            arithmetic="checked standalone", machine_fast_path=True,
                            parameters=["text"])
            else:
                files["kernel.c"] = b["code"].encode()
                abi = "bytes"
                entry = "raptor_bytes"
        else:
            alt, steps = (ahead.source, ahead.steps) if obj["rewritten"] else (s, [])
            checks.append(dict(rule="source admission", frontend=g))
            checks.extend(steps)
            entry = g["name"]
            out = obj["native"]
            files["optimized.rap"] = alt.encode()
            if out["ok"]:
                abi = "integer"
                cpp = out["code"]
                if not original:
                    from .projection import lower

                    cpp, proof = lower(alt, cpp)
                    if proof:
                        checks.append(proof)
                    if out["fast"] and not out.get("standalone"):
                        from .machine import fuse_checked
                        cpp, phase_check = fuse_checked(alt, cpp)
                        if phase_check:
                            checks.append(phase_check)
                files["main.cpp"] = cpp.encode()
                if out.get("parallel"):
                    flags += ["-fopenmp"]
                meta = dict(
                    parameters=obj["parameters"],
                    machine_fast_path=out["fast"],
                    arithmetic="checked standalone" if out.get("standalone") else "exact GMP fallback",
                    return_type=g.get("type"),
                )
                if out.get("symbolic"):
                    meta["symbolic"] = out["symbolic"]
                    rule = {"orbit-fold": "finite transition enumeration and shared cycle prefix tables",
                            "cycle-jump": "exact repetition of live deterministic state"}.get(
                                out["symbolic"].get("kind"), "exact symbolic finite differences over live inputs")
                    checks.append(dict(rule=rule, **out["symbolic"]))
                if out.get("frozen"):
                    meta["precomputed"] = out["frozen"]
                    rule = {
                        "stdout-table": "exhaustive exact VM evaluation on recorded domains",
                        "constant-calls": "exact VM evaluation of constant helper calls",
                    }.get(out["frozen"].get("kind"), "closed exact VM evaluation")
                    checks.append(dict(rule=rule, **out["frozen"]))
                if out.get("linuxCLI"):
                    meta["runtime"] = "linux-x86_64-direct"
                if out.get("service"):
                    meta["mode"] = g["mode"]
            else:
                abi = "vm"
                meta = dict(
                    mode=g["mode"],
                    native_refusal=out.get("message"),
                    fallible=g.get("fallible"),
                )
    elif k == "ledger":
        entry = obj["entry"]
        abi = "ledger"
        checks.append(obj)
        meta = dict(layout="compact", audit="native stack and resource receipt")
    elif k == "image":
        c = obj["i"]
        checks.append(proofs.image(c))
        abi = "image"
        entry = "raptor_image"
        files["kernel.c"] = obj["imageCode"].encode()
        meta = c
    elif k == "graph":
        ir, normalized = obj
        checks.append(proofs.graph(ir, s != normalized))
        from .grid.emit import emit

        files = {
            "normalized.rap": normalized.encode(),
            "kernel.c": emit(normalized).encode(),
        }
        abi = "graph"
        entry = "raptor_grid_checked"
        meta = dict(shape=checks[0]["shapes"], source=ir["name"])
    elif k == "reports":
        entries = [obj] if len(paths) == 1 else reducer.prepare(paths, bundle=True)
        views = []
        for i, (name, one) in enumerate(entries[: len(paths)]):
            need(one["source.rap"] == raw[i], "source changed during planning")
            p = json.loads(one["plan.json"])
            if p["kind"] == "series":
                need(len(paths) == 1, "series functions compile separately")
                checks.append(proofs.series(src[i], p))
            else:
                v = reducer.rows.program(src[i])
                views.append(v)
                checks.append(proofs.row_equation(src[i], v)[1])
            if len(paths) > 1:
                files["member%d.lean" % i] = one["Proof.lean"]
        entry, payload = entries[-1]
        meta = json.loads(payload["plan.json"])
        if len(paths) > 1:
            checks.append(proofs.bundle(views, meta))
        if incremental:
            from .updates.emit import generate

            files.update(generate(paths))
            meta = json.loads(files["plan.json"])
            need(
                sorted(meta["source_sha256"]) == sorted(map(digest, raw)),
                "update inputs changed",
            )
            checks.append(
                dict(
                    rule="incremental domain and reconstruction",
                    bounds=meta["output_bounds"],
                    basis=meta["basis"],
                )
            )
            entry = "nano_one"
            abi = "updates"
        else:
            if not original and meta["kind"] != "series":
                from .retail.opt import optimize

                payload = optimize(payload)
            files.update(payload)
            meta = json.loads(files["plan.json"])
            if "fast_scan" in meta:
                from .retail.opt import verify_scan

                checks.append(verify_scan(meta))
            abi = meta["kind"]
            for name, h in meta.get("generated_sha256", {}).items():
                need(digest(files[name]) == h, "unbound lowered program " + name)
    need(entry and checks, "empty plan")
    ir = dict(
        schema="raptor.ir.1",
        profile=k,
        admitted=matches,
        abi=abi,
        entry=entry,
        sources=[digest(x) for x in raw],
        obligations=checks,
        detail=meta,
        flags=flags,
        generated={n: digest(b) for n, b in files.items()},
    )
    return ir, files
