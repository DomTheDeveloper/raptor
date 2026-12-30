"""Single build and verification boundary for five Raptor profiles."""

import fcntl
import json
import os
import platform
import subprocess
import sys
import tempfile
from contextlib import ExitStack, contextmanager
from pathlib import Path

from . import artifacts, plugins, search
from .cache import Cache
from .headers import Headers
from .cpu import target, options as cpu_options
from .plan import ROOT, digest, dumps, need, plan, run


def receipt(dest):
    return Path(str(dest) + ".cert.json")


def compiler_hash():
    inputs = [
        ROOT / "raptor",
        ROOT / "consolidation/profiles.py",
        ROOT / "images/image.js",
        ROOT / "comparison/code/raptor",
    ]
    for directory in [
        "core",
        "certified/src",
        "comparison/code/src",
        "comparison/code/stack",
        "mazes/src",
        "reductions",
    ]:
        inputs.extend(
            p
            for p in (ROOT / directory).rglob("*")
            if p.is_file()
            and p.suffix
            in {".js", ".py", ".h", ".in", ".cpp", ".c", ".sh", ".s", ".inc", ".rap", ".lean", ""}
        )
    sources = {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in inputs}
    if plugins.selected:
        sources["compiler_plugins"] = plugins.fingerprint().hex()
    folds = os.environ.get("RAPTOR_EXPERIMENTAL_FOLDS")
    if folds:
        sources["RAPTOR_EXPERIMENTAL_FOLDS"] = digest(folds.encode())
    return digest(dumps(sources))


def host():
    # Always bind the entire compiler and all tool versions, including on
    # cache hits. Let the version probes run while we hash the sources.
    with ExitStack() as stack:
        jobs = {
            name: stack.enter_context(subprocess.Popen(
                [name, "--version"], stdout=subprocess.PIPE, stderr=subprocess.PIPE
            ))
            for name in ("node", "gcc", "g++", "ld", "as")
        }
        code = compiler_hash()
        versions = {}
        for name, job in jobs.items():
            out, err = job.communicate()
            if job.returncode or not out:
                raise ValueError(name + " --version failed: " + err.decode(errors="replace")[:1600])
            versions[name] = out.decode().splitlines()[0]
    cpu = Path("/proc/cpuinfo").read_text().split("\n\n")[0]
    profile = [x for x in cpu.splitlines() if x.startswith(("model name", "flags"))]
    environment = {k: digest(os.environ[k].encode()) for k in (
        "PATH", "CPLUS_INCLUDE_PATH", "C_INCLUDE_PATH", "CPATH", "LIBRARY_PATH",
        "COMPILER_PATH", "GCC_EXEC_PREFIX", "SOURCE_DATE_EPOCH", "NODE_OPTIONS"
    ) if k in os.environ}
    return dict(
        root=str(ROOT), environment=environment, vector=target(profile, versions["g++"]),
        code=code,
        architecture=platform.machine(),
        cpu=profile,
        versions=versions,
        python=sys.version.split()[0],
    )


COMMON = ["-O3", "-march=native", "-fno-semantic-interposition"]


def backend(work, paths, ir, files, headers=None, launcher=None, *, tuning,
            cache=None, toolchain=None):
    import base64

    abi = ir["abi"]
    direct = abi == "integer" and ir["detail"].get("runtime") == "linux-x86_64-direct"
    extra = {}
    for k, v in files.items():
        (work / k).write_bytes(v)

    def compile_object(command, *inputs):
        # The compiler supplies all file names, including the final "-o name.o".
        # Never take a path or a command from a cached entry.
        obj = work / command[-1]
        key = None
        if cache is not None and cache.enabled and toolchain is not None:
            key = dict(toolchain=toolchain, command=command,
                       inputs={name: digest(files[name]) for name in inputs})
            saved = cache.get("machine", key)
            if isinstance(saved, dict) and isinstance(saved.get("object"), str):
                try:
                    data = base64.b64decode(saved["object"], validate=True)
                except ValueError:
                    data = b""
                if data.startswith(b"\x7fELF") and digest(data) == saved.get("sha256"):
                    obj.write_bytes(data)
                    return

        kept = []
        if headers and abi == "integer" and not direct and "main.cpp" in inputs:
            kept = headers.use(files["main.cpp"], ir["flags"])
        try:
            run(command + kept, cwd=work)
        except ValueError:
            if not kept:
                raise
            run(command, cwd=work)
        if key is not None:
            data = obj.read_bytes()
            cache.put("machine", key, dict(sha256=digest(data),
                                           object=base64.b64encode(data).decode("ascii")))

    exe = work / "program"
    if "scan.s" in files and ir["detail"].get("scan"):
        from .layout import SCRIPT, compact

        # Cache the argv/decimal driver separately from the scan predicate.
        # A live session also keeps the driver in memory across edits.
        (work / "layout.ld").write_bytes(SCRIPT)
        cc = ["g++", "-std=c++17", *COMMON, "-ffreestanding", "-fno-exceptions",
              "-fno-rtti", "-fPIE", "-fno-asynchronous-unwind-tables",
              "-c", "driver.cpp", "-o", "driver.o"]
        asm = ["as", "--64", "scan.s", "-o", "scan.o"]
        link = ["ld", "-pie", "--no-dynamic-linker", "-z", "noexecstack", "-z", "text",
                "-T", "layout.ld", "driver.o", "scan.o", "-o", "program"]
        if launcher is not None and "driver" in launcher:
            (work / "driver.o").write_bytes(launcher["driver"])
        else:
            compile_object(cc, "driver.cpp")
            if launcher is not None:
                launcher["driver"] = (work / "driver.o").read_bytes()
        compile_object(asm, "scan.s")
        run(link, cwd=work)
        need(compact(exe.read_bytes()), "unexpected standalone scan layout")
        extra.update(commands=[cc, asm, link], layout="single-rx")
    elif abi == "ledger":
        run(
            [
                sys.executable,
                ROOT / "comparison/code/raptor",
                "build",
                paths[0],
                exe,
                "--layout",
                "compact",
            ]
        )
        extra["resource_receipt"] = json.loads(receipt(exe).read_bytes())
        need(
            extra["resource_receipt"]["sourceSHA256"] == ir["sources"][0],
            "source changed during link",
        )
    elif abi == "vm":
        exe.write_text(
            "#!/usr/bin/env python3\nimport os, tempfile, sys\nfrom pathlib import Path\n"
            + 'root=Path(os.environ.get("RAPTOR_HOME",'
            + repr(str(ROOT))
            + "))\n"
            + "with tempfile.TemporaryDirectory() as d:\n"
            + '    p=Path(d)/"source.rap";p.write_bytes('
            + repr(files["optimized.rap"])
            + ")\n"
            + '    import subprocess\n    sys.exit(subprocess.call(["node",root/"certified/src/raptor",'
            + ("*" + repr(plugins.flags()) + "," if plugins.selected else "")
            + '"run",p,*sys.argv[1:]]))\n'
        )
    else:
        link_flags = ["-Wl,--build-id=none"]
        if direct:
            cc = [
                "g++", "-std=c++17", *COMMON, *tuning,
                "-ffreestanding", "-fno-exceptions", "-fno-rtti", "-fPIE",
                "-fno-asynchronous-unwind-tables", "-c", "main.cpp", "-o", "main.o",
            ]
            link = [
                "g++", *link_flags, "-nostdlib", "-pie",
                "-Wl,--no-dynamic-linker,-z,text,-z,noexecstack,-z,noseparate-code",
                "main.o", "-lgcc",
            ]
        elif abi in ("graph", "image", "bytes", "updates"):
            if abi == "graph":
                f = Path("/proc/cpuinfo").read_text().split("\n\n")[0]
                need(
                    all(x in f for x in ["avx512vbmi", "avx512bw", "avx512vl"]),
                    "this graph schedule requires x86 AVX-512 VBMI/BW/VL",
                )
            if abi == "updates":
                compiler, standard, source = "g++", "-std=c++17", "kernel.cpp"
            else:
                compiler, standard, source = "gcc", "-std=c11", "kernel.c"
            cc = [compiler, standard, *COMMON, "-fPIC", "-c", source, "-o", "kernel.o"]
            link = [compiler, *link_flags, "-shared", "kernel.o"]
        else:
            cc = ["g++", "-std=c++17", *COMMON, *tuning, *ir["flags"], "-pthread",
                  "-c", "main.cpp", "-o", "main.o"]
            link = ["g++", *link_flags, *ir["flags"], "main.o", "-pthread", "-lgmpxx", "-lgmp"]
        # Some report drivers include kernel.cpp directly. Bind every generated
        # C/C++ input, independent of the source spelling and proof metadata.
        compile_object(cc, *(name for name in files if name.endswith(
            (".c", ".cpp", ".h", ".hpp", ".inc"))))
        link += ["-o", "program"]
        extra["commands"] = [cc, link]
        if direct:
            from .layout import SCRIPT, compact

            (work / "layout.ld").write_bytes(SCRIPT)
            candidate = link + ["-Wl,-T,layout.ld"]
            try:
                run(candidate, cwd=work)
                if compact(exe.read_bytes()):
                    extra.update(layout="single-rx", commands=[cc, candidate])
                    exe.chmod(0o755)
                    return exe, extra
            except ValueError:
                # Some linkers require standard dynamic sections for PIEs.
                pass
            extra["layout"] = "standard-pie"
        run(link, cwd=work)
    exe.chmod(0o755)
    return exe, extra


def get_record(dest):
    path = receipt(dest)
    invalid = f"invalid build receipt {path}. Rebuild from source with a new output path."
    try:
        c = json.loads(path.read_bytes())
    except FileNotFoundError as e:
        raise ValueError(f"missing build receipt {path}. Keep it next to the compiled artifact.") from e
    except (ValueError, RecursionError) as e:
        raise ValueError(invalid) from e
    need(isinstance(c, dict) and c.get("schema") == "raptor.build.1", invalid)
    req, ir, texts = c.get("request"), c.get("ir"), c.get("source_text")
    need(isinstance(req, dict) and isinstance(req.get("options"), dict)
         and isinstance(ir, dict) and ir.get("schema") == "raptor.ir.1"
         and isinstance(ir.get("profile"), str) and isinstance(ir.get("abi"), str)
         and isinstance(texts, list) and 1 <= len(texts) <= 32
         and all(isinstance(text, str) for text in texts), invalid)
    need(c.get("binary") == digest(dest.read_bytes()), "binary changed")
    need(c.get("plan_hash") == digest(dumps(ir)), "plan changed")
    need([digest(text.encode()) for text in texts] == req.get("sources") == ir.get("sources"),
         "receipt source changed")
    return c


def request(paths, options):
    return dict(
        options=options,
        sources=[digest(p.read_bytes()) for p in paths],
        toolchain=host(),
        **({"plugins": list(plugins.selected)} if plugins.selected else {}),
    )


def compile_in(work, paths, req, *, cache_headers=False, worker=None, cache=None):
    ir, files = artifacts.planned(paths, req, cache, worker)
    tuning = cpu_options(req["toolchain"]["vector"])
    need(ir["sources"] == req["sources"], "source changed during compilation")
    # Building a precompiled header for a standalone kernel can cost more
    # than the entire executable. Only a GMP build can consume this cache.
    headers = None
    if (
        cache_headers
        and ir["abi"] == "integer"
        and ir["detail"]["arithmetic"] == "exact GMP fallback"
        and not ir["flags"]
    ):
        tools = req["toolchain"]
        native = ["-std=c++17", *COMMON, *tuning, "-pthread"]
        key = digest(dumps([tools["cpu"], tools["versions"]["g++"], native]))
        headers = Headers(key, native)
    try:
        launcher = None
        if worker is not None and "scan.s" in files:
            key = digest(dumps([req["toolchain"], ir["generated"]["driver.cpp"]]))
            launcher = worker.drivers.setdefault(key, {})
        exe, extra = backend(work, paths, ir, files, headers, launcher, tuning=tuning,
                             cache=cache, toolchain=req["toolchain"])
        if headers:
            headers.settle(20)
    finally:
        if headers:
            headers.stop()
    r = dict(
        schema="raptor.build.1",
        request=req,
        ir=ir,
        plan_hash=digest(dumps(ir)),
        binary=digest(exe.read_bytes()),
        source_text=[p.read_bytes().decode() for p in paths],
        **extra,
    )
    need(
        [digest(t.encode()) for t in r["source_text"]] == ir["sources"],
        "source changed during compilation",
    )
    return exe, r


@contextmanager
def locked(parent):
    fd = os.open(parent, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        os.close(fd)


def build(paths, dest, opts, rebuild=False, *, worker=None, budget=0,
          no_cache=False, report=None, releases=None, every=256, notify=None):
    if report is None:
        report = {}
    if budget or releases is not None or notify:
        from .releases import progressive
        need(every > 0, "expected a positive release interval")
        return progressive(paths, dest.absolute(), opts, rebuild, worker, budget,
                           no_cache, report, releases, every, notify)
    return baseline(paths, dest, opts, rebuild, worker, no_cache, report)


def baseline(paths, dest, opts, rebuild, worker, no_cache, report, *, quick=False):
    dest = dest.absolute()
    need(
        not dest.is_symlink() and not receipt(dest).is_symlink(),
        "destination must be a regular file",
    )
    need(
        all(
            p.resolve() not in [dest.resolve(), receipt(dest).resolve()] for p in paths
        ),
        "would replace source",
    )
    dest.parent.mkdir(parents=True, exist_ok=True)
    req = request(paths, opts)
    if worker is not None:
        need(req['toolchain']['code'] == worker.code, 'compiler changed, restart --watch')
    cache = Cache(enabled=not (rebuild or no_cache))
    report.update(cache=cache.stats, optimization={})
    search.choose(paths, req, cache, 0, report["optimization"])
    with locked(dest.parent):
        need(not dest.is_symlink() and not receipt(dest).is_symlink(),
             "destination must be a regular file")
        old = None
        if dest.exists() or receipt(dest).exists():
            need(
                dest.is_file() and receipt(dest).is_file(),
                "output path already in use without unified receipt",
            )
            old = get_record(dest)
        need(req["sources"] == [digest(p.read_bytes()) for p in paths],
             "source changed during optimization")
        if cache.enabled and old and artifacts.matches(old, req):
            cache.stats["executable"]["hits"] += 1
            return old, "reused"
        with tempfile.TemporaryDirectory(dir=dest.parent) as d:
            restored = artifacts.restore(Path(d), req, cache)
            if restored:
                exe, c = restored
            else:
                # --rebuild historically keeps precompiled headers. --no-cache
                # additionally disables that independent compiler facility.
                exe, c = compile_in(Path(d), paths, req, cache_headers=not (no_cache or quick),
                                    worker=worker if cache.enabled else None, cache=cache)
                artifacts.save(exe, c, cache)
            need(req["sources"] == [digest(p.read_bytes()) for p in paths],
                 "source changed before publication")
            new = Path(d) / "receipt"
            new.write_bytes(dumps(c) + b"\n")
            os.replace(exe, dest)
            os.replace(new, receipt(dest))
            return c, "restored" if restored else "built"


def verify(dest, sources=None, quick=False):
    with locked(dest.absolute().parent):
        c = get_record(dest)
        need(c["request"].get("plugins", []) == list(plugins.selected),
             "different compiler plugins. Supply the same --plugin options used for the build.")
        with tempfile.TemporaryDirectory() as t:
            w = Path(t)
            ps = []
            for i, s in enumerate(c["source_text"]):
                p = w / f"input{i}.rap"
                p.write_bytes(s.encode())
                ps.append(p)
            if sources:
                need(
                    [p.read_bytes() for p in sources] == [p.read_bytes() for p in ps],
                    "source mismatch",
                )
            req = request(ps, c["request"]["options"])
            if "optimization" in c["request"]:
                choice = c["request"]["optimization"]
                need(type(choice) is int and choice > 0, "invalid optimization index")
                req["optimization"] = choice
            need(
                req == c["request"] and req["sources"] == c["ir"]["sources"],
                "different input, engine or toolchain. Rebuild the target.",
            )
            if not quick:
                _, other = compile_in(w, ps, req)
                need(
                    dumps(other) == dumps(c), "independent rebuild differs from receipt"
                )
    return c
