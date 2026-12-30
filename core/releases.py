"""Publish a runnable build before optional work, then independently replay upgrades."""

import os
from pathlib import Path
import shutil
import tempfile
from time import monotonic_ns

from . import artifacts, search
from .build import baseline, compile_in, get_record, locked, receipt, verify
from .cache import Cache
from .plan import digest, dumps, need


def unchanged(paths, dest, current):
    need([digest(p.read_bytes()) for p in paths] == current["request"]["sources"],
         "source changed during optimization")
    need(not dest.is_symlink() and not receipt(dest).is_symlink()
         and dumps(get_record(dest)) == dumps(current),
         "another build changed the destination during optimization")


def install(exe, dest):
    """Swap without unlinking the live program. Restore it on a sidecar error."""
    backup = exe.parent / "previous"
    os.link(dest, backup)
    try:
        os.replace(exe, dest)
        os.replace(receipt(exe), receipt(dest))
    except BaseException:
        if receipt(exe).exists():
            os.replace(backup, dest)
        raise


def archive(folder, dest, event):
    """Expose a complete program, receipt and metadata by one directory rename."""
    final = folder / ("%04d-%s" % (event["sequence"], event["event"]))
    event["snapshot"] = str(final / "program")
    with tempfile.TemporaryDirectory(dir=folder, prefix=".stage-") as stage:
        program = Path(stage) / "program"
        shutil.copyfile(dest, program)
        program.chmod(0o700)
        shutil.copyfile(receipt(dest), receipt(program))
        need(get_record(program)["binary"] == event["sha256"], "snapshot changed")
        (program.parent / "manifest.json").write_bytes(dumps(event) + b"\n")
        os.rename(stage, final)


def progressive(paths, dest, opts, rebuild, worker, budget, no_cache, report,
                releases, every, notify):
    started = monotonic_ns()
    folder = None
    if releases is not None:
        releases = releases.absolute()
        need(releases not in (dest, receipt(dest)), "release directory conflicts with output")
        releases.mkdir(mode=0o700, parents=True, exist_ok=True)
        folder = Path(tempfile.mkdtemp(prefix="build-", dir=releases))

    # A previously selected strategy is immediately usable. Skip preparing
    # speculative C++ headers on this latency-sensitive path.
    current, status = baseline(paths, dest, opts, rebuild, worker, no_cache, report, quick=True)
    events = report["releases"] = []
    cache = Cache(enabled=not (no_cache or rebuild))
    cache.merge(report["cache"])
    report["cache"] = cache.stats
    request = dict(current["request"])
    request.pop("optimization", None)

    def announce(kind, state):
        event = dict(event=kind, sequence=len(events), artifact=str(dest),
                     sha256=current["binary"], elapsed_ns=monotonic_ns() - started,
                     cursor=state["cursor"], score=state["score"],
                     choice=current["request"].get("optimization", 0),
                     verification="reproduced" if kind == "upgrade" else status)
        if folder:
            archive(folder, dest, event)
        events.append(event)
        return event

    with locked(dest.parent):
        unchanged(paths, dest, current)
        ready = announce("ready", report["optimization"])
    if notify:
        notify(ready)

    def milestone(state):
        nonlocal current, status
        index = state["best"]
        if not index or index == current["request"].get("optimization", 0):
            return
        selection = dict(request, optimization=index)
        # Compile in isolation. The output directory remains available to
        # consumers, including verify, for the entire independent replay.
        with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
            work = Path(tmp)
            exe, candidate = compile_in(work, paths, selection, cache=cache)
            need(candidate["ir"]["abi"] == current["ir"]["abi"]
                 and candidate["ir"]["entry"] == current["ir"]["entry"],
                 "optimization changed the interface")
            proposal = search.polynomial.explore(current["source_text"][0], index)
            need(proposal and proposal[2] == state["score"]
                 and candidate["ir"]["generated"].get("optimized.rap") == digest(proposal[0].encode()),
                 "selected expression failed admission")
            receipt(exe).write_bytes(dumps(candidate) + b"\n")
            verify(exe, paths)
            artifacts.save(exe, candidate, cache)
            with locked(dest.parent):
                unchanged(paths, dest, current)
                changed = candidate["binary"] != current["binary"]
                install(exe, dest)
                current, status = candidate, "built"
                event = announce("upgrade", state) if changed else None
            if event and notify:
                notify(event)

    if budget:
        search.choose(paths, request, cache, budget, report["optimization"],
                      milestone=milestone, every=every)
        with locked(dest.parent):
            unchanged(paths, dest, current)
    report["build_elapsed_ns"] = monotonic_ns() - started
    return current, status
