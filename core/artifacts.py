"""Content-addressed plan and executable reuse for trusted local builds."""

import base64
from pathlib import Path

from .plan import digest, dumps, plan


def pack(data):
    return base64.b64encode(data).decode("ascii")


def unpack(text, checksum):
    data = base64.b64decode(text, validate=True)
    if digest(data) != checksum:
        raise ValueError("invalid content digest")
    return data


def planned(paths, req, cache, worker):
    choice = req.get("optimization", 0)
    key = digest(dumps(req))
    saved = cache.get("algorithm", key) if cache is not None else None
    if saved is not None:
        try:
            ir = saved["ir"]
            if (ir["schema"] == "raptor.ir.1" and ir["sources"] == req["sources"]
                    and digest(dumps(ir)) == saved["plan_hash"]
                    and set(saved["files"]) == set(ir["generated"])
                    and all(Path(n).name == n and n not in ("", ".", "..") for n in saved["files"])):
                return ir, {n: unpack(b, ir["generated"][n]) for n, b in saved["files"].items()}
        except (KeyError, TypeError, ValueError, AttributeError):
            pass
    namespace = digest(dumps([req["toolchain"], req["options"], req.get("plugins", [])]))
    ir, files = plan(paths, worker=worker, cache=cache, namespace=namespace,
                     choice=choice, **req["options"])
    if cache is not None and ir["sources"] == req["sources"]:
        cache.put("algorithm", key, dict(ir=ir, plan_hash=digest(dumps(ir)),
                                         files={n: pack(v) for n, v in files.items()}))
    return ir, files


def matches(c, req):
    return (c["schema"] == "raptor.build.1" and c["request"] == req
            and c["plan_hash"] == digest(dumps(c["ir"]))
            and c["ir"]["sources"] == req["sources"]
            and [digest(t.encode()) for t in c["source_text"]] == req["sources"])


def restore(work, req, cache):
    item = cache.get("executable", digest(dumps(req)))
    if item is not None:
        try:
            c = item["receipt"]
            if matches(c, req):
                binary = unpack(item["data"], c["binary"])
                exe = work / "program"
                exe.write_bytes(binary)
                exe.chmod(0o755)
                return exe, c
        except (KeyError, ValueError, TypeError, AttributeError):
            pass
    return None


def save(exe, c, cache):
    if cache.enabled:
        cache.put("executable", digest(dumps(c["request"])),
                  dict(receipt=c, data=pack(exe.read_bytes())))
