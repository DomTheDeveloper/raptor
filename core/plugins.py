"""Explicit selection for one compiler invocation, shared by its Node workers."""

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "plugins"
selected = ()


def select(names):
    global selected
    if len(set(names)) != len(names):
        raise ValueError("repeated compiler plugin")
    for name in names:
        if not re.fullmatch(r"[a-z][a-z0-9_-]*", name):
            raise ValueError("expected a compiler plugin name, not a path")
        entry = ROOT / name / "index.js"
        if not entry.is_file() or entry.resolve() != entry:
            raise ValueError(f"unknown compiler plugin {name}")
    selected = tuple(names)


def flags():
    return [item for name in selected for item in ("--plugin", name)]


def fingerprint():
    """Bind caches to the selected packages and their order, never to source directives."""
    if not selected:
        return b""
    files = {}
    for name in selected:
        for path in sorted((ROOT / name).rglob("*")):
            if path.is_symlink():
                raise ValueError(f"unexpected symlink in compiler plugin {name}")
            if path.is_file():
                files[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
    return hashlib.sha256(json.dumps([selected, files], sort_keys=True).encode()).digest()
