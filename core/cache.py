"""Private, disposable compiler results. Checksums detect damage, not a dishonest owner."""

import fcntl
import hashlib
import json
import os
import re
import secrets
import stat
from contextlib import ExitStack, contextmanager

from . import headers

LAYERS = ("source", "types", "safety", "math", "algorithm", "machine", "performance", "executable")
SCHEMA = 1
MAX_BYTES = 128 * 1024 * 1024
BAD_ENTRY = (OSError, ValueError, TypeError, OverflowError, RecursionError)


def _encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _key(layer, key):
    return _digest(_encode([SCHEMA, layer, key]))


def _check(info, *, file=False):
    if info.st_uid != os.getuid() or info.st_mode & 0o022:
        raise PermissionError("untrusted cache permissions")
    if file and (not stat.S_ISREG(info.st_mode) or info.st_nlink != 1):
        raise PermissionError("expected a private regular file")


@contextmanager
def _directory(root, layer, create=False):
    """Pin the directory while reading or replacing an entry. Never follow symlinks."""
    if layer not in LAYERS:
        raise ValueError("unknown cache layer")
    path = root / layer
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open(path.anchor, flags)
    try:
        for i, part in enumerate(path.parts[1:], start=1):
            try:
                child = os.open(part, flags, dir_fd=fd)
            except FileNotFoundError:
                if not create:
                    raise
                try:
                    os.mkdir(part, 0o700, dir_fd=fd)
                except FileExistsError:  # A concurrent writer just created it.
                    pass
                child = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = child
            if i >= len(path.parts) - 3:  # RAPTOR_CACHE, version and layer
                _check(os.fstat(fd))
        yield fd
    finally:
        os.close(fd)


def _read(directory, layer, name):
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    with os.fdopen(os.open(name, flags, dir_fd=directory), "rb") as stream:
        info = os.fstat(stream.fileno())
        _check(info, file=True)
        if not 0 < info.st_size <= MAX_BYTES:
            raise ValueError("invalid cache entry size")
        raw = stream.read(info.st_size + 1)
        if len(raw) != info.st_size:
            raise ValueError("incomplete cache entry")
    key = name.split(".")[0]
    if name.endswith(".bin"):
        # Node owns deserialization. Verify its envelope without invoking the frontend.
        header, newline, body = raw.partition(b"\n")
        expected = f"raptor-layers-v{SCHEMA} {layer} {key} {_digest(body)}"
        if not newline or not body or header != expected.encode():
            raise ValueError("invalid frontend entry")
        return
    item = json.loads(raw.decode("utf-8"))
    if (not isinstance(item, dict) or type(item.get("schema")) is not int
            or item["schema"] != SCHEMA or item.get("layer") != layer or item.get("key") != key
            or item.get("payload") is None
            or item.get("checksum") != _digest(_encode([SCHEMA, layer, key, item["payload"]]))):
        raise ValueError("invalid cache entry")
    return item["payload"]


def _replace(directory, name, data):
    try:
        _check(os.stat(name, dir_fd=directory, follow_symlinks=False), file=True)
    except FileNotFoundError:
        pass
    tmp = "." + secrets.token_hex(16)
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600, dir_fd=directory)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
        os.replace(tmp, name, src_dir_fd=directory, dst_dir_fd=directory)
    except BaseException:
        os.unlink(tmp, dir_fd=directory)
        raise


class Cache:
    """One invocation's counters. A missing or unreadable store never blocks a build."""

    def __init__(self, enabled=True):
        self.root = headers.folder() / f"layers-v{SCHEMA}"
        self.enabled = bool(enabled)
        self.stats = {layer: dict(hits=0, misses=0) for layer in LAYERS}

    def merge(self, stats):
        if self.enabled and isinstance(stats, dict):
            for layer, counters in self.stats.items():
                row = stats.get(layer)
                if isinstance(row, dict):
                    for name in counters:
                        n = row.get(name)
                        if type(n) is int and n >= 0:
                            counters[name] += n

    def get(self, layer, key):
        if not self.enabled or layer not in LAYERS:
            return None
        try:
            with _directory(self.root, layer) as directory:
                value = _read(directory, layer, _key(layer, key) + ".json")
        except BAD_ENTRY:
            self.stats[layer]["misses"] += 1
            return None
        self.stats[layer]["hits"] += 1
        return value

    def put(self, layer, key, payload):
        if not self.enabled or layer not in LAYERS or payload is None:
            return False
        try:
            identity = _key(layer, key)
            checksum = _digest(_encode([SCHEMA, layer, identity, payload]))
            data = _encode(dict(schema=SCHEMA, layer=layer, key=identity,
                                checksum=checksum, payload=payload))
            if len(data) > MAX_BYTES:
                return False
            with _directory(self.root, layer, create=True) as directory:
                _replace(directory, identity + ".json", data)
            return True
        except BAD_ENTRY:
            return False

    @contextmanager
    def lock(self, layer, key):
        """Serialize an update. Keep lock files across clean to avoid split locks."""
        with ExitStack() as stack:
            locked = False
            if self.enabled:
                try:
                    directory = stack.enter_context(_directory(self.root, layer, create=True))
                    flags = os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK
                    name = _key(layer, key) + ".lock"
                    fd = os.open(name, flags, 0o600, dir_fd=directory)
                    stack.callback(os.close, fd)
                    _check(os.fstat(fd), file=True)
                    fcntl.flock(fd, fcntl.LOCK_EX)
                    locked = True
                except BAD_ENTRY:
                    pass
            yield locked


def inspect_cache(action):
    """Report pre-clean totals. Ignore unrelated files, locks and other versions."""
    if action not in ("stats", "verify", "clean"):
        raise ValueError("unknown cache action")
    root = headers.folder() / f"layers-v{SCHEMA}"
    layers = {}
    for layer in LAYERS:
        row = layers[layer] = dict(entries=0, bytes=0, invalid=0, removed=0)
        try:
            with _directory(root, layer) as directory:
                for name in os.listdir(directory):
                    if not re.fullmatch(r"[0-9a-f]{64}\.(json|bin)", name):
                        continue
                    if name.endswith(".bin") and layer not in LAYERS[:3]:
                        continue
                    try:
                        info = os.stat(name, dir_fd=directory, follow_symlinks=False)
                        _check(info, file=True)
                        row["entries"] += 1
                        row["bytes"] += info.st_size
                        if action == "verify":
                            _read(directory, layer, name)
                        elif action == "clean":
                            os.unlink(name, dir_fd=directory)
                            row["removed"] += 1
                    except FileNotFoundError:
                        pass
                    except BAD_ENTRY:
                        row["invalid"] += 1
        except FileNotFoundError:
            pass
        except BAD_ENTRY:
            row["invalid"] += 1
    totals = {k: sum(row[k] for row in layers.values())
              for k in ("entries", "bytes", "invalid", "removed")}
    return dict(action=action, root=str(root), layers=layers, ok=totals["invalid"] == 0, **totals)
