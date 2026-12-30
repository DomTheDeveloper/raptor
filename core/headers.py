"""What one build leaves for the next: the C++ headers in g++'s own form, and proved limits.

Reading the headers takes g++ longer than most programs do. The result is the same file, byte for
byte, with or without them. raptor verify builds without them, so it does not have to trust
that. The files are in RAPTOR_CACHE, or else in the user's cache folder. They are made again
when g++, its options or one of the headers changes. If anything is wrong with them, the
program is built in the ordinary way.
"""

import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

NAMES = "algorithm mutex gmpxx.h cstring memory climits cstdlib new iostream string string_view utility vector"
TEXT = "".join(f"#include <{n}>\n" for n in NAMES.split())
KEPT = 2  # one is about 50 MB
REPORTS = 500  # a few hundred bytes each


def folder():
    own = os.environ.get("RAPTOR_CACHE")
    base = Path(own) if own else Path(
        os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    ) / "raptor"
    return Path(os.path.abspath(base))


def mine(path):
    """Nobody else can write here."""
    s = path.stat()
    return s.st_uid == os.getuid() and not s.st_mode & 0o022


def state(names):
    out = []
    for n in names:
        s = os.stat(n)
        out.append([n, s.st_size, s.st_mtime_ns, s.st_ino])
    return out


def recall(key):
    """The report about a program, if this compiler has made it before. Only for reading."""
    try:
        p = folder() / "reports" / key
        if mine(p.parent.parent) and mine(p.parent) and mine(p):
            x = json.loads(p.read_bytes())
            return x if isinstance(x, list) and all(type(s) == str for s in x) else None
    except (OSError, RuntimeError, ValueError):
        pass
    return None


def remember(key, lines):
    try:
        home = folder() / "reports"
        home.mkdir(parents=True, exist_ok=True, mode=0o700)
        with tempfile.NamedTemporaryFile("w", dir=home, delete=False) as f:
            json.dump(lines, f)
        os.replace(f.name, home / key)
        old = sorted(home.iterdir(), key=lambda p: p.stat().st_mtime)
        for p in old[:-REPORTS]:
            p.unlink(missing_ok=True)
    except (OSError, RuntimeError):
        pass


class Headers:
    """Made beside the first build. Later builds find them."""

    def __init__(self, key, options):
        self.options, self.job, self.dir = options, None, None
        self.home = folder() / ("headers-" + key[:24])

    def start(self):
        """Delay preparation until a native object actually needs compilation."""
        try:
            base = self.home.parent
            if self.job or self.good():
                return
            base.mkdir(parents=True, exist_ok=True, mode=0o700)
            if not mine(base):
                return
            self.dir = Path(tempfile.mkdtemp(prefix="making-", dir=base))
            (self.dir / "pre.h").write_text(TEXT)
            self.job = subprocess.Popen(
                ["g++", *self.options, "-x", "c++-header", "pre.h", "-o", "pre.h.gch"]
                + ["-MD", "-MF", "uses"],
                cwd=self.dir,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
        except (OSError, RuntimeError):
            self.stop()

    def good(self):
        try:
            c = json.loads((self.home / "made.json").read_bytes())
            return (
                mine(self.home.parent)
                and mine(self.home)
                and c["options"] == self.options
                and (self.home / "pre.h").read_text() == TEXT
                and state([n for n, *_ in c["uses"]]) == c["uses"]
                and [(self.home / "pre.h.gch").stat().st_size] == c["size"]
            )
        except (OSError, ValueError, KeyError, TypeError):
            return False

    def settle(self, wait):
        """Put them in their place once g++ is done."""
        if not self.job:
            return
        try:
            if self.job.wait(wait) == 0:
                text = (self.dir / "uses").read_text().replace("\\\n", " ")
                uses = [n for n in text.split(":", 1)[1].split() if n != "pre.h"]
                made = dict(options=self.options, uses=state(uses))
                made["size"] = [(self.dir / "pre.h.gch").stat().st_size]
                (self.dir / "made.json").write_text(json.dumps(made))
                if not self.good():  # another build may have made them meanwhile
                    if self.home.exists():
                        shutil.rmtree(self.home)
                    os.replace(self.dir, self.home)
                old = sorted(
                    self.home.parent.glob("headers-*"), key=lambda p: p.stat().st_mtime
                )
                for p in old[:-KEPT]:
                    shutil.rmtree(p, ignore_errors=True)
            self.job = None
        except subprocess.TimeoutExpired:
            return
        except (OSError, ValueError, IndexError):
            self.job = None
        if not self.job:
            self.stop()

    def use(self, code, flags):
        """The options for a program that starts with these headers."""
        self.start()
        self.settle(0)
        lines = [x for x in code[:4096].decode(errors="replace").split("\n")]
        first = "\n".join(x for x in lines if x.startswith("#include")) + "\n"
        if flags or not first.startswith(TEXT) or self.job or not self.good():
            return []
        return ["-include", str(self.home / "pre.h")]

    def stop(self):
        if self.job and self.job.poll() is None:
            self.job.kill()
            self.job.wait()
        self.job = None
        if self.dir and self.dir.exists():
            shutil.rmtree(self.dir, ignore_errors=True)
