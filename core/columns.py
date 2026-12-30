"""Build checked two-column kernels for the host processor."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from .plan import ROOT, need


def build_columns(files, dest, width):
    specs = []
    names = set()
    for path in files:
        name = path.stem
        need(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,47}", name)
             and "__" not in name and name not in names,
             "Expected unique C identifiers as source stems, 1 to 48 characters")
        names.add(name)
        specs.append(dict(symbol="raptor_" + name, source=path.read_bytes().decode("utf-8")))
    need(not dest.exists(), "Use a new output directory")
    dest.parent.mkdir(parents=True, exist_ok=True)
    cxx = os.environ.get("CXX", "g++")
    flags = ["-std=c++17", "-O3", "-march=native", "-fPIC", "-shared"]
    if width:
        flags.append(f"-mprefer-vector-width={width}")
        if width < 512:
            flags.append("-DRAPTOR_NARROW_COLUMNS")
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        work = Path(tmp)
        def run(cmd, data=None):
            r = subprocess.run(cmd, cwd=work, input=data, text=True, capture_output=True)
            need(r.returncode == 0, r.stderr.strip() or "Column build failed")
            return r.stdout
        spec = json.loads(run(["node", ROOT/"certified/src/columns.js"], json.dumps(specs)))
        run([cxx, *flags, "columns.cpp", "-o", "columns.so"])
        info = dict(version=1, compiler=run([cxx, "--version"]).splitlines()[0],
                    flags=flags, entries=spec, sha256={
                        f: hashlib.sha256((work/f).read_bytes()).hexdigest()
                        for f in ("columns.h", "columns.cpp", "columns.so")})
        (work/"columns.json").write_text(json.dumps(info, indent=2)+"\n")
        work.rename(dest)
    return info
