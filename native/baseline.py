"""Materialize the exact earlier native compiler source for replay."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

root = Path(__file__).resolve().parent
baseline = root / "before"
manifest = {}
for entry in (root / "baseline.sha256").read_text().splitlines():
    checksum, name = entry.split("  ", 1)
    manifest[name] = checksum


def verify(tree):
    for name, expected in manifest.items():
        p = tree / name
        if not p.is_file() or sha256(p.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Baseline mismatch in {p}. Use a fresh checkout.")


if baseline.exists():
    verify(baseline)
else:
    with TemporaryDirectory(dir=root) as tmp:
        dst = Path(tmp) / "raptor"
        for name in manifest:
            p = dst / name
            p.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / "raptor" / name, p)
        # Include additions that the reverse patch removes.
        for line in (root / "Raptor_Runtime.patch").read_text().splitlines():
            if line.startswith("+++ b/raptor/"):
                name = line[len("+++ b/raptor/"):]
                if name not in manifest:
                    p = dst / name
                    p.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(root / "raptor" / name, p)
        subprocess.run(["patch", "--batch", "-R", "-p1", "-i",
                        str(root / "Raptor_Runtime.patch")], cwd=tmp, check=True)
        verify(dst)
        dst.rename(baseline)
print(f"Verified {len(manifest)} baseline source files")
