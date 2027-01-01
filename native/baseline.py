"""Reconstruct both earlier native compilers without fetching a git history."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

root = Path(__file__).resolve().parent


def restore(source, destination, checksums, patch):
    manifest = {}
    for entry in (root / checksums).read_text().splitlines():
        checksum, name = entry.split("  ", 1)
        manifest[name] = checksum

    def verify(tree):
        for name, expected in manifest.items():
            p = tree / name
            if not p.is_file() or sha256(p.read_bytes()).hexdigest() != expected:
                raise SystemExit(f"Baseline mismatch in {p}. Use a fresh checkout.")

    target = root / destination
    if target.exists():
        verify(target)
    else:
        with TemporaryDirectory(dir=root) as tmp:
            dst = Path(tmp) / "raptor"
            # Include additions that the reverse patch removes.
            names = set(manifest)
            prefix = "+++ b/raptor/"
            for line in (root / patch).read_text().splitlines():
                if line.startswith(prefix):
                    names.add(line[len(prefix):])
            for name in names:
                p = dst / name
                p.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(root / source / name, p)
            subprocess.run(["patch", "--batch", "-R", "-p1", "-i",
                            str(root / patch)], cwd=tmp, check=True)
            verify(dst)
            dst.rename(target)
    print(f"Verified {len(manifest)} source files in {destination}")


restore("raptor", "previous", "speed/parent.sha256", "speed/parent.patch")
restore("previous", "before", "baseline.sha256", "Raptor_Runtime.patch")
