"""Reconstruct earlier native compilers without fetching a git history."""
from hashlib import sha256, sha1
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
            data = p.read_bytes()
            if checksums.endswith('.blobs'):
                actual = sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
            else:
                actual = sha256(data).hexdigest()
            if actual != expected:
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


restore("raptor", "wide", "speed/wide.sha256", "speed/wide.patch")
restore("wide", "specialized", "speed/specialized.sha256", "speed/specialized.patch")
restore("specialized", "adaptive", "speed/adaptive.sha256", "speed/adaptive.patch")
restore("adaptive", "tokens", "speed/tokens.sha256", "speed/tokens.patch")
restore("tokens", "overlap", "speed/overlap.sha256", "speed/overlap.patch")
restore("overlap", "staged", "speed/staged.sha256", "speed/staged.patch")
restore("staged", "locked", "speed/locked.sha256", "speed/locked.patch")
restore("locked", "prior", "speed/prior.sha256", "speed/prior.patch")
restore("prior", "anchor", "speed/anchor.sha256", "speed/anchor.patch")
restore("anchor", "checkpoint", "speed/checkpoint.blobs", "speed/checkpoint.patch")
restore("checkpoint", "previous", "speed/parent.sha256", "speed/parent.patch")
restore("previous", "before", "baseline.sha256", "Raptor_Runtime.patch")
