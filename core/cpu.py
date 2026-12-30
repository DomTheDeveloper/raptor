"""CPU-specific vector scheduling. Only trusted fixed kernels are timed."""
import hashlib
import json
import platform
import statistics
import subprocess
import tempfile
from pathlib import Path

from .headers import recall, remember

PROBE = Path(__file__).with_name("cpu_probe.cpp")
REQUIRED = {"avx2", "avx512f", "avx512bw", "avx512dq", "avx512vl"}


def measure():
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "cpu-probe"
        subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-mtune=native",
                        str(PROBE), "-o", str(exe)], check=True, capture_output=True, timeout=20)
        text = subprocess.check_output([exe], timeout=10, text=True)
    rows = [list(map(int, x.split())) for x in text.splitlines()]
    return rows


def summarize(rows):
    if len(rows) != 34 or any(len(r) != 3 or r[0] != i % 2 or
            any(type(t) is not int or t <= 0 or t >= 10**11 for t in r[1:])
            for i, r in enumerate(rows)):
        raise ValueError("invalid vector calibration")
    medians = [statistics.median(a / b for k, a, b in rows if k == n) for n in (0, 1)]
    return (512 if statistics.geometric_mean(medians) > 1.03 else 256), medians


def target(cpu, compiler, calibrate=False):
    flags = set(next((line.partition(":")[2] for line in cpu if line.startswith("flags")), "").split())
    machine = platform.machine()
    if machine not in ("x86_64", "AMD64", "i686", "i386"):
        return dict(bits=0, mode="compiler-native")
    if not REQUIRED <= flags:
        return dict(bits=256 if "avx2" in flags else 128, mode="hardware")
    fingerprint = json.dumps([machine, cpu, compiler], sort_keys=True).encode()
    key = hashlib.sha256(PROBE.read_bytes() + fingerprint).hexdigest()
    if calibrate:
        rows = measure()
        width, ratios = summarize(rows)
        remember(key, [json.dumps(rows)])
        return dict(bits=width, mode="measured", ratios=ratios, samples=rows)
    saved = recall(key)
    if saved:
        try:
            width, _ = summarize(json.loads(saved[0]))
            return dict(bits=width, mode="calibrated")
        except (TypeError, ValueError, IndexError, KeyError):
            pass
    return dict(bits=512, mode="hardware")


def options(schedule):
    width = schedule["bits"]
    if width == 0:
        return []
    if width not in (128, 256, 512):
        raise ValueError("unexpected compiler vector width")
    return ["-mtune=native", "-mprefer-vector-width="+str(width),
            "-DRAPTOR_VECTOR_BITS="+str(width)]
