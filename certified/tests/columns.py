"""Run python3 certified/tests/columns.py with CXX set to g++ or clang++."""
import ctypes as C
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
U, I = C.c_uint32, C.c_int64
MAX, PAD = 2**32 - 1, -(2**60)
DIFF = """halt def diff(x: int[3..90000], y: int[11..4294967295]) -> int:
    return x - y
"""
WIDTH = """halt def width(x: int[1..1000000], y: int[1..1000000]) -> int:
    var z = x
    var count = 0
    while z > 0:
        count += 1
        z = z / 2
    return count
"""


def check(fn, bounds, oracle):
    fn.restype = C.c_bool
    fn.argtypes = [C.POINTER(U), C.POINTER(U), C.POINTER(I), C.c_size_t]
    assert fn(None, None, None, 0)
    for n in (1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 257, 1025):
        # The invalid trailing inputs must not participate in the precheck.
        a, b = [(U * (n + 1))(*([lo, hi, 31, 1000] * ((n + 3) // 4))[:n], 0)
                for lo, hi in bounds]
        storage = (I * (n + 2))(*([PAD] * (n + 2)))
        dest = C.cast(C.byref(storage, C.sizeof(I)), C.POINTER(I))
        assert not fn(None, b, dest, n) and not fn(a, None, dest, n)
        assert not fn(a, b, None, n)
        blank = [PAD] * (n + 2)
        assert list(storage) == blank
        for col, (lo, hi) in zip((a, b), bounds):
            for pos in {0, n // 2, n - 1}:
                saved = col[pos]
                for bad in (lo - 1, hi + 1, 0, MAX):
                    if 0 <= bad <= MAX and not lo <= bad <= hi:
                        col[pos] = bad
                        assert not fn(a, b, dest, n)
                        assert list(storage) == blank
                col[pos] = saved
        shared = (U * n)(*range(11, 11+n))
        for x, y in ((a, b), (shared, shared)):
            inputs = bytes(x), bytes(y)
            expected = [oracle(x[i], y[i]) for i in range(n)]
            assert fn(x, y, dest, n)
            assert list(storage) == [PAD, *expected, PAD]
            assert inputs == (bytes(x), bytes(y))


def run(d):
    def build(*files, reject=False):
        p = subprocess.run([sys.executable, ROOT / "raptor", "columns", *files, "-o", "out"],
                           cwd=d, capture_output=True, text=True, timeout=180)
        assert "Traceback" not in p.stderr, p.stderr
        if reject:
            assert p.returncode and not (d / "out").exists(), p
        else:
            assert not p.returncode, p.stderr
            return json.loads(p.stdout)

    (d / "width.rap").write_text(WIDTH)
    (d / "diff.rap").write_bytes(DIFF.replace("\n", "\r\n").encode())
    for invalid in (DIFF.replace("3..90000", "-1..90000"), DIFF.replace("90000", "4294967296"),
                    "halt def unary(x: int[0..9]) -> int:\n    return x\n"):
        (d / "invalid.rap").write_text(invalid)
        build("width.rap", "invalid.rap", reject=True)
    build("width.rap", "width.rap", reject=True)
    meta = build("diff.rap", "width.rap")
    assert meta["entries"][0]["sha256"] == hashlib.sha256((d/"diff.rap").read_bytes()).hexdigest()
    out = d / "out"
    assert meta == json.loads((out / "columns.json").read_text())
    for name in ("columns.so", "columns.h", "columns.cpp"):
        assert meta["sha256"][name] == hashlib.sha256((out / name).read_bytes()).hexdigest()
    lib = C.CDLL(str(out / "columns.so"))
    check(lib.raptor_diff, ((3, 90000), (11, MAX)), lambda x, y: x - y)
    check(lib.raptor_width, ((1, 1000000),) * 2, lambda x, y: x.bit_length())
    print("PASS columns, signed results, tails, aliasing, atomic rejection and unsupported inputs",
          meta["compiler"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
