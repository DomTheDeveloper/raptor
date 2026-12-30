"""Cross-check boot words with GNU as, then run the generated RTL using Icarus."""
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest

if __package__:
    from .boot import MAX_WORDS, build
else:
    from boot import MAX_WORDS, build

HERE = Path(__file__).resolve().parent
PREFIX = os.getenv("CROSS_COMPILE", "riscv64-unknown-elf-")
MASK = (1 << 64) - 1


class TestBoot(unittest.TestCase):
    def test_bad_programs(self):
        for calls, result in [
            ([("x", 128, 0, 0)], "x"),
            ([("x", -1, 0, 0)], "x"),
            ([("x", 0, "x", 0)], "x"),
            ([("arg0", 0, 0, 0)], "arg0"),
            ([("x", 0, 0, 0), ("x", 1, 0, 0)], "x"),
            ([("x", 1, True, 0)], "x"),
            ([("x", 0, 0, 1 << 64)], "x"),
            ([], "unknown"),
        ]:
            with self.assertRaises(ValueError):
                build(calls, result)
        with self.assertRaisesRegex(ValueError, "instructions"):
            build([("x", 0, 0, 0)] * MAX_WORDS, 0)
        with self.assertRaisesRegex(ValueError, "spill slots"):
            calls = [(f"x{i}", 0, "arg0", i) for i in range(300)]
            calls += [(f"y{i}", 1, f"x{i}", i) for i in range(300)]
            build(calls, "y299")

    def test_live_values(self):
        # Keep 40 values live, consume two spilled values, then use every
        # other value. Include a faulting call with a dead destination.
        constants = [0, -1, 2047, 2048, -2049, 1 << 63, -(1 << 63), MASK,
                     0xdedcba9876543abc, (1 << 63) - 1] + list(range(30))
        calls = [("dead", 1, "arg0", "arg1")]
        calls += [(f"v{i}", 127, "arg1", k) for i, k in enumerate(constants)]
        calls.append(("s39", 1, "v39", "v38"))
        calls += [(f"s{i}", 0, f"s{i+1}", f"v{i-1}") for i in range(38, 0, -1)]
        calls += [("twice", 0, "s1", "s1"), ("out", 1, "twice", "arg0")]
        program = build(calls, "out")
        self.assertGreater(program["spills"], 10)
        self.assertEqual(program["asm"].count(", 8(x0)"), 1)
        jobs = []
        for a, b in [(0, 0), (1, 42), (777, 91), (MASK, 1 << 62), (13, MASK)]:
            values = [b ^ k for k in constants]
            total = values[39] - values[38] + sum(values[:38])
            bad = int(a == 777)
            expected = 0 if bad else (2 * total - a) & MASK
            jobs.append(f"run_job(64'h{a:x},64'h{b:x},64'h{expected:x},{bad});")
        with tempfile.TemporaryDirectory() as tmp:
            def run(*args):
                subprocess.run(args, cwd=tmp, check=True, timeout=30)

            Path(tmp, "boot.S").write_text(program["asm"])
            run(PREFIX + "as", "-march=rv64i", "-mabi=lp64", "boot.S", "-o", "boot.o")
            run(PREFIX + "objcopy", "-O", "binary", "-j", ".text", "boot.o", "boot.bin")
            self.assertEqual(Path(tmp, "boot.bin").read_bytes(),
                             b"".join(struct.pack("<I", w) for w in program["words"]))
            Path(tmp, "chip.v").write_text(program["rtl"])
            Path(tmp, "jobs.vh").write_text("\n".join(jobs))
            run("iverilog", "-g2012", "-s", "boot_tb", "-o", "sim",
                "chip.v", HERE / "boot_tb.v")
            run("vvp", "sim")


if __name__ == "__main__":
    unittest.main()
