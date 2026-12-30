"""Run from the repository root with python3 tests/cache_nativeperf.py."""

import io
import json
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core import nativeperf


SOURCE = ("def my_probe(switch: int, register: int, z: int) -> int:\n"
          "    return switch * register - switch * z + 18446744073709551621\n")


class NativePerformance(unittest.TestCase):
    def test_only_indices_and_canonical_literals(self):
        code, _ = nativeperf._program(SOURCE, [0, 1])
        for token in ("switch", "register", "my_probe", "18446744073709551621"):
            self.assertNotIn(token, code)
        self.assertIn("UINT64_C(5)", code)
        self.assertIn("inputs[0][i]", code)
        with self.assertRaises(KeyError):
            nativeperf._expression(("/", 1, 2), {})

    def test_refuse_invalid_source_or_candidates(self):
        for source, indices in [(SOURCE.replace("switch * z", "input()"), [0, 1]),
                                (SOURCE.replace("switch * z", "switch / z"), [0, 1]),
                                (SOURCE, [0, 7])]:
            with self.subTest(indices=indices), patch("subprocess.run") as compiler:
                with self.assertRaises(ValueError):
                    nativeperf._program(source, indices)
                compiler.assert_not_called()
        with patch("subprocess.Popen") as worker:
            for indices in ([], [1], [0, -1], [0, True]):
                self.assertEqual(nativeperf.measure(SOURCE, indices, 10**9), {})
            self.assertEqual(nativeperf.measure(SOURCE, [0, 1], 0), {})
            worker.assert_not_called()

    def test_deadline_covers_whole_process_group(self):
        with patch("subprocess.Popen") as spawn, patch("os.killpg") as kill:
            job = spawn.return_value.__enter__.return_value
            job.communicate.side_effect = subprocess.TimeoutExpired("probe", 1)
            self.assertEqual(nativeperf.measure(SOURCE, [0, 1], 10**9), {})
            self.assertTrue(spawn.call_args.kwargs["start_new_session"])
            self.assertLessEqual(job.communicate.call_args.kwargs["timeout"], 1)
            kill.assert_called_once_with(job.pid, signal.SIGKILL)

    @unittest.skipUnless(shutil.which("gcc"), "requires gcc")
    def test_native_batches(self):
        result = nativeperf.measure(SOURCE, [0, 3, 4], 20 * 10**9)
        self.assertEqual(set(result), {"0", "3", "4"})
        self.assertTrue(all(type(t) is int and t > 0 for t in result.values()))

    @unittest.skipUnless(shutil.which("gcc"), "requires gcc")
    def test_disagreeing_checksums_discard_probe(self):
        request = io.StringIO(json.dumps([SOURCE, [0, 1]]))
        wrong = SOURCE.replace("51621", "51622")
        with tempfile.TemporaryDirectory() as folder, patch("sys.stdin", request), \
                patch.object(nativeperf.polynomial, "explore",
                             side_effect=[(SOURCE, [], 0), (wrong, [], 0)]):
            with self.assertRaises(subprocess.CalledProcessError) as error:
                nativeperf._worker(folder)
            self.assertEqual(error.exception.returncode, 2)


if __name__ == "__main__":
    unittest.main()
