"""Replay target selection, probe admission and CPU-specific cache isolation."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from core import cpu

WIDE = ["model name : test cpu", "flags : avx2 avx512f avx512bw avx512vl avx512dq"]
NARROW = ["flags : avx2 avx512f avx512bw avx512vl"]
FAST = [[i % 2, 111, 100] for i in range(34)]


class Schedule(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        for p in (patch.dict("os.environ", RAPTOR_CACHE=folder.name),
                  patch.object(cpu.platform, "machine", return_value="x86_64")):
            p.start()
            self.addCleanup(p.stop)

    def test_hardware(self):
        with patch.object(cpu, "measure", side_effect=AssertionError):
            for info, width in [([],128),(["flags : sse2"],128),(NARROW,256),(WIDE,512)]:
                s=cpu.target(info,"gcc")
                self.assertEqual(s,dict(bits=width,mode="hardware"))
                self.assertIn("-DRAPTOR_VECTOR_BITS="+str(width),cpu.options(s))
            self.assertEqual(cpu.target(NARROW,"gcc",True)["bits"],256)
            with patch.object(cpu.platform, "machine", return_value="aarch64"):
                self.assertEqual(cpu.options(cpu.target(WIDE,"gcc",True)),[])
        with self.assertRaises(ValueError):
            cpu.options(dict(bits=1024))

    def test_margin_and_robustness(self):
        self.assertEqual(cpu.summarize(FAST)[0],512)
        self.assertEqual(cpu.summarize([[i % 2,102,100] for i in range(34)])[0],256)
        self.assertEqual(cpu.summarize([[i % 2,105 if i%2 else 80,100] for i in range(34)])[0],256)
        for row in ([0,0,1],[0,20,-1],[0,True,1],[1,1,1],[0,1],[0,10**11,1]):
            with self.assertRaises(ValueError):
                cpu.summarize([row]+FAST[1:])

    def test_cache_key_and_fallback(self):
        slow=[[i % 2, 90, 100] for i in range(34)]
        with patch.object(cpu, "measure", return_value=slow) as measure:
            self.assertEqual(cpu.target(WIDE,"gcc",True)["mode"],"measured")
            self.assertEqual(cpu.target(WIDE,"gcc"),dict(bits=256,mode="calibrated"))
            self.assertEqual(cpu.target(WIDE,"gcc2")["mode"],"hardware")
            self.assertEqual(cpu.target(["model name : other",WIDE[1]],"gcc")["mode"],"hardware")
            measure.assert_called_once()
        for cached in (["malformed"],[json.dumps(FAST[:-1])],["null"],["[]"]):
            with patch.object(cpu, "recall", return_value=cached):
                self.assertEqual(cpu.target(WIDE,"gcc"),dict(bits=512,mode="hardware"))


if __name__=="__main__":
    unittest.main()
