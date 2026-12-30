"""Compare VM, two C lowerings and native exports against idiomatic C.

The VM executes a checked, unoptimized program. The C baseline is independent
of byte lowering. Timings cover warm calls, not compilation or process startup.
"""
import argparse
import ctypes as C
import json
from pathlib import Path
import random
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "bench/six"))
from ports import generate, PORTS

# One process, one parse per VM program. Generate the portable ABI alongside
# the VM results so the test exercises the same sources at every stage.
EMIT = r"""
const fs=require('node:fs'),path=require('node:path');
const R=require('./certified/src/engine'),VM=require('./certified/src/vm');
const lower=require('./core/bytes/emit');
const {dir,names,cases}=JSON.parse(fs.readFileSync(0,'utf8'));
const answers={},data=fs.readFileSync(path.join(dir,'input.bin'));
for(const name of names){
  const s=fs.readFileSync(path.join(dir,name+'.rap'),'utf8');
  const program=R.compile(s,{optimize:false});
  const {code}=lower(s,'raptor_'+name);
  fs.appendFileSync(path.join(dir,'lowered.c'),code+
    'uint64_t scan_'+name+'(const uint8_t *p, size_t n){ uint64_t v; return raptor_'+
    name+'(p,n,&v) ? v : UINT64_MAX; }\n');
  answers[name]=cases.map(([start,n])=>{
    const r=VM.execute(program,[Array.from(data.subarray(start,start+n))]);
    if(!r.ok)throw Error(name+': '+r.code);
    return Number(r.value);
  });
}
console.log(JSON.stringify(answers));
"""


def run(d, timed):
    generate(d)
    # Singletons for the complete byte alphabet and phase changes around
    # vector, unroll and page boundaries. Keep the random stream reproducible.
    data = bytes(range(256)) + random.Random(4281).randbytes(1 << 21)
    (d / "input.bin").write_bytes(data)
    buf = C.create_string_buffer(data)
    cases = [(i, 1) for i in range(256)] + [
        (256 + start, n) for start in (0, 1, 31, 63)
        for n in (0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129,
                  255, 256, 257, 511, 512, 513, 1023, 1024, 1025, 4095, 4096, 4097)]
    names = list(PORTS)
    vm = json.loads(subprocess.check_output(
        ["node", "-e", EMIT], cwd=ROOT, text=True, timeout=120,
        input=json.dumps(dict(dir=str(d), names=names, cases=cases))))
    compilers = {}
    common = ["gcc", "-std=c11", "-march=native", "-shared", "-fPIC"]
    for key, flags, file in (("c", ["-O3"], "ports.c"), ("o0", ["-O0"], "lowered.c"),
                             ("o3", ["-O3"], "lowered.c"), ("native", [], None)):
        lib = d / (key + ".so")
        cmd = (common + flags + [file] if file else
               [ROOT / "raptor", "library", *[name + ".rap" for name in names]])
        before = time.perf_counter_ns()
        result = subprocess.check_output([*cmd, "-o", lib], cwd=d, timeout=120)
        elapsed = (time.perf_counter_ns() - before) / 1e6
        if file is None:
            print("Native backend", json.loads(result)["backend"])
        compilers[key] = C.CDLL(str(lib))
        if timed:
            stripped = lib.with_suffix(".stripped")
            subprocess.run(["strip", "-o", stripped, lib], check=True)
            print(key, "build ms", round(elapsed, 1), "stripped bytes", stripped.stat().st_size)
    times = {}
    for name in names:
        functions = {}
        for key, lib in compilers.items():
            f = getattr(lib, ("bench_" if key == "c" else "scan_") + name)
            f.argtypes = [C.c_void_p, C.c_size_t]
            f.restype = C.c_uint64
            functions[key] = f
        for (start, size), reference in zip(cases, vm[name], strict=True):
            values = {key: f(C.byref(buf, start), size) for key, f in functions.items()}
            if any(v != reference for v in values.values()):
                raise AssertionError((name, start, size, reference, values))
        if timed:
            # Cross-check the larger buffers, then alternate order to reduce drift.
            for n in (1 << 17, 1 << 20):
                ptr = C.byref(buf, 257)
                expected = functions["c"](ptr, n)
                samples = {"c": [], "native": []}
                for repeat in range(11):
                    for key in (list(samples) if repeat % 2 else list(reversed(samples))):
                        f = functions[key]
                        start = time.perf_counter_ns()
                        for _ in range(16):
                            value = f(ptr, n)
                        elapsed = time.perf_counter_ns() - start
                        if value != expected:
                            raise AssertionError((name, n, expected, value))
                        if repeat:
                            samples[key].append(elapsed / 16)
                times[name, n] = {k: round(statistics.median(v)) for k, v in samples.items()}
            print(name, "median ns per 1 MiB", times[name, 1 << 20])
    print("PASS", len(names) * len(cases), "five-way byte reductions on", len(names), "programs")
    if timed:
        ratios = [times[k, 1 << 20]["c"] / times[k, 1 << 20]["native"] for k in names]
        print("C/native median ratio", round(statistics.median(ratios), 2),
              "faster native", sum(x > 1 for x in ratios), "of", len(names))
        for k in ("c", "native"):
            print(k, "8x ratios", [round(times[n, 1 << 20][k] / times[n, 1 << 17][k], 2) for n in names])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timed", action="store_true")
    parser.add_argument("--keep", type=Path, help="new directory for disassembly inspection")
    args = parser.parse_args()
    if args.keep:
        args.keep.mkdir()
        run(args.keep.resolve(), args.timed)
    else:
        with tempfile.TemporaryDirectory() as temp:
            run(Path(temp).resolve(), args.timed)
