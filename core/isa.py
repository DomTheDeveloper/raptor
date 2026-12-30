"""Select and export native kernels from checked source in an isolated build."""
import ctypes as C
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
from statistics import median
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
I = C.c_int64


def invoke(argv, **kwargs):
    result = subprocess.run(argv, text=True, capture_output=True, **kwargs)
    if result.returncode:
        raise ValueError(result.stderr.strip() or "ISA export failed")
    return result.stdout


def samples(graph, count_first, rng, size):
    """Construct a separate powers-of-two oracle. Weights include the new state if needed."""
    limit = int(graph["limit"])
    nxt, gain = graph["next"], list(map(int, graph["weight"]))
    powers = []
    for _ in range(limit.bit_length()):
        powers.append((nxt, gain))
        nxt, gain = [nxt[j] for j in nxt], [gain[i] + gain[j] for i, j in enumerate(nxt)]

    def answer(n, x):
        acc = x if graph["result"] == "state" else 0
        for step, weight in powers:
            if not n:
                break
            if n & 1:
                acc += weight[x]
                x = step[x]
            n >>= 1
        if not -(1 << 63) <= acc < 1 << 63:
            raise ValueError("Orbit oracle outside i64")
        return acc

    rows = []
    for i in range(size):
        x = rng.randrange(len(nxt))
        n = [1, rng.randint(0, min(limit, 31)), rng.randint(0, limit), limit][i % 4]
        rows.append((n, x, answer(n, x)) if count_first else (x, n, answer(n, x)))
    rng.shuffle(rows)
    return (I * (3 * size))(*(v for row in rows for v in row))


def tune(tmp, info):
    graph = json.loads((tmp / "graph.json").read_text())
    count_first = info["parameters"][0] == graph["count"]
    compiler = os.environ.get("CXX", "g++")
    variants = ("default", "compact", "common", "division", "uniform")
    src = tmp / "kernel.cpp"
    src.write_text("""
#include "chosen.hpp"
extern "C" bool raptor_run(int64_t a, int64_t b, int64_t *out){
    return raptor_run_try(a,b,out);
}
""")
    timer = tmp / "timer.cpp"
    timer.write_text("""
#include <time.h>
#include <stdint.h>
using Kernel=bool(*)(int64_t,int64_t,int64_t*);
static uint64_t now(){
    timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return uint64_t(t.tv_sec)*1000000000ULL+t.tv_nsec;
}
extern "C" uint64_t measure(Kernel f,const int64_t *a,int n){
    uint64_t err=0, start=now();
    for(int j=0;j<n;j++,a+=3){
        int64_t v=0;
        err |= !f(a[0],a[1],&v);
        err |= uint64_t(v)^uint64_t(a[2]);
    }
    return err ? 0 : now()-start;
}
""")
    flags = ["-std=c++17", "-march=native", "-O3", "-shared", "-fPIC"]
    invoke([compiler, *flags, timer, "-o", tmp / "clock.so"])
    measure = C.CDLL(str(tmp / "clock.so")).measure
    measure.argtypes = [C.c_void_p, C.POINTER(I), C.c_int]
    measure.restype = C.c_uint64
    funcs = {}
    for variant in variants:
        shutil.copyfile(tmp / (variant + ".hpp"), tmp / "chosen.hpp")
        so = tmp / (variant + ".so")
        invoke([compiler, *flags, src, "-o", so])
        fn = C.CDLL(str(so)).raptor_run
        fn.argtypes = [I, I, C.POINTER(I)]
        fn.restype = C.c_bool
        sentinel = I(27)
        if fn(-1, 0, C.byref(sentinel)) or fn(0, -1, C.byref(sentinel)) or sentinel.value != 27 or fn(0, 0, None):
            raise ValueError("Orbit ABI guard failure")
        funcs[variant] = fn

    def trial(seed):
        rng = random.Random(seed)
        data = samples(graph, count_first, rng, 8192)
        results = {name: [] for name in variants}
        for name in variants:
            if not measure(funcs[name], data, 8192):
                raise ValueError("Orbit candidate mismatch")
        for _ in range(7):
            order = list(variants)
            rng.shuffle(order)
            for i in range(len(order)):
                for name in order[i:] + order[:i]:
                    ns = measure(funcs[name], data, 8192)
                    if not ns:
                        raise ValueError("Timed orbit candidate mismatch")
                    results[name].append(ns / 8192)
        return {k: median(v) for k, v in results.items()}

    training = trial(731939)
    choice = min(training, key=training.get)
    validation = trial(258647)
    # Prefer the default on near-ties or a reversal on fresh inputs.
    if validation[choice] >= validation["default"] * 0.98:
        choice = "default"
    dest = tmp / "selected.so"
    shutil.copyfile(tmp / (choice + ".so"), dest)
    return dict(selected=choice, training_ns=training, validation_ns=validation,
                compiler=invoke([compiler, "--version"]).splitlines()[0], flags=flags,
                abi="bool raptor_run(int64_t, int64_t, int64_t*)", sha256=hashlib.sha256(dest.read_bytes()).hexdigest())

def transform(tmp):
    compiler = os.environ.get("CXX", "g++")
    path = tmp / "selected.so"
    invoke([compiler, "-std=c++17", "-O3", "-march=native", "-shared", "-fPIC",
            tmp / "transform.cpp", "-o", path])
    fn = C.CDLL(str(path)).raptor_transform
    fn.argtypes = [C.c_void_p, C.c_size_t]
    fn.restype = C.c_bool
    buf = C.create_string_buffer(bytes(range(256)))
    if (not fn(buf, 256) or buf.raw != (tmp / "expected.bin").read_bytes() + b"\0"
            or fn(None, 1) or not fn(None, 0)):
        raise ValueError("Invalid byte transformation")
    return dict(abi="bool raptor_transform(uint8_t*, size_t)", checked=256,
                sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def export(args):
    names = dict(header="kernel.hpp", rtl="unit.v", asm="unit.S", spec="graph.json", native="selected.so")
    paths = {key: getattr(args, key) for key in names if getattr(args, key)}
    if len({p.resolve() for p in paths.values()}) != len(paths):
        raise ValueError("Each export needs a different output path")
    if any(p.exists() or p.is_symlink() or not p.parent.is_dir() for p in paths.values()):
        raise ValueError("Choose new files in existing output directories")
    opts = {k: True for k in paths}
    opts["sum"] = args.sum
    with tempfile.TemporaryDirectory(prefix="raptor-isa-") as folder:
        tmp = Path(folder)
        source = tmp / "source.rap"
        shutil.copyfile(args.source, source)
        receipt = json.loads(invoke(["node", ROOT / "certified/src/isa.js", source, tmp, json.dumps(opts)]))
        if args.native:
            if receipt.get("operation") == "MEM.TRANSFORM":
                receipt["native"] = transform(tmp)
            else:
                receipt["native"] = tune(tmp, receipt)
        receipt.pop("files")
        receipt["exports"] = {}
        for key, path in paths.items():
            body = (tmp / names[key]).read_bytes()
            with path.open("xb") as out:
                out.write(body)
            receipt["exports"][key] = dict(file=str(path), bytes=len(body),
                                            sha256=hashlib.sha256(body).hexdigest())
        return receipt
