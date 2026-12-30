"""Exercise ISA discovery, real CLI output, cache, native libraries and rejections."""
import ctypes as C
import hashlib
import json
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
EX = ROOT / "examples/cycles"


def cli(*argv, ok=True):
    p = subprocess.run([ROOT / "raptor", *argv], capture_output=True, text=True)
    assert (p.returncode == 0) == ok, (argv, p.stdout[:300], p.stderr[:300])
    return json.loads(p.stdout) if ok else None


def verify(info):
    for item in info["exports"].values():
        b = Path(item["file"]).read_bytes()
        assert len(b) == item["bytes"] and hashlib.sha256(b).hexdigest() == item["sha256"]


def test(d):
    rotor = EX / "rotor.rap"
    args = ["isa", rotor, "--header", d/"rotor.hpp", "--asm", d/"unit.S", "--rtl", d/"unit.v",
            "--spec", d/"graph.json", "--native", d/"rotor.so"]
    report = cli(*args)
    verify(report)
    assert report["instruction"] == "ORBIT.SUM"
    assert report["lowering"]["layout"] == "split-product"
    assert report["lowering"]["states"] == 1009 and report["lowering"]["classes"] == 746
    for file in ("unit.v", "unit.S"):
        assert report["graph_sha256"] in (d / file).read_text()
    cli(*args, ok=False)
    verify(report)
    cli("isa", rotor, "--rtl", d/"bad", "--spec", d/"bad", ok=False)
    cli("isa", EX/"double.rap", "--asm", d/"bad", ok=False)
    assert not (d / "bad").exists()
    assert cli("isa", EX/"chain.rap")["instruction"] == "STATE.ADVANCE"
    assert cli("isa", EX/"double.rap")["instruction"] == "CYCLE.JUMP"
    auto = ROOT / "examples/automatic"
    assert cli("isa", auto/"fizz100.rap")["instruction"] == "OUTPUT.CONST"
    assert cli("isa", auto/"jump.rap")["instruction"] == "RECUR.JUMP"
    assert cli("isa", auto/"byte-count.rap")["instruction"] == "BIT.FOLD"
    assert cli("isa", auto/"partial.rap")["instruction"] == "FUSED.CALL"
    for src in [rotor, EX/"orbit-tail.rap", EX/"orbit-loop.rap", EX/"chain.rap", auto/"fizz100.rap"]:
        dest=d/src.stem
        cli("build", src, "-o", dest)
        cli("verify", dest)
    def run(name,*nums):
        return subprocess.check_output([d/name,*map(str,nums)], text=True)
    assert run("rotor",10**12,42) == "560384615385551\n"
    assert run("fizz100") == "".join(("Fizz"*(i%3==0)+"Buzz"*(i%5==0) or str(i))+"\n" for i in range(1,101))
    for count in (0,1,11,71,10**12):
        assert run("orbit-tail",42,count) == run("orbit-loop",count,42)
    func=C.CDLL(str(d/"rotor.so")).raptor_run
    func.argtypes=[C.c_int64,C.c_int64,C.POINTER(C.c_int64)]
    func.restype=C.c_bool
    v=C.c_int64()
    assert func(10**12,42,C.byref(v)) and v.value==560384615385551
    assert not func(0,-1,C.byref(v)) and v.value==560384615385551
    check=cli("isa",EX/"orbit-classify.rap","--native",d/"map.so","--header",d/"label.hpp")
    verify(check)
    assert check["instruction"]=="MATCH.MANY" and check["operation"]=="MEM.TRANSFORM"
    tr=C.CDLL(str(d/"map.so")).raptor_transform
    tr.argtypes=[C.c_void_p,C.c_size_t]
    tr.restype=C.c_bool
    buf=C.create_string_buffer(bytes(range(256)))
    assert tr(buf,256) and not tr(None,3) and tr(None,0)
    assert buf.raw[:-1]==bytes(0 if i in (9,10,13,32) else 1 if 48<=i<=57 else 2 if 65<=i<=90 else 3 for i in range(256))
    code=d/"reuse.cpp"
    code.write_text(r"""
#include "rotor.hpp"
#include <cassert>
int main(){
    RaptorOrbitCell cell;
    int64_t out=-1;
    bool hit=true;
    assert(cell.update(10,42,&out,&hit) && !hit);
    const auto first=out;
    assert(cell.update(10,42,&out,&hit) && hit && first==out);
    assert(!cell.update(-1,42,&out,&hit) && first==out);
    assert(cell.update(10,42,&out,&hit) && hit && first==out);
    assert(cell.update(10,43,&out,&hit) && !hit);
    assert(cell.update(11,43,&out,&hit) && !hit);
    assert(!cell.update(11,43,nullptr));
}
""")
    subprocess.run([os.environ.get("CXX","g++"),"-O3","-std=c++17",code,"-o",d/"reuse"],check=True)
    subprocess.run([d/"reuse"],check=True)
    print("PASS ISA discovery, five verified CLIs, all FizzBuzz bytes, five native candidates, cache reuse, 256 in-place classifications, output hashes and rejections")


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as folder:
        test(Path(folder))
