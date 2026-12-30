"""Cross-check native, cached, portable and Wasm library builds."""
import ctypes as C
import json, os, subprocess as sp, sys, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'bench/six'))
from ports import PORTS,generate

def run(*args):
    return sp.check_output(args,text=True)
def library(*args):
    return json.loads(run(ROOT/'raptor','library',*args))

with tempfile.TemporaryDirectory() as tmp:
    os.chdir(tmp)
    generate(Path('.'))
    files=sorted(Path('.').glob('*.rap'))
    report=library(*files,'-o','lib.so')
    first=library(*files,'--cache','cache','-o','cached.so')
    second=library(*files,'--cache','cache','-o','again.so')
    assert first['sha256']==second['sha256']
    assert all(e.get('reused') for e in second['exports'])
    lib=C.CDLL('./lib.so')
    cached=C.CDLL('./cached.so')
    wasm=library(*files,'--target','wasm','-o','lib.wasm')
    assert wasm['backend']=='c'
    cases={}
    for name,p in PORTS.items():
        table=bytes(int(eval(p,{'__builtins__':{}},{'x':x})) if p else x for x in range(256))
        cases[name]=list(table)
        for dll in [lib,cached]:
            fn=getattr(dll,'scan_'+name)
            fn.argtypes=[C.c_void_p,C.c_size_t]
            fn.restype=C.c_uint64
            raw=bytes(range(256))*9
            b=C.create_string_buffer(raw)
            assert fn(None,0)==fn(b,1<<32)==(1<<64)-1
            for shift in range(64):
                for n in (0,1,63,64,65,255,256,257,1023,1024,1025,1500,2047):
                    assert fn(C.byref(b,shift),n)==sum(raw[shift:shift+n].translate(table)),(name,shift,n)
    Path('tables.json').write_text(json.dumps(cases))
    print(run('node','-e',"""
const fs=require('fs'),tables=require('./tables.json'),assert=require('node:assert/strict');
const m=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('lib.wasm'))).exports;
const buf=new Uint8Array(m.memory.buffer,4096,4096);
for(let i=0;i<buf.length;i++)buf[i]=i&255;
for(const [name,t] of Object.entries(tables)){
  const fn=m['scan_'+name];
  for(let x=0;x<256;x++)assert.equal(fn(4096+x,1),BigInt(t[x]));
  for(const n of [0,1,63,64,65,256,257,4096])
    assert.equal(fn(4096,n),BigInt(buf.slice(0,n).reduce((s,x)=>s+t[x],0)));
}
console.log('Wasm passed all single-byte and multi-byte cases');
""").strip())
    p=Path('lines.rap')
    p.write_text(p.read_text().replace('== 10','== 13'))
    again=library(*files,'--cache','cache','-o','changed.so')
    assert [x['name'] for x in again['exports'] if not x.get('reused')]==['scan_lines']
    p.write_text(p.read_text().replace('== 13','== 9',1))
    bad=sp.run([ROOT/'raptor','library',*files,'-o','bad.so'],capture_output=True,text=True)
    assert bad.returncode and 'matching reduction' in bad.stderr and not Path('bad.so').exists()
    print(report['backend'],'passed offsets, tails, null/oversize rejection, selective object reuse and contract mutation')
