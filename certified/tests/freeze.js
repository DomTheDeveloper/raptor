'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),R=require('../src/engine'),F=require('../src/freeze');
const lower=require('../src/standalone'),emit=require('../src/fast'),rom=require('../src/rom');
const example=name=>fs.readFileSync(path.resolve(__dirname,'../../examples/'+name+'.rap'),'utf8');
const source=example('precompute'),closed=R.compile(source);
assert.equal(F.closed(closed).value,'41665416675000');
assert.equal(F.closed(R.compile(source.replace('i * i','i * i + i * i + i * i'),{identities:false})),null);
assert.equal(F.closed(R.compile(example('dot-rom'))),null);
assert.equal(F.closed(R.compile('def f():\n    print(12)\n    return 0')),null);
assert.equal(F.closed(R.compile('def f():\n    return 0 - 12345678901234567890123')).value,'-12345678901234567890123');
const period='def value(x: int[57..1000]):\n    return x % 6 + x % 4 + x % 3';
const finite=R.compile(period)[0],env=new Map([['x',{id:'x',lo:57n,hi:1000n}]]);
const table=[];
assert(F.residue(finite,env,s=>table.push(s)));
const values=table[0].split('{')[1].split('}')[0].split(',').map(Number);
assert.equal(values.length,12);
for(let x=57;x<=1000;x++)assert.equal(values[x%12],x%6+x%4+x%3);
assert(!F.residue(R.compile(period+' + x')[0],env,()=>assert.fail('partial emission')));
assert.equal(F.evaluate(finite,[[61n],[62n]],F.evaluate(finite,[[61n]],100).steps),null);
assert.throws(()=>rom(example('byte-average')));
const tiny=rom('def f(x: u8):\n    return x * x');
assert.equal(tiny.entries,256);assert.equal(tiny.bits,16);
assert(tiny.code.includes("8'd255: result <= 16'd65025;"));
const args='(a: int[0..1000000], b: int[0..1000000]):\n    var n = b % 32 + 1\n    ';
const split='def score'+args+'var q = a / n\n    var r = a % n\n    return (n-r)*q*q + r*(q+1)*(q+1)';
const count='def count'+args+'return (a+n-1)/n';
const kernels=[split,count].map((src,i)=>emit(R.compile(src),'raptor_run'+i));
for(const k of kernels)assert(k.includes('reciprocals[]'));
for(const src of [split.replace('n-r','n+r'),count.replace('n-1','n-2'),count.replaceAll('1000000','1000000000')])
  assert(!emit(R.compile(src),'raptor_other')?.includes('reciprocals[]'));
const dir=fs.mkdtempSync(path.join(require('os').tmpdir(),'raptor-freeze-'));
try{
  const bin=path.join(dir,'a');
  function compile(cpp,flags=[]){
    cp.execFileSync('g++',['-std=c++17','-O2','-x','c++','-','-o',bin,...flags],{input:cpp});
  }
  for(const linux of [false,true]){
    if(linux&&(process.platform!=='linux'||process.arch!=='x64'))continue;
    const out=lower(source,linux);
    assert(out.frozen);compile(out.code,linux?['-nostdlib','-static','-fno-stack-protector']:[]);
    assert.equal(cp.execFileSync(bin,{encoding:'utf8'}),'41665416675000\n');
    const bad=cp.spawnSync(bin,['1'],{encoding:'utf8'});
    assert.equal(bad.status,1);assert.equal(bad.stderr,'ArityError\n');
  }
  compile(kernels.join('\n')+`
#include <cassert>
int main() {
    int64_t out = -1;
    for(int64_t a=0;a<=1000000;a++) for(int b=0;b<32;b++){
        const auto n=b+1;
        const auto q=a/n,r=a%n;
        assert(raptor_run0_try(a,b,&out) && out==(n-r)*q*q+r*(q+1)*(q+1));
        assert(raptor_run1_try(a,b,&out) && out==(a+n-1)/n);
    }
    assert(!raptor_run0_try(-1,0,&out) && !raptor_run1_try(1000001,0,&out));
}`,['-fsanitize=undefined','-fno-sanitize-recover=all']);
  cp.execFileSync(bin);
  const file=path.join(dir,'small.rap');
  fs.writeFileSync(file,source.replace('50000','3'));
  const trace=cp.spawnSync(process.execPath,[require.resolve('../src/debug'),file,'[]','100','step'],{input:'\nc\n',encoding:'utf8'});
  assert.equal(trace.status,0);assert.match(trace.stderr,/i=2/);assert.equal(trace.stdout,'5\n');
  console.log('PASS closed, residue, evaluation limits, RTL, debugger and 64,000,064 bounded division checks');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
