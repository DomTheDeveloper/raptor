'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const cp=require('node:child_process'),crypto=require('node:crypto');
const R=require('../src/engine'),capture=require('../src/static-output'),emit=require('../src/standalone');
const read=p=>fs.readFileSync(path.join(__dirname,'../..',p),'utf8');
const source=read('examples/automatic/fizz100.rap'),dynamic=read('examples/Fizz.rap');
const fixed=dynamic.replace('fizzbuzz(n)','fizzbuzz(n: int[100..100])');
const oracle=n=>Array.from({length:n},(_,j)=>((j+1)%3?'':'Fizz')+((j+1)%5?'':'Buzz')||String(j+1)).join('\n')+'\n';
const expected=oracle(100),digest=s=>crypto.createHash('sha256').update(s).digest('hex');
assert.equal(expected.length,413);
const proof=read('proofs/structure/StaticOutput.lean');
assert.equal(JSON.parse(proof.match(/^def actual : String := (".*")$/m)[1]),expected);
for(const n of [1,2,3,5,15,16,37,99,100,101,127,1000]){
 const f=capture(R.take(source.replace('100',String(n)).replace('fizzbuzz','sequence')));
 assert.equal(f.frozen.sha256,digest(oracle(n)));
 assert.equal(f.frozen.records,n);
}
for(const s of [dynamic,dynamic.replace('fizzbuzz(n)','fizzbuzz(n: int[99..100])'),
 'def foo():\n    return 7',
 'def foo():\n    i=0\n    while i < 65536:\n        print("abc")\n        i+=1',
 'def foo():\n    i=0\n    while i < 400000:\n        i+=1\n    print(i)',
 'def foo():\n    x = 2\n    for i in range(30):\n        x = x*x\n    print(x)']){
 assert.equal(capture(R.take(s)),null,s);
}
for(const patch of [{service:true},{risky:true},{mode:'may'},{externalIO:true},{deep:true}]){
 const f=R.take(source);
 assert.equal(capture([{...f[0],...patch}]),null);
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-output-'));
const binaries=Array.from(new Set([false,...(process.platform==='linux'&&process.arch==='x64'?[true]:[])]));
const tests=[
 [source,[],expected],
 [fixed,['+00100'],expected],
 ['def main():\n    print("Hello")\n    print("")\n    return 0-7',[],'Hello\n\n-7\n'],
 ['def main(a: int[0..0], b: int[7..7]):\n    print(a)\n    print(b)',['-0','+7'],'0\n7\n'],
 ['def main():\n    for i in range(5):\n        print(i)',[],'0\n1\n2\n3\n4\n']
];
try{
 const exe=path.join(tmp,'out');
 function check(args,want='',error=''){
   const r=cp.spawnSync(exe,args,{encoding:'utf8',timeout:10000});
   assert.deepEqual([r.status,r.stdout,r.stderr],[error?1:0,want,error?error+'\n':''],JSON.stringify(args));
 }
 for(const linux of binaries)for(const [program,args,want] of tests){
   const o=emit(program,linux);
   assert.equal(o.frozen.kind,'stdout');
   assert.equal(o.frozen.sha256,digest(want));
   assert.equal(o.frozen.bytes,Buffer.byteLength(want));
   assert(!o.code.includes('mpz_'));
   if(linux)assert(o.code.includes('send_bytes(1,answer,sizeof(answer)-1)'));
   cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3',...(linux?['-nostdlib','-static','-fno-stack-protector']:[]),'-x','c++','-','-o',exe],{input:o.code});
   check(args,want);check([...args,'1'],'','ArityError');
   if(program===fixed){
     check(['99'],'','InvalidError'); check(['101'],'','InvalidError');
     check(['-100'],'','InvalidError');check(['100x'],'','NumberFormatError');
     check(['1'.repeat(128)],'','InvalidError');
   }
   if(args.length===2)check(['3','bad'],'','NumberFormatError');
   if(fs.existsSync('/dev/full')){
     const fd=fs.openSync('/dev/full','w');
     try{
       const r=cp.spawnSync(exe,args,{stdio:['ignore',fd,'pipe'],encoding:'utf8'});
       assert.deepEqual([r.status,r.stderr],[1,'WriteError\n']);
     }finally{fs.closeSync(fd)}
   }
 }
 console.log('PASS output capture, 12 FizzBuzz limits, Lean bytes, runtime guards, negative cases, budgets and '+tests.length*binaries.length+' native programs.');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
