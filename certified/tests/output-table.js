'use strict';
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const assert=require('node:assert/strict'),cp=require('node:child_process');
const R=require('../src/engine'),capture=require('../src/static-output');
const small=require('../src/standalone'),general=require('../src/emit');
const read=p=>fs.readFileSync(path.join(__dirname,'../..',p),'utf8');
const example=n=>read('examples/'+(n==='Fizz'?'':'automatic/')+n+'.rap');
const proof=read('proofs/structure/FizzPrefix.lean');
const [payload,ends]=['blob','ends'].map(k=>JSON.parse(proof.match(new RegExp('^def '+k+' .*? := (.*)$','m'))[1]));
const table=capture.family(R.take(example('fizz-range')));
const bytes=Buffer.from([...table.data.matchAll(/\\x(..)/g)].map(m=>parseInt(m[1],16)));
assert.equal(bytes.toString(),payload);
assert.deepEqual(JSON.parse('['+table.data.match(/answerLength\[\] = \{(.*?)\}/)[1]+']'),ends);
assert(table.frozen.shared_prefix);
assert.deepEqual([table.frozen.cases,table.frozen.bytes,table.frozen.unpacked_bytes],[129,545,33981]);
assert.equal(ends[100],413);
const bounded=R.take(example('fizz-range'));
for(const patch of [{service:true},{risky:true},{mode:'may'},{externalIO:true},{requires:[{}]}])
  assert.equal(capture.family([{...bounded[0],...patch}]),null);
for(const src of [
  example('products').replace('1..16','1..17'),
  example('fizz-range').replace('0..128','0..255'),
  'def f(n: int[0..1]):\n    for i in range(50000):\n        print("wide")',
  'def f(n: int[0..1]):\n    x = 2\n    for i in range(30):\n        x = x*x\n    return x'])
  assert.equal(capture.family(R.take(src)),null);
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-family-')),exe=path.join(tmp,'out');
let checks=0;
function check(args,stdout,error){
  const r=cp.spawnSync(exe,args.map(String),{encoding:'utf8',timeout:5000});
  assert.deepEqual([r.status,r.stdout,r.stderr],[error?1:0,stdout,error?error+'\n':''],JSON.stringify(args));
  checks++;
}
function build(name){
  const src=example(name);
  const o=small(src,true)||general(src);
  assert(o.ok&&o.frozen,name);
  const flags=o.linuxCLI?['-nostdlib','-static','-fno-stack-protector']:[];
  cp.execFileSync(process.env.CXX||'g++',['-O3','-std=c++17',...flags,'-x','c++','-','-o',exe,
    ...(o.standalone?[]:['-lgmpxx','-lgmp'])],{input:o.code});
  return o.frozen;
}
try{
  assert.equal(build('invoice').cases,256);
  for(let n=0;n<32;n++)for(let rush=0;rush<=1;rush++)for(let zone=0;zone<4;zone++){
    const price=25*n+10*Math.min(10,n)+15*Math.min(20,n)+250*rush+75*zone;
    check([n,rush,zone],'Total in cents\n'+price+'\n');
  }
  check([0,0,4],'','InvalidError');
  check([32,0,'x'],'','NumberFormatError');
  check(['9223372036854775807',0,0],'','InvalidError');
  check(['9223372036854775808',0,0],'','InvalidError');
  check([1,0],'','ArityError');
  check(['-0','+001',0],'Total in cents\n250\n');
  assert.equal(build('branching').memo_hits,398);
  const ways=[1,1];
  for(let n=0;n<=200;n++){
    if(n>=2)ways.push(ways[n-1]+ways[Math.floor(n/2)]);
    check([n],ways[n]+'\n');
  }
  assert.equal(ways[200],3694786);
  assert.equal(build('calibrate').calls[0].value,'11968');
  for(const n of [0,1,2048,65535])check([n],(11968+5*n)+'\n');
  check([65536],'','InvalidError');
  assert.deepEqual(build('shipment').calls.map(c=>c.value),['7','660']);
  check([25],'710\n');
  assert.equal(build('fizz-range').partial,false);
  for(let n=0;n<=128;n++)check([n],payload.slice(0,ends[n]));
  check([129],'','InvalidError');
  assert.equal(build('Fizz').partial,true);
  for(const n of [0,1,15,100,128,129,1024]){
    let s='';
    for(let i=1;i<=n;i++)s+=((i%3?'':'Fizz')+(i%5?'':'Buzz')||String(i))+'\n';
    check([n],s);
  }
  check([-1],'','InvalidError');
  console.log('PASS Lean payload and lengths, packed tables, memoization, nested calls, limits and '+checks+' native cases');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
