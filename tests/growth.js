'use strict';
// node tests/growth.js [--lean] [--native]
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {execFileSync,spawnSync}=require('node:child_process');
const R=require('../certified/src/engine'), VM=require('../certified/src/vm');
const emit=require('../certified/src/emit'), {certificate}=require('../certified/src/prove-growth');
const tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'growth-'));
const lean=process.env.LEAN||'lean', doLean=process.argv.includes('--lean');
const doNative=process.argv.includes('--native'), binary=path.join(tmp,'native');
let batch='',cases=0,vm=0,native=0;
function check(src,capacity,rows) {
  const fns=R.compile(src);
  const {source,summary}=certificate(src);
  assert.equal(summary[0].lists.reduce((n,p)=>n+p.slots,0),capacity,src);
  const label='namespace Function0';
  batch+=(cases?source.slice(source.indexOf(label)):source).replaceAll('Function0','Test'+cases);
  cases++;
  if(doNative) {
    const out=emit(src);
    assert(out.ok,out.message);
    fs.writeFileSync(binary+'.cpp',out.code);
    execFileSync('g++',['-std=c++17','-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all',
      '-fno-omit-frame-pointer','-no-pie',binary+'.cpp','-o',binary,'-pthread','-lgmpxx','-lgmp']);
  }
  for(const [args,want] of rows) {
    const r=VM.execute(fns,args);
    assert.equal(r.ok,true,JSON.stringify(r,(_,v)=>typeof v==='bigint'?String(v):v));
    assert.equal(r.value,BigInt(want),src);
    assert(r.value<=BigInt(capacity));
    vm++;
    if(doNative){
      const text=execFileSync(binary,args.map(a=>Array.isArray(a)?JSON.stringify(a):String(a)),{encoding:'utf8'}).trim();
      assert.equal(text,String(want),src);
      native++;
    }
  }
}
function loop(range,capacity,expected,opt={}) {
  const lines=[...opt.before||[], 'var a = []','for i in range('+range+'):',
    ...(opt.inside||['    a.append(i)']),'return len(a)'];
  const src='halt def demo(n: '+(opt.type||'int[0..100]')+') -> int:\n    '+lines.join('\n    ')+'\n';
  check(src,capacity,(opt.inputs||[0,1,2,7,23,99,100]).map(x=>[[x],expected(x)]));
}
try {
  loop('2*n+3',203,n=>2*n+3);
  loop('n**2',10000,n=>n*n);
  loop('n*n',100,n=>n*n,{type:'int[-5..10]',inputs:[-5,-1,0,4,10]});
  loop('(n+7)/8',13,n=>Math.ceil(n/8));
  loop('n%7',6,n=>n%7);
  loop('n, n+5',5,()=>5,{type:'int',inputs:[-3n,0n,1n<<110n]});
  loop('2*n, 2*n+3',3,()=>3,{type:'int',inputs:[-(1n<<110n),0n,1n<<110n]});
  loop('n, 0, -2',50,n=>Math.ceil(n/2));
  loop('0, 2*n+1, 2',101,n=>n+1);
  loop('min(n, 500)',500,n=>Math.max(0,Math.min(n,500)),{type:'int',inputs:[-1,1,499,500,501]});
  loop('n',9900,n=>n*(n-1)/2,{inside:['    for j in range(i):','        a.append(i+j)']});
  loop('n',300,n=>n,{type:'int',before:['require n >= 0 and n <= 300']});
  loop('n',100,n=>Math.ceil(n/2),{inside:['    if i % 2 == 0:','        a.append(i)']});
  loop('n*(n+1)/2',5050,n=>n*(n+1)/2);
  loop('max(0, 100-n)',100,n=>100-n);
  loop('n+3, n+2',1,()=>0);
  loop('0, 10, 2',5,()=>5);
  loop('k',301,n=>3*n+1,{before:['let k = 3*n+1']});
  loop('(n+1)*(n+3)',10403,n=>(n+1)*(n+3));
  check('halt def demo(xs: int[]) -> int:\n    var a = []\n    for i in range(len(xs)+1):\n        a.append(i)\n    return len(a)\n',
    1000001,[[[[]],1],[[[1,2,3]],4]]);
  check(fs.readFileSync(path.join(__dirname,'../examples/expressions.rap'),'utf8'),1206,
    [[[0,0],6],[[4,3],18],[[100,12],1206]]);
  check(fs.readFileSync(path.join(__dirname,'../examples/five-lists.rap'),'utf8'),1505,
    [[[0],5],[[1],20],[[100],1505]]);
  check('halt def copies(n: int[0..100]) -> int:\n    var a = []\n    for i in range(2*n+3):\n        a.append(i)\n    var b = a\n    b.append(42)\n    return len(a) + len(b)\n',
    407,[[[0],7],[[5],27],[[100],407]]);
  const bad='halt def d(n: int[0..100]) -> int:\n    list a: int[202] = []\n    for i in range(2*n+3):\n        a.append(i)\n    return len(a)\n';
  assert.equal(R.check(bad,{machine:false}).code,'Capacity');
  assert.equal(R.check(bad.replace('list a: int[202]','var a').replace('len(a)','a[2*n+3]'),{machine:false}).code,'OutOfBounds');
  assert.equal(R.check(bad.replace('list a: int[202]','var a').replace('2*n+3','n/0'),{machine:false}).code,'DivideByZero');
  assert.throws(()=>certificate('halt def d() -> int:\n    return 1\n'),/No supported/);
  if(doLean) {
    const file=path.join(tmp,'Test.lean');
    fs.writeFileSync(file,batch);
    const ok=spawnSync(lean,[file],{encoding:'utf8'});
    assert.equal(ok.status,0,ok.stdout+ok.stderr);
    const altered=batch.replace('k ≤ 203 := by','k ≤ 202 := by');
    assert.notEqual(altered,batch);
    fs.writeFileSync(file,altered);
    const bad=spawnSync(lean,[file],{encoding:'utf8'});
    assert.notEqual(bad.status,0);
    assert.match(bad.stdout,/omega|unsolved goals|tactic/i);
  }
  console.log({cases,vm,native,lean:doLean,mutationRejected:doLean});
} finally {fs.rmSync(tmp,{recursive:true,force:true});}
