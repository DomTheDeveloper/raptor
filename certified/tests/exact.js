'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const R=require('../src/errors'),E=require('../src/engine'),VM=require('../src/vm'),emit=require('../src/emit');
const {verify}=require('../src/identities');
const check=(expr,want=1n)=>{
 const src='def f():\n    return exact('+expr+')\n',r=R.run(src);
 assert.equal(r.value,want,expr+' '+r.message);
};
const error=(src,tag)=>{
 const r=R.check(src);assert.equal(r.code,tag+'Error',src+' '+r.message);assert.ok(r.line>0);
 assert.equal(emit(src).ok,false,src);
};
const bad=(expr,tag)=>error('def f(x):\n    return exact('+expr+')',tag);
const sample=fs.readFileSync(path.join(__dirname,'../../examples/exact-math.rap'),'utf8');
const f=E.compile(sample)[0];
assert.equal(f.body.length,1);
assert.equal(f.body[0].e.v,1n);
assert.equal(f.proofs.filter(t=>t.startsWith('Exact')).length,8);
assert.ok(emit(sample).ok);
assert.equal(R.certify(sample).ok,true);
for(const exp of [
 '1/3 + 2/3','-2**2 + 5','(1/4)**2 * 16','0.1 + 0.2 == 0.3',
 '0.3 - 0.2 - 0.1 == 0','9007199254740993.0 > 9007199254740992',
 '1.000000000000000000000000000000000000000001 > 1',
 'sqrt(0) == 0','sqrt(98) / sqrt(2) == 7','sqrt(12)/sqrt(27) == 2/3',
 'sqrt(2/3) * sqrt(6) == 2','(sqrt(2)+sqrt(3))**2 == 5+2*sqrt(6)',
 '1/(1-sqrt(2)) < 0','sqrt(2)+sqrt(3) != sqrt(5)',
 'pi > 3.14159265358979323846264338327950288419716939937510',
 'pi < 3.14159265358979323846264338327950288419716939937511',
 'pi * sqrt(8) == sqrt(2)*pi*2','pi**2 < 10','pi**2 != 10',
 'exp(0)','exp(sqrt(2))*exp(-sqrt(2))','exp(1/3)**3==exp(1)',
 'exp(1/(1+sqrt(2)))==exp(sqrt(2)-1)',
 'exp(sqrt(2))+exp(sqrt(3))!=exp(sqrt(2)+sqrt(3))',
 'log(exp(sqrt(8))) == 2*sqrt(2)','log(1) == 0',
 '((1+exp(1))**2) == 1+2*exp(1)+exp(2)'
])check(exp);
check('sqrt(2)>sqrt(3)',0n);check('pi == 22/7',0n);
check('0.1 + 0.2 != 0.3',0n);
for(const e of ['1/0','0*(1/0)','1/(sqrt(8)-2*sqrt(2))','1/(exp(2)-exp(1)**2)','1/(pi-pi)','(1/0)**0'])bad(e,'DivideByZero');
bad('sqrt(-1)','NegativeRoot');
error('def f(pi):\n    return exact(pi > 3)','Unsupported');
error('def f():\n    pi = 1\n    return exact(pi > 3)','Unsupported');
assert.equal(R.run('const pi: number = 3\ndef f():\n    return exact(pi)').value,3n);
assert.equal(R.check('def f(n):\n    while n != 0:\n        pass\n    return 1',{machine:false}).code,'UnboundedError');
for(const e of ['x-x','1/3','sqrt(2)','sqrt(pi)','exp(exp(1))','log(0)','pi+exp(1)','exp(1)>2','read_byte()'])bad(e,'Unsupported');
bad('2**65','Budget');bad('('+ '('.repeat(50)+'1'+')'.repeat(50)+')','Budget');
error('def f():\n    assert exact(1/3 == 0)\n    return 1','Assertion');
error('def f(x):\n    return (x / x) - (x / x)','DivideByZero');
error('def f(xs):\n    return xs[0]-xs[0]','OutOfBounds');
error('def f(n):\n    return missing*0 + n','Name');
error('def f(x: u8) -> u8:\n    return x+x','Range');
assert.equal(R.run('def exact(x):\n    return x+2\ndef main():\n    return exact(5)').value,7n);
assert.equal(R.run('def f():\n    return 1/3 + 2/3').value,0n);
assert.equal(R.run('def f(x):\n    return x/3*3-x',[-10]).value,1n);
assert.equal(R.run('def f():\n    return exact(1/3+2/3)').value,1n);
const tr=(k,v)=>k==='num'?{k,v:BigInt(v)}:{k,name:v};
const n=v=>tr('num',v),x=tr('name','x'),op=(op,a,b)=>({k:'binary',op,a,b});
const mul=(a,b)=>op('*',a,b);
assert.equal(verify(mul(x,op('-',x,n(1))),n(0)),false); // agrees at 0 and 1, fails at 2
assert.equal(verify(mul(op('/',x,n(3)),n(3)),x),false);
assert.equal(verify(op('/',mul(x,n(3)),n(3)),x),2);
assert.equal(verify(op('-',x,x),n(0)),2);
assert.equal(verify(op('-',x,x),n(1)),false);
assert.equal(verify({...x,wraps:true},x),false);
assert.equal(verify({k:'call',name:'g',args:[]},n(0)),false);
let tested=0;
const corpus=[
 '(x+y)*(x-y)-x*x+y*y+x','(x+y)*(x+y)-x*x-y*y','(x*6+y*3)/3-x',
 '(x+y)*(x+y) + (x-y)*(x-y)','(x+y)*(x+y) - 2*x*x + (x-y)*(x-y)',
 '(x+1)*(y+1)-(x-1)*(y-1)','(x+y)*(x+y)-(x-y)*(x-y)',
 '(x+y)*(x-y) == x*x-y*y','(x+y)*(x-y) < x*x-y*y+1',
 '(x+y)*(x-y) >= x*x-y*y+1','(x+y)*(x-y) != x*x-y*y',
 'x*x+2*x*y+y*y - (x+y)*(x+y) + 100','(y*x*12-6*x)/6 - 2*x*y',
 '3*(x-y)+3*y-3*x+5', 'x*x-x*x+2*x-2*y'
];
const inputs=[-(1n<<1024n),-(1n<<64n),-255n,-5n,-1n,0n,1n,2n,8n,255n,1n<<63n,1n<<128n,(1n<<4096n)-1n];
for(const e of corpus){
 const src='def f(x,y):\n    return '+e;
 const a=E.compile(src,{identities:false}),b=E.compile(src);
 assert.ok(b[0].proofs.some(p=>p.startsWith('Identity')),e);
 for(const x of inputs)for(const y of inputs){
  const expected=VM.execute(a,[x,y]);assert.ok(expected.ok);
  assert.deepEqual(VM.execute(b,[x,y]),expected,e);tested++;
 }
}
// Mix cancellations with expressions that must retain truncating division.
// Compare all generated functions, including those the optimizer leaves alone.
let seed=9242;
function random(n){
 seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 return (seed>>>8)%n;
}
function generate(depth){
 if(!depth||!random(6))return ['x','y','x','y','0','1','2','3','5','8','19','137'][random(12)];
 if(!random(6))return '('+generate(depth-1)+'/'+(2+random(4))+')';
 return '('+generate(depth-1)+['+','-','*'][random(3)]+generate(depth-1)+')';
}
let rewritten=0;
for(let k=0;k<800;k++){
 const a=generate(3),b=generate(2),c=generate(2);
 const form=[a+'+'+b+'-'+a,'('+a+'*'+b+'-'+b+'*'+a+')+'+c,
  a+'*'+b+'+'+a+'*'+c+'-'+a+'*('+b+'+'+c+')',
  '(('+a+'*4+'+b+'*8)/4)-'+a,a+'-'+b+'<'+a+'-'+c,generate(4)][random(6)];
 const src='def f(x, y):\n    return '+form;
 const original=E.compile(src,{identities:false}),optimized=E.compile(src);
 if(optimized[0].proofs.some(p=>p.startsWith('Identity')))rewritten++;
 for(let j=0;j<20;j++){
  const args=[0,1].map(()=>BigInt(random(231)-115)*(1n<<BigInt(random(140)))-BigInt(random(19)));
  const expected=VM.execute(original,args);assert.ok(expected.ok);
  assert.deepEqual(VM.execute(optimized,args),expected,src+' on '+args);tested++;
 }
}
assert.ok(rewritten>0&&rewritten<800);
for(const policy of ['wrap','clamp']){
 const src='def f(x: '+policy+' u8) -> '+policy+' u8:\n    return (x+x)-x';
 const compiled=E.compile(src);
 assert.equal(compiled[0].proofs.some(p=>p.startsWith('Identity')),false);
 assert.equal(VM.execute(compiled,[200n]).value,policy==='wrap'?200n:55n);
}
// Every reduced rational pair is compared by an independent cross-product oracle.
let pairs=0;
for(let i=-6;i<=6;i++)for(let j=1;j<=6;j++)for(let k=-3;k<=3;k++)for(let m=1;m<=4;m++){
 const cmp=['==','!=','<=','<','>=','>'][pairs++%6],d=i*m-k*j;
 const expected={'==':d===0,'!=':d!==0,'<':d<0,'<=':d<=0,'>':d>0,'>=':d>=0}[cmp];
 check(i+'/'+j+' '+cmp+' '+k+'/'+m,BigInt(expected));
}
console.log('PASS',tested,'optimized versus original integer evaluations,',pairs,'rational comparisons, closed identities, proof replay and rejection checks.');
