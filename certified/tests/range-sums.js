'use strict';
// node certified/tests/range-sums.js --native
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const os=require('node:os'),cp=require('node:child_process');
const R=require('../src/engine'),VM=require('../src/vm'),fast=require('../src/fast'),emit=require('../src/emit');
const main=expr=>'def calculate(n):\n    return '+expr;
const squares=main('sum(x*x for x in range(n))');
const even=main('sum(x*x for x in range(n) if x%2==0)');
const named='def even(x):\n    return x % 2 == 0\ndef square(x):\n    return x*x\n'+main('sum(map(square,filter(even,range(n))))');
const positive='def positive(x):\n    return x > 0\n'+main('sum(map(lambda x:x*x,filter(positive,range(n))))');
const million=fs.readFileSync(path.join(__dirname,'../../examples/range-sums.rap'),'utf8');
const answer=333332833333500000n;
let runs=0,native=0;
function folded(source){
 const fns=R.compile(source),f=fns.at(-1);
 assert.equal(f.rangeSum,true,source);
 assert.deepEqual(f.body.map(s=>s.k),['return']);
 assert.ok(f.proofs.some(p=>p.includes('finite differences')));
 return fns;
}
function compare(s,args){
 const opt=folded(s),ref=R.compile(s,{optimize:false});
 assert.ok(ref.at(-1).body.some(t=>t.k==='for'||t.k==='while'));
 for(const a of args){
  const expected=VM.execute(ref,a,{});
  assert.ok(expected.ok,s);
  assert.deepEqual(VM.execute(opt,a,{}),expected,s+' at '+a);
  runs++;
 }
}
const inputs=Array.from({length:71},(_,i)=>[i-33]);
for(const source of [
 squares,even,named,positive,main('sum(x for x in range(n))'),
 main('sum(x*x for x in range(n) if x>3)+7'),
 main('sum(x*x for x in range(10,n,-2) if x<=3)'),
 main('sum(x*x for x in range(10,n,-3) if 2*x+1<7)'),
 main('sum(x*x for x in range(-11,n,3) if x>=-5)'),
 main('sum(x*x for x in range(-11,n,3) if 0>=x)'),
 main('sum(7 for x in range(5,n,2))'),
 main('sum((x-2)**3 for x in range(-10,n,2))'),
 main('sum(x**4 - 9*x + 2 for x in range(11,n,-3))'),
 main('sum(x*x for x in range(-11,n,2) if x%4!=0)'),
 main('sum(x*x for x in range(-11,n,2) if x%4==0)'),
 main('sum(x*x for x in range(-10,n,2) if x%4==0)'),
 main('sum(x*x for x in range(13,n,-2) if (x+1)%3!=0)'),
 main('sum(map(lambda x:x*x,filter(lambda x:x%2==0,range(n))))'),
 main('reduce(lambda acc,x:acc+x*x,range(n),-3)'),
 'def sq(t):\n    return t*t\n'+main('sum(map(sq,range(n)))'),
 'def calc(n):\n    var total=5\n    for x in range(n):\n        total -= x*x\n    return total',
 ...Array.from({length:7},(_,i)=>main('sum(3*x**'+(i+2)+'-10 for x in range(n))'))
])compare(source,inputs);
for(const step of [3,-4]){
 const args=Array.from({length:200},(_,i)=>[(i*19)%49-27,(i*13)%67-35]);
 compare('def calc(a,b):\n    return sum((x+a)*(b-x) for x in range(a,b,'+step+'))',args);
}
const closed=n=>n<0n?0n:n*(n-1n)*(2n*n-1n)/6n;
assert.equal(folded(million).at(-1).body[0].e.v,answer);
assert.equal(R.run(million).value,answer);
assert.ok(R.certify(million).ok);
assert.equal(R.run(main('sum(x*x for x in range(2000000,0,-2))'),[0]).value,4n*closed(1000001n));
assert.equal(R.run(main('sum(x*x for x in range(1000000000))'),[0]).value,closed(1000000000n));
assert.equal(R.run(squares,[String(10n**80n)]).value,closed(10n**80n));
assert.equal(R.run(even,[String(10n**60n+1n)]).value,4n*closed(5n*10n**59n+1n));
for(const opt of [{optimize:false},{identities:false}])assert.equal(R.check(million,opt).code,'Budget');
for(const s of [
 main('sum(x%3 for x in range(100001))'),
 main('sum(x%3 for x in range(200003,1,-2))'),
 main('sum(x*x for x in range(1000000001))'),
 main('sum(x**9 for x in range(100001))'),
 'def f():\n    var total=1\n    for x in range(100001):\n        total *= x+1\n    return total'
])assert.equal(R.check(s).code,'Budget',s);
for(const expr of ['sum(x%5 for x in range(n))','sum(x**9 for x in range(n))',
 'sum(x for x in range(n) if x*x>3)','reduce(lambda a,x:a*x,range(n),1)']){
 assert.ok(!R.compile(main(expr)).at(-1).rangeSum);
}
const trace='def see(x):\n    print(x)\n    return x*x\n'+main('sum(map(see,range(n)))');
const out=[];
assert.equal(R.run(trace,[4],{writeLine:x=>{out.push(String(x));return true}}).value,14n);
assert.deepEqual(out,['0','1','2','3']);
assert.equal(R.check(main('sum(10 / x for x in range(1000000))')).ok,false);
for(const [policy,want] of [['wrap',44n],['clamp',255n]]){
 const src='def transform(x) -> '+policy+' byte:\n    return 300+x\n'+main('sum(map(transform,range(n)))');
 assert.equal(R.run(src,[1]).value,want);
 assert.ok(!R.compile(src).at(-1).rangeSum);
}

const normalized=s=>fast(folded(s)).split('// Range sum with bounded signed intermediates.').at(-1).replace(/\bw\d+\b/g,'w');
assert.equal(normalized(named),normalized(even));
assert.equal(R.run(named.replace('range(n)','range(1000000)'),[0]).value,4n*closed(500000n));
const cpp=fast(folded(million));
assert.ok(cpp.includes(String(answer)));
assert.doesNotMatch(cpp,/\b(for|while)\s*\(/);
for(const source of [squares,even]){
 const code=fast(folded(source));
 assert.match(code,/bounded signed intermediates/);
 assert.doesNotMatch(code,/\b(for|while)\s*\(/);
}
if(process.argv.includes('--native')){
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-sums-'));
 const compiler=process.env.CXX||'g++';
 const flags=['-std=c++17','-O3','-fsanitize=undefined','-fsanitize-undefined-trap-on-error'];
 try{
  const cases=[-9223372036854775808n,-1,0,1,2,3,10,1000000,1664510,1664511,3329020,3329021,
   9223372036854775807n,10n**60n].map(x=>[String(x)]);
  for(const [source,inputs] of [[million,[[]]],[squares,cases],[even,cases],[named,cases],[positive,cases],[
   main('sum(x*x - 2*x for x in range(13,n,-2) if (x+1)%3!=0)'),cases]]){
   const r=emit(source);
   assert.ok(r.ok&&r.fast,r.message);
   fs.writeFileSync(path.join(dir,'test.cpp'),r.code);
   cp.execFileSync(compiler,[...flags,'test.cpp','-lgmpxx','-lgmp','-o','test'],{cwd:dir});
   for(const args of inputs){
    const expected=R.run(source,args);
    assert.ok(expected.ok);
    const actual=cp.execFileSync(path.join(dir,'test'),args,{encoding:'utf8'});
    assert.equal(actual,expected.value+'\n',source+' '+args);
    native++;
   }
  }
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',runs,'differential VM checks,',native,'native results, fixed outputs, budget and effect checks');
