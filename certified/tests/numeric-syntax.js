'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const R=require('../src/errors'),engine=require('../src/engine'),VM=require('../src/vm');
const safety=require('../src/safety'),emit=require('../src/emit');
const sample=fs.readFileSync(path.join(__dirname,'../../examples/numbers.rap'),'utf8');
const value=(s,a=[])=>{const r=R.run(s,a);assert.ok(r.ok,r.message);return r.value};
const reject=(s,code='SyntaxError')=>assert.equal(R.check(s).code,code,s);
const ordinary=s=>s.replace(/int\{([^}]+)\}/g,'int[$1]').replace(/: num\b/g,': number');
const runDemo=s=>{
  const lines=[];
  const out=R.run(s,[],{writeLine:x=>{lines.push(String(x));return true}});
  assert.equal(out.value,1n);
  assert.deepEqual(lines.filter(x=>/^(?:\d+|OverflowError)$/.test(x)),['2','260','4','255','255','OverflowError']);
  return lines;
};
assert.deepEqual(runDemo(sample),runDemo(ordinary(sample)));
assert.equal(R.check(sample).proofs.filter(s=>s.includes('Exact · Line')).length,3);
assert.equal(value('const a: num = 1 / 3\nconst b: number = 2 / 3\ndef f():\n    return exact(a + b)'),1n);
assert.equal(value('def f():\n    return 1 / 3 + 2 / 3'),0n);
assert.equal(value('def num(num):\n    return num + 1',[7]),8n);
assert.equal(value('from rust import u8 as num\nconst k: num = 255\ndef f():\n    return k + 1'),0n);
reject('def f(x: num):\n    return x');
reject('const a: num = 1 / 3\ndef f():\n    return a');
reject('const a: num = 1 / 3\ndef f():\n    return exact(a)','UnsupportedError');
reject('const a: num = 1 / 0\ndef f():\n    return 0','DivideByZeroError');

for(const bad of ['int{}','int{5}','int{=2}','int[1..2}','int{1..2]','int{1..2}{0..3}','text{0..9}'])
  reject('def f(x: '+bad+'):\n    return 0');
reject('def f(xs: int[]):\n    return xs{0}');
reject('def f(x: int{3..2}):\n    return x','RangeError');
reject('const t: int{1..2} = 3\ndef f():\n    return 0','RangeError');
const lines=[];
assert.equal(R.run('def f():\n    print("int{3}") # unmatched {\n    return 3',[],
  {writeLine:x=>{lines.push(x);return true}}).value,3n);
assert.deepEqual(lines,['int{3}']);

const ar='def f(x: int{0..9}) -> int{0..9}[=2]:\n    return [x, x]\ndef g():\n    return f(7)[1]';
assert.equal(value(ar),7n);
const input='def f(xs: int{0..9}[=4]):\n    return xs[2]';
assert.equal(value(input,[[9,2,5,7]]),5n);
assert.equal(R.run(input,[[10,2,5,7]]).code,'InvalidError');
assert.equal(R.run(input,[[9,2,5]]).ok,false);
assert.equal(value('const hi: int = 0xff\ndef f():\n    return int{-3..hi}.MAX - int{-3..hi}.MIN'),258n);
assert.equal(value('const k: wrap int{0..255} = 255\ndef f():\n    return k + 1'),0n);
const big='def f(x: int{-9_007_199_254_740_993..9_007_199_254_740_993}):\n    return x';
assert.equal(value(big,['9007199254740993']),9007199254740993n);
assert.equal(R.run(big,['9007199254740994']).code,'InvalidError');
assert.ok(R.certify(big,{scalar:true}).ok);
const strict='def f(x: int{0..255}):\n    return clamp int{0..255}(x+10)';
assert.equal(R.certify(strict,{scalar:true}).code,'ArithmeticPolicyError');
reject('def f(x: int{0..255}) -> fit int{0..255}:\n    return x + 10','RangeError');
assert.equal(value('def f(x: int{0..245}) -> fit int{0..255}:\n    return x + 10',[245]),255n);
const repair=safety.program('def f(x: int{0..10}) -> int{0..9}:\n    return x').repairs.find(r=>r.how==='result');
assert.match(repair.source,/Result\[int\{0\.\.9\}\]/);
assert.equal(R.run(repair.source,[10]).code,'OverflowError');
const checked='def f(x) -> Result[int]:\n    return int{0..255}(x)?';
assert.equal(value(checked,[255]),255n);
assert.equal(R.run(checked,[-1]).code,'UnderflowError');
assert.equal(R.run(checked,[256]).code,'OverflowError');

// Optional native check. Exercise the emitted word path and its exact fallback
// independently, including what happens to the output slot on invalid inputs.
function native(code,expected){
  const cp=require('node:child_process');
  const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'raptor-numbers-'));
  try{
    const source=`#define main generated_main
${code}
#undef main
int main(){
  const int64_t values[] = {${expected.join(',')}};
  for (long x=-513; x<=513; ++x) {
    int64_t out = -12345;
    bool ok = raptor_run_try(x, &out);
    auto exact = raptor_run_exact(Z(x));
    if (x < -512 || x > 512) {
      if (ok || exact || out != -12345) return 1;
    } else {
      if (!ok || !exact || out != values[x+512] || exact.value != out) return 2;
    }
  }
}`;
    fs.writeFileSync(path.join(dir,'check.cpp'),source);
    cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
      '-fsanitize-undefined-trap-on-error','check.cpp','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
    cp.execFileSync(path.join(dir,'check'));
  }finally{fs.rmSync(dir,{recursive:true,force:true})}
}

// Check both nonzero origins and negative remainders against independent arithmetic.
let cases=0;
for(const [lo,hi] of [[0,255],[-8,3],[1,12],[5,5]])for(const how of ['wrap','clamp']){
  const s='def f(x: int{-512..512}):\n    return '+how+' int{'+lo+'..'+hi+'}(x)';
  const f=engine.compile(s),width=hi-lo+1;
  const result=emit(s);
  assert.ok(result.ok,result.message);
  assert.equal(result.code,emit(ordinary(s)).code);
  const expected=[];
  for(let x=-512;x<=512;x++){
    const target=how==='wrap'?lo+((x-lo)%width+width)%width:Math.max(lo,Math.min(hi,x));
    assert.equal(VM.execute(f,[x]).value,BigInt(target),s+' for '+x);
    expected.push(target);cases++;
  }
  if(process.argv.includes('--native'))native(result.code,expected);
  for(const x of [-513,513])assert.equal(R.run(s,[x]).code,'InvalidError');
}
console.log('PASS exact constants, numeric policies, arrays, error handling and',cases,
  'boundary cases in',process.argv.includes('--native')?'VM and native code':'VM');
