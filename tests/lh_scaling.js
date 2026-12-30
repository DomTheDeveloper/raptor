'use strict';
// 24 vs 192 statements leaves room under the language's 256-line limit.
// Measure cumulative phases in a warm process. These are samples, not a
// complexity proof. Use --strict on an idle pinned core to enforce 9.5x.
const assert=require('node:assert/strict'),fs=require('node:fs');
const E=require('../certified/src/engine'),VM=require('../certified/src/vm');
const emit=require('../certified/src/emit');
const stages={
  tokens:E.inspect.tokens, parsed:E.inspect.parsed,
  checked:s=>E.compile(s,{optimize:false}), optimized:s=>E.compile(s),
  codegen:s=>{const x=emit(s);assert(x.ok,x.message);return x.code}
};
if(process.argv[2]==='--dump'){
  const src=fs.readFileSync(process.argv[3],'utf8');
  const dump=Object.fromEntries(Object.entries(stages).map(([name,fn])=>[name,fn(src)]));
  console.log(JSON.stringify(dump,(_,v)=>typeof v==='bigint'?String(v):
    v instanceof Map?Object.fromEntries(v):v instanceof Set?[...v]:v,2));
  process.exitCode=0;
}else{
  const source=(n,locals)=>'def work(a: int):\n    var x = a\n'+
    Array.from({length:n},(_,i)=>locals?'    let v'+i+' = a + '+i+'\n':'    x += a\n').join('')+
    '    return '+(locals?'v'+(n-1):'x')+'\n';
  const median=xs=>xs.sort((a,b)=>a-b)[Math.floor(xs.length/2)];
  let sink,failures=0;
  function measure(name,fn,inputs,rounds=11){
    const run=(index,count)=>{
      const arg=inputs[index],before=process.hrtime.bigint();
      for(let i=0;i<count;i++)sink=fn(arg);
      return Number(process.hrtime.bigint()-before)/count;
    };
    for(let i=0;i<25;i++){run(0,1);run(1,1)}
    const counts=[0,1].map(i=>Math.max(1,Math.min(4096,Math.ceil(8e6/run(i,4)))));
    const samples=[[],[]];
    for(let i=0;i<rounds;i++){
      for(const j of i%2?[0,1]:[1,0])samples[j].push(run(j,counts[j]));
    }
    const [a,b]=samples.map(median),ratio=b/a;
    assert.notEqual(sink,undefined);
    console.log(name,Math.round(a),Math.round(b),ratio.toFixed(2));
    return ratio;
  }
  console.log('stage median_ns_1x median_ns_8x ratio');
  const negative=measure('quadratic-control',n=>{
    let result=0;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)result=(result+(i^j))|0;
    return result;
  },[128,1024]);
  assert(negative>9.5,'timing control failed');
  for(const locals of [false,true]){
    const cases=[24,192].map(n=>source(n,locals));
    for(const [i,s] of cases.entries()){
      const n=[24,192][i],value=BigInt(locals?7+n-1:7*(1+n));
      for(const optimize of [false,true])assert.equal(VM.execute(E.compile(s,{optimize}),[7n]).value,value);
    }
    const rows={...stages,vm:program=>VM.execute(program,[7n]).value};
    for(const [name,fn] of Object.entries(rows)){
      const inputs=name==='vm'?cases.map(s=>E.compile(s)):cases;
      const ratio=measure((locals?'locals.':'updates.')+name,fn,inputs);
      if(ratio>9.5)failures++;
    }
  }
  console.log(failures+' sampled stages exceeded 9.5x');
  if(failures&&process.argv.includes('--strict'))process.exitCode=1;
}
