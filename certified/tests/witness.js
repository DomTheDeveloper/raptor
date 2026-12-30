'use strict';
const assert=require('node:assert/strict');
const R=require('../src/engine'), VM=require('../src/vm'), witness=require('../src/witness');
function fail(code,line,message){throw Object.assign(Error(message),{code,line})}
const fn=source=>R.compile(source,{machine:false}).at(-1);
const program=(params,contract='')=>'def accept('+params+'):\n'+
  (contract?'    require '+contract+'\n':'')+'    return 7\n';
function accept(params,contract){
  const f=fn(program(params,contract)),found=witness(f,fail);
  assert.deepEqual(found,witness(f,fail));
  assert.equal(VM.execute([f],f.params.map(p=>found[p.name])).value,7n);
  return found;
}
function reject(params,contract,code,line=2){
  const f=fn(program(params,contract));
  assert.throws(()=>witness(f,fail),e=>e.code===code&&e.line===line);
}

assert.deepEqual(accept(''),{});
assert.deepEqual(accept('x: nonzero int, y: u8'),{x:'1',y:'0'});
assert.deepEqual(accept('x','x <= -9007199254740993123456'),{x:'-9007199254740993123456'});
assert.deepEqual(accept('x: int[-4..0], y: int[8..10]','x*y == -27'),{x:'-3',y:'9'});
assert.deepEqual(accept('x: int[1..10]','x > 3 and x < 5'),{x:'4'});
assert.deepEqual(accept('x, y','x + y == 9007199254740993123456789'),{x:'0',y:'9007199254740993123456789'});
accept('a, b','a < b and a*b < 0');
const bit='a: int[0..1], b: int[0..1]';
reject(bit,'a != 0 and a != 1','EmptyDomain');
reject(bit,'a < b and b < a','EmptyDomain');
reject('x: int[-10..10], y','x*x < 0','EmptyDomain');
reject('x','x*x == 1369','WitnessUnknown'); // 37 is valid but outside the candidate set.
reject('x: text','','WitnessUnsupported',1);
reject('x: int[]','','WitnessUnsupported',1);
reject('x: wrap u8','','WitnessUnsupported',1);
const f=fn(program('a: int[0..100], b: int[0..100]','a < b'));
const probeOnly={...f,get body(){throw Error('user body was inspected')}};
witness(probeOnly,fail);
assert.throws(()=>witness({...f,requires:[{line:3,e:{k:'call'}}]},fail),
  e=>e.code==='WitnessUnsupported'&&e.line===3);

for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++){
  const h=fn(program('x: int[-2..2], y: int[-2..2]','x*y == '+x+' and x-y == '+y));
  const answers=[];
  for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)
    if(VM.execute([h],[a,b]).ok)answers.push({x:String(a),y:String(b)});
  if(answers.length)assert.ok(answers.some(r=>JSON.stringify(r)===JSON.stringify(witness(h,fail))));
  else assert.throws(()=>witness(h,fail),e=>e.code==='EmptyDomain');
}
console.log('PASS scalar contract witnesses and 81 exhaustive VM cross-checks');
