'use strict';
// Check generator decisions, every table value, perturbed loops and VM edges.
const standalone=require('../certified/src/standalone');
const engine=require('../certified/src/engine'),vm=require('../certified/src/vm');
function assert(x,why){if (!x)throw Error(why);}
let checked=0;
for(const [power,upper,trips] of [[2,1001,10],[3,101,7],[4,32,5],[5,16,4],[6,11,4]]){
  const term=Array(power).fill('pivot').join(' * ');
  const source=`halt def boundary(value: int[0..1000000]) -> int:
    var left = 0
    var right = ${upper}
    var remaining = ${trips}
    while remaining > 0:
        var pivot = (left + right) / 2
        if ${term} <= value:
            left = pivot
        else:
            right = pivot
        remaining -= 1
    return left
`;
  const code=standalone(source)?.code;
  assert(code?.includes('powerBase'),source);
  const table=code.match(/powerBase\[\] = \{([^}]+)\}/)[1].split(',').map(Number);
  const bits=Number(code.match(/bitCount > (\d+)/)[1]);
  const stride=Number(code.match(/drop \* (\d+)u/)[1]);
  let reference=0;
  const ast=engine.take(source);
  for(let x=0;x<=1000000;x++){
    while((reference+1)**power<=x)reference++;
    const drop=Math.max(0,32-Math.clz32(x|1)-bits);
    const base=table[(x>>>drop)+drop*stride];
    const result=base+Number((base+1)**power<=x);
    assert(result===reference,x);
    checked++;
    if(x<=3||x===1000000||x%32767===0){
      const answer=vm.execute(ast,[BigInt(x)]);
      assert(answer.ok&&answer.value===BigInt(reference),x);
    }
  }
  for(const other of [source.replace(' <= value',' < value'),
                      source.replace(' / 2',' / 3'),
                      source.replace('remaining = '+trips,'remaining = 1'),
                      source.replace('right = '+upper,'right = 2'),
                      source.replace('return left','return right'),
                      source.replace('left = pivot','left = pivot + 1')]){
    assert(!standalone(other)?.code.includes('powerBase'),other);
  }
}
console.log(checked+' power search inputs and 30 refusal checks passed');
