'use strict';
// Compare the inferred one-step graph to the exact VM, independently of
// graph minimization, table layout and the native or RTL backends.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const R=require('../src/engine'),VM=require('../src/vm'),discover=require('../src/orbitplan');
const read=name=>fs.readFileSync(path.join(__dirname,'../../examples/cycles',name+'.rap'),'utf8');
const plan=program=>discover(program.at(-1),program);
let programs=0,checks=0,refusals=0;
function compare(source,counts=[0,1,2,3,7]){
  const program=R.take(source),entry=program.at(-1),g=plan(program);
  assert(g,source);
  const counter=entry.params.find(p=>p.name===g.count),seed=entry.params.find(p=>p.name===g.seed);
  assert(counter&&seed&&counter!==seed);
  assert.equal(g.limit,String(counter.domain[1]));
  assert.equal(g.next.length,Number(seed.domain[1])+1);
  assert.equal(g.weight.length,g.next.length);
  for(let i=0;i<g.next.length;i++){
    assert(Number.isInteger(g.next[i])&&g.next[i]>=0&&g.next[i]<g.next.length);
    assert.equal(typeof g.weight[i],'string');
    if(g.result==='state')assert.equal(g.weight[i],String(g.next[i]-i));
    for(const n of counts){
      const args=entry.params.map(p=>p===counter?n:i);
      const expected=VM.execute(program,args);
      assert(expected.ok);
      let total=g.result==='state'?BigInt(i):0n,x=i;
      for(let j=0;j<n;j++){
        total+=BigInt(g.weight[x]);
        x=g.next[x];
      }
      assert.equal(total,expected.value,source+'\ninputs '+args);
      checks++;
    }
  }
  programs++;
  return g;
}

const loop=compare(read('orbit-loop')),tail=compare(read('orbit-tail'));
assert.deepEqual(tail.next,loop.next);
assert.deepEqual(tail.weight,loop.weight);
assert.equal(loop.result,'sum');
assert.equal(loop.recursive,false);
assert.equal(tail.recursive,true);
assert.deepEqual(tail.helpers,['walk','scramble']);
assert.equal(loop.weight[0],'-500');
assert.equal(loop.weight[1008],'508');
assert.equal(compare(read('chain')).result,'state');
assert.equal(compare(read('rotor')).weight[42],'766');

const small=`def tally(n: int[0..300], seed: int[0..16]):
    x = seed
    score = 0
    for tick in range(n):
        score += x - 9
        x = (x*x + 11) % 17
    return score
`;
const update=text=>small.replace('score += x - 9',text);
const scratch=text=>update(text).replace('score = 0','score = 0\n    tmp = 0');
compare(scratch('tmp = x - 9\n        score -= tmp'));
compare(update('if x == 4:\n            score += 1\n        elif x == 6:\n            score -= 1'));
compare(update('score += 1\n        score -= x'));
compare(`def step(x):
    y = x
    z = 1
    while y > 0:
        z = (z*3 + y) % 17
        y -= 1
    return z

def weight(x):
    z = x - 9
    return z % 5 + z / 3 - bits(z) + sbits(z)

`+update('score += weight(x)').replace('(x*x + 11) % 17','step(x)'));
compare(read('orbit-tail').replaceAll('1008','16').replaceAll('1009','17')
  .replace('scramble(x):','scramble(x: int[0..16]):')
  .replace('walk(n, x, score):','walk(n, x: int[0..16], score):')
  .replace('return walk(count, seed, 0)','initial = 0\n    return walk(count, seed, initial)'));
compare(`def visit(n: int[0..300], x: int[0..16]):
    if n <= 0:
        return 0
    return x + visit(n-1, (x+7) % 17)
`);
for(const [start,test,op] of [['n','tick >= 1','-'],['n','0 < tick','-'],['1','n >= tick','+']]){
  compare(small.replace('for tick in range(n):','tick = '+start+'\n    while '+test+':')
    .replace('    return score','        tick '+op+'= 1\n    return score'),[0,1,2,17,300]);
}
const maxCount=small.replace('300','9223372036854775807');
compare(maxCount.replace('score += x - 9','score += 1').replace('0..16','0..4095'),[0,1,2]);

function reject(program){
  assert.equal(plan(program),null);
  refusals++;
}
for(const source of [
  read('double'),read('meter'),read('bounce'),read('rabbits'),
  small.replace('int[0..300]','int'),small.replace('0..16','0..4096'),small.replace('0..16','-1..16'),
  small.replace('x*x + 11','x * 9223372036854775807 + 5'),
  small.replace('% 17','% 100'),small.replace('score = 0','score = 1'),
  maxCount.replace('score += x - 9','score += 2'),
  update('score += 9223372036854775807\n        score -= 9223372036854775806'),
  update('print(x)'),update('score += n'),update('score += tick'),update('score += seed'),
  update('if score == 0:\n            score += 1'),update('score = score*x'),
  update('if tick == 0:\n            score += 1'),update('if x == 16:\n            return 8'),
  update('score += x\n        x = (x + score) % 17'),
  scratch('score += tmp\n        tmp = x'),
  scratch('if x != 16:\n            tmp = x\n        score += tmp'),
  read('orbit-tail').replace('walk(count, seed, 0)','walk(count, seed, 9)')
])reject(R.take(source));

for(const mutate of [
  f=>f.externalIO=true,f=>f.service=true,f=>f.requires=[{}],f=>f.mode='open',
  f=>f.body[0].domain=[0n,4n],f=>f.body[1].e.wraps=true,
  f=>f.body.at(-2).body[0].e.check=true,
  f=>f.body.at(-2).body.at(-1).e.b.v=2n,
  f=>f.body.at(-2).body[1].e.b.v=0n
]){
  const program=R.take(small);
  mutate(program.at(-1));
  reject(program);
}
const helpers=R.take(read('orbit-tail'));
helpers[0].params[0].domain=[0n,1007n];
reject(helpers);
console.log('PASS',programs,'programs,',checks,'exact VM comparisons,',refusals,'refusals');
