'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const R=require('../src/errors'),Smart=require('../src/smart');
const length=(type,requirement='')=>'def count(xs: '+type+'):\n'+
  (requirement?'    require len(xs) '+requirement+'\n':'')+'    return len(xs)';
const run=(s,a=[],v)=>assert.deepEqual(R.run(s,a),{ok:true,value:BigInt(v)},s);
const refuse=(s,code='SyntaxError')=>assert.equal(R.check(s).code,code,s);
const program=fs.readFileSync(path.join(__dirname,'../../examples/lengths.rap'),'utf8');
run(program,[],100);

const sizes=[0,1,1023,1024,1025,1026];
const contracts=type=>{
  const any=type==='text'?type:type+'[]';
  return [
    [type+'[1024]',n=>n<=1024],[type+'[=1024]',n=>n===1024],
    ['Array('+type+', 1024)',n=>n===1024],['Buffer('+type+', 1024)',n=>n<=1024],
    ['Buffer('+type+', 32 * 32)',n=>n<=1024],['Array('+type+', 1 << 10)',n=>n===1024],
    ['Buffer('+type+', LIMIT + 1)',n=>n<=1025],
    [any,n=>n<1024,'< 1024'],[any,n=>n>=1024,'>= 1024'],
    [any,n=>n>1024,'> 1024'],[any,n=>n!==1024,'!= 1024'],
    [any,n=>n===0,'== 0'],[any,n=>n<=1024,'<= 1024']
  ];
};
let tests=0;
for(const type of ['int','int{0..255}','u8','text'])for(const [annotation,accept,requirement] of contracts(type)){
  const s='const LIMIT: int = 1_024\n'+length(annotation,requirement);
  for(const n of sizes){
    const xs=type==='text'?'x'.repeat(n):Array(n).fill(3);
    const actual=R.run(s,[xs]);
    assert.equal(actual.ok,accept(n),s+' length '+n+' '+actual.message);
    if(actual.ok)assert.equal(actual.value,BigInt(n));
    else assert.equal(actual.code,annotation.startsWith('Buffer(')||annotation===type+'[1024]'?'CapacityError':'InvalidError',s);
    tests++;
  }
}
const exact=length('Array(int{0..255}, 4)');
assert.equal(R.run(exact,[[0,1,2,256]]).code,'InvalidError');
assert.equal(R.certify(exact).requirements[0].type,'Array(int{0..255}, 4)');
assert.match(R.check(exact+'\n\ndef main():\n    return count([7])').message,/Array\(int\{0\.\.255\}, 4\)/);
const head='def head(xs: int[]):\n    require len(xs) > 0\n    return xs[0]';
run(head,[[7]],7);
assert.equal(R.run(head,[[]]).code,'InvalidError');
refuse('def head(xs: Buffer(int, 4)):\n    return xs[0]','OutOfBoundsError');
const needsTwo='def second(xs: int[]):\n    require len(xs) >= 2\n    return xs[1]\n\ndef main():\n    return second(';
refuse(needsTwo+'[1])','RangeError');
run(needsTwo+'[1,2])',[],2);
const pair='def pair(a,b) -> Array(int, 2):\n    return [a,b]\n\ndef main():\n    return pair(3,4)[1]';
run(pair,[],4);
run(pair.replace('Array(int, 2)','Buffer(int, 3)'),[],4);
run(pair.replace('Array(int, 2)','Array(int{0..10}, 2)').replace('pair(a,b)','pair(a: int{0..10},b: int{0..10})'),[],4);
run('def f(xs: Array(Array(int, 3), 2)):\n    return xs[1][2]',[[1,2,3,4,5,6]],6);
run('record Point:\n    x: int\n    y: int\n\ndef f(xs: Array(Point, 2)):\n    return xs[0].x + xs[1].y',[[1,2],[3,4]],5);
const local=body=>'def f():\n    '+body+'\n    return len(xs)';
for(const decl of ['var xs: Array(int, 2)','let xs: Array(int, 2)','xs: Buffer(int, 3)','list xs: Buffer(u8, 2)']){
  run(local(decl+' = [1,2]'),[],2);
}
refuse(local('xs: Array(int, 2) = [1]'),'TypeMismatchError');
refuse(local('let xs: Buffer(int, 2) = [1,2,3]'),'CapacityError');
refuse(local('xs: Buffer(int, 2) = [1,2]\n    xs.append(3)'),'CapacityError');
refuse(local('let xs: Buffer(int, 2) = [1]\n    xs.append(3)'),'ImmutableError');
refuse(local('xs: Buffer(int{0..9}, 2) = [1,10]'),'RangeError');
refuse(local('list xs: Array(int, 2) = []'));
for(const [kind,spec] of [['var','=3'],['list','3']]){
  const s=local(kind+' xs: smart int['+spec+'] = [1,2,3]');
  const out=Smart.find(s,{deep:true});
  assert.ok(!out.error&&out.source.includes('['+spec+']'));
  run(out.source,[],3);
}

for(const op of ['==','<=','<','>','>=','!=']){
  const bound='['+op+'2]';
  for(const type of ['int','u8','int{0..255}','text'])refuse(length(type+bound));
  refuse('type Bad = int'+bound+'\n'+length('Bad'));
  refuse(pair.replace('Array(int, 2)','int'+bound));
  refuse(local('xs: int'+bound+' = [1,2]'));
}
for(const spec of ['==','<=','<==4','=>2','==2..3','<n','>=len(xs)','==2.5','>=1,<=3'])
  refuse(length('int['+spec+']'));
for(const kind of ['Array','Buffer']){
  for(const size of ['0','1000001','-2','2 ** 64'])refuse(length(kind+'(int, '+size+')'),'BudgetError');
  refuse(length(kind+'(int, 5 / 0)'),'DivideByZeroError');
}
refuse('def f(xs: Array(int, 3)):\n    return xs[<=2]');
refuse('def f():\n    return [==2]');
console.log('PASS',tests,'length boundaries, call sites, returns, local capacities, grids and malformed bounds');
