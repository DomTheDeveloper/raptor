'use strict';
const assert=require('node:assert/strict'),os=require('node:os'),fs=require('node:fs'),
  cp=require('node:child_process'),path=require('node:path'),R=require('../src/engine'),
  VM=require('../src/vm'),fast=require('../src/fast');
const cases=[
  'def word(x: int[-67..67]):\n    return x == 0 or x == 55 or x == -1 or x == 3',
  fs.readFileSync(path.join(__dirname,'../../examples/cycles/orbit-classify.rap'),'utf8'),
  'def select(x: int[33..399]):\n    '+[36,63,89,143,160,185,227,241,278,324,375]
    .map((n,i)=>'if x < '+n+':\n        return '+(i*5-103)).join('\n    ')+'\n    return 110',
];
const src=['#include <cassert>'],main=['int main() {int64_t out=0;'];
let checked=0;
for(const [i,s] of cases.entries()){
  const program=R.take(s),info={trace:true},name='raptor_classes'+i;
  const code=fast(program,name,false,null,info);
  assert.equal(info.instruction,'MATCH.MANY');
  assert(code.includes('matchIndex % '+[64,32,16][i]));
  src.push(code);
  const [lo,hi]=program[0].params[0].domain;
  for(let x=lo;x<=hi;x++){
    const expected=VM.execute(program,[x]);
    assert(expected.ok);
    main.push('assert('+name+'_try('+x+',&out)&&out=='+expected.value+');');
    checked++;
  }
  main.push('out=79;assert(!'+name+'_try('+(lo-1n)+',&out)&&!'+name+'_try('+(hi+1n)+',&out)&&out==79);');
}
for(const s of [cases[0].replace('-67..67','-67..5000'),cases[2].replace('return 110','return x'),
                cases[0].replace('int[-67..67]','int')]){
  const info={trace:true};
  fast(R.take(s),'raptor_bad',false,null,info);
  assert.notEqual(info.instruction,'MATCH.MANY');
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'class-test-'));
try{
  const exe=path.join(dir,'test');
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O2','-fsanitize=undefined',
    '-fno-sanitize-recover=all','-x','c++','-','-o',exe],{input:[...src,...main,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS packed 1/2/4-bit classes,',checked,'VM comparisons, signed offsets, guarded edges and refusals');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
