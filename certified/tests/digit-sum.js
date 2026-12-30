'use strict';
process.env.RAPTOR_EXPERIMENTAL_FOLDS='digits';
// Exercise the two sides of the final quotient cutoff and a nondecimal
// chunk size. Compare checked machine entries to the original loop.
const assert=require('node:assert/strict'),fs=require('node:fs');
const cp=require('node:child_process'),os=require('node:os'),path=require('node:path');
const E=require('../src/engine'),fast=require('../src/fast'),VM=require('../src/vm');
const cases=[
  // base, maximum, optional modulus, expected lookups, table size
  [10,1000000,0,2,1001],
  [10,1023999,0,2,1024],
  [10,1024000,0,3,1000],
  [7,343*951-1,0,2,951],
  [10,1100000,1000001,2,1001]
];
const cpp=['#include <cassert>','#include <stdint.h>'],checks=['int main(){ int64_t out;'];
let total=0;
for(const [i,[base,hi,mod,count,length]] of cases.entries()){
  const init=mod?'n % '+mod:'n';
  const source=`halt def checksum(n: int[0..${hi}], spare: int[1..50]) -> int:
    var x = ${init}
    var s = 0
    while x > 0:
        s += x % ${base}
        x = x / ${base}
    return s`;
  const fn=E.compile(source),name='raptor_digits'+i,code=fast(fn,name);
  const table=code.match(/uint8_t digits\[\] = \{([0-9,]+)\}/);
  assert(table,source);
  assert.equal(table[1].split(',').length,length);
  assert.equal(code.match(/digits\[/g).length,count+1);
  cpp.push(code);
  const call=name+'_try';
  for(const n of [0,1,base-1,base,hi-1,hi]){
    const ref=VM.execute(fn,[n,1]);
    assert(ref.ok,ref.message);
    checks.push(`assert(${call}(${n},1,&out) && out==${ref.value});`);
  }
  checks.push(`for(int64_t n=0;n<=${hi};++n){
    int64_t want=0;
    for(int64_t x=${init};x;x/=${base})want+=x%${base};
    assert(${call}(n,50,&out) && out==want);
  }
  out=-1;
  assert(!${call}(0,1,nullptr));
  assert(!${call}(-1,1,&out) && out==-1);
  assert(!${call}(${hi+1},1,&out) && out==-1);
  assert(!${call}(0,0,&out) && out==-1);
  assert(!${call}(0,51,&out) && out==-1);`);
  total+=hi+1;
}
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'digit-sum-'));
try{
  const exe=path.join(tmp,'native');
  cp.execFileSync(process.env.CXX||'g++',['-x','c++','-std=c++17','-O2',
    '-fsanitize=undefined','-fno-sanitize-recover=all','-','-o',exe],
    {input:[...cpp,...checks,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS',total,'exhaustive digit sums, VM checks and invalid-domain guards (UBSan).');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
