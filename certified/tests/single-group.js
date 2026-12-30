'use strict';
// Compare the alternating digit fold to an independent decimal walk.
const fs=require('node:fs'),cp=require('node:child_process');
const os=require('node:os'),path=require('node:path'),assert=require('node:assert/strict');
const E=require('../src/engine'),emit=require('../src/fast');
const program=`halt def check(x: int[0..1000000]) -> int:
    var a = x
    var sum = 0
    var flip = 0
    while a > 0:
        var d = a % 10
        if flip == 1:
            d = d * 2
            if d > 9:
                d -= 9
        sum += d
        flip = 1 - flip
        a = a / 10
    return sum`;
const alt=emit(E.compile(program),'raptor_alt');
assert(alt.includes('radixN < 100u ? radixTable[radixN]'));
const other=emit(E.compile(program.replace('var flip = 0','var flip = 1')),'raptor_other');
// Two groups keep their existing lowering. Changing the digit contribution
// so a leading zero contributes one must force the padded form.
for(const source of [program.replace('1000000','9999'),program.replace('sum += d','sum += d + 1')]){
  const code=emit(E.compile(source),'raptor_skip');
  assert(!code?.includes('? radixTable[radixN]'));
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'single-group-'));
try{
  const exe=path.join(dir,'check');
  const input='#include <cassert>\n'+alt+'\n'+other+`
int main(){
  for(int initial=0;initial<2;++initial){
    auto f=initial ? raptor_other_try : raptor_alt_try;
    for(int64_t n=0;n<=1000000;++n){
      int expected=0;
      int flip=initial;
      for(int64_t q=n;q;q/=10){
        int d=q%10;
        expected+=flip ? (2*d)/10 + (2*d)%10 : d;
        flip^=1;
      }
      int64_t out=-1;
      assert(f(n,&out)&&out==expected);
    }
    int64_t out=-1;
    assert(!f(-1,&out)&&!f(1000001,&out)&&out==-1&&!f(1,nullptr));
  }
}`;
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-march=native','-x','c++','-',
    '-fsanitize=undefined','-fsanitize-undefined-trap-on-error','-o',exe],{input});
  cp.execFileSync(exe);
  console.log('PASS 2000002 alternating-phase digit values, null and domain checks');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
