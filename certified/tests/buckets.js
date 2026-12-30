'use strict';
if(process.env.TEST_EXPERIMENTAL)process.env.RAPTOR_EXPERIMENTAL_FOLDS='buckets';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),R=require('../src/engine'),emit=require('../src/emit');
function kernel(name,m,n,limit=1000000){
  const src=`halt def f(a: int[1..${limit}], b: int[1..${limit}]) -> int:
    var x = a % ${m}
    var y = b % ${n}
    if x == y:
        return 128
    return x`;
  const source=emit(src).code;const at=source.indexOf('static inline bool raptor_run_try(');const code=source.slice(at,source.indexOf('\n}',at)+2).replace('raptor_run_try',name+'_try');
  assert(code.includes('recurrenceTable'),code.slice(0,550));
  return code;
}
const first=kernel('first',12,400),second=kernel('second',13,17);
for(const code of [first,second])assert.match(code,/recurrenceTable\[.*>>.*&/);
for(const code of [kernel('wide',12,400,4294967295),kernel('large',65,65),kernel('pow',8,12)])
  assert.match(code,/recurrenceTable\[.*%/);
const tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'buckets-'));
try{
  const binary=path.join(tmp,'run');
  const input=`#include <cassert>
#include <cstdint>
${first}
${second}
int main(){
  auto check=[](auto fn,int m,int n){
    int64_t v=-99;
    for(int bad : {-1,0,1000001}){
      assert(!fn(bad,1,&v)&&!fn(1,bad,&v)&&v==-99);
    }
    assert(!fn(1,1,nullptr));
    auto test=[&](int a,int b){
      int x=a%m,y=b%n;
      assert(fn(a,b,&v)&&v==(x==y?128:x));
    };
    for(int i=1;i<=1000000;i++){
      test(i,(i-1)/m%n+1);
      test((i-1)/n%m+1,i);
    }
    for(int i=0;i<m;i++)for(int j=0;j<n;j++)test(1000000-i,1000000-j);
  };
  check(first_try,12,400);
  check(second_try,13,17);
}`;
  cp.execFileSync('g++',['-std=c++17','-O3','-include','initializer_list','-fsanitize=undefined',
    '-fno-sanitize-recover=all','-x','c++','-','-o',binary],{input});
  cp.execFileSync(binary);
  console.log('PASS residue buckets, endpoint checks, table cap and fallback');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
