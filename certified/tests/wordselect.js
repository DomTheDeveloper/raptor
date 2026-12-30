'use strict';
// Native differential checks for the complete checked entry point. The
// reference loops use the original quotient and remainder recurrences.
const assert=require('node:assert/strict'),fs=require('node:fs');
const os=require('node:os'),path=require('node:path'),cp=require('node:child_process');
const emit=require('../src/emit'),E=require('../src/engine'),VM=require('../src/vm');
const head=(a,b=a)=>`halt def evaluate(u: int[0..${a}], v: int[0..${b}]) -> int:
`;
const divisor=product=>head(4294967295,2147483647)+`    var first = u
    var next = v
    while next > 0:
        var tail = first % next
        first = next
        next = tail
`+(product?`    if first > 0:
        return u * v / first
    return 0
`:`    return first
`);
const reverse=(base,top,palindrome=false)=>head(top)+`    var current = u
    var result = 0
    while current > 0:
        result = result * ${base} + current % ${base}
        current = current / ${base}
`+(palindrome?`    if result == u:
        return 1
    return 0
`:`    return result
`);
const hits=(base,top)=>head(top)+`    var current = u
    var found = 0
    var target = v % ${base}
    while current > 0:
        if current % ${base} == target:
            found += 1
        current = current / ${base}
    return found
`;
const cpp=['#include <stdint.h>','#include <cassert>','#include <algorithm>','#include <numeric>'];
const tests=['int main(){','int64_t out = -1;'];
function kernel(src,id,key,top,other=top){
  const r=emit(src);
  assert(r.ok,r.message);
  const entry=r.code.includes('bool raptor_run_t_try(')?'raptor_run_t_try':'raptor_run_try';
  const start=r.code.indexOf('static inline bool '+entry+'(');
  const text=r.code.slice(start,r.code.indexOf('\n}',start)+2);
  assert(start>=0&&text.includes(key),id+' did not use '+key);
  cpp.push('namespace '+id+' {',text,'}');
  const call=id+'::'+entry;
  tests.push(`out=-1;
    assert(!${call}(0,0,nullptr));
    assert(!${call}(-1,0,&out) && out==-1);
    assert(!${call}(0,-1,&out) && out==-1);
    assert(!${call}(${top+1},0,&out) && out==-1);
    assert(!${call}(0,${other+1},&out) && out==-1);`);
  const fn=E.compile(src,{identities:false});
  for(const [x,y] of [[0,0],[0,1],[1,0],[17,17],[127,126],[128,127],
    [254,128],[256,128],[top-1,other],[top,other-1],[top,other]]){
    const ref=VM.execute(fn,[BigInt(x),BigInt(y)]);
    assert(ref.ok,src);
    tests.push(`assert(${call}(${x},${y},&out) && out==${ref.value}LL);`);
  }
  return call;
}
const capped=head(50000)+`    if u <= 13:
        return 9 * u + 7
    if u <= 2057:
        return 5 * u + 59
    return 3 * u + 4173
`;
const affine=kernel(capped,'capped','4u * (uint32_t(',50000);
tests.push(`for(int64_t x=0; x<=50000; ++x) {
    int64_t expected=x<=13 ? 9*x+7 : x<=2057 ? 5*x+59 : 3*x+4173;
    assert(${affine}(x,0,&out) && out==expected);
  }`);
const wide=kernel(capped.replaceAll('50000','4294967295'),'wide','INT64_C(4) *',4294967295);
tests.push(`assert(${wide}(4294967295,0,&out) && out==3LL*4294967295+4173);`);
const gcd=kernel(divisor(false),'divisor','smallGcd',4294967295,2147483647);
const lcm=kernel(divisor(true),'multiple','smallGcd',4294967295,2147483647);
tests.push(`for (int64_t x=0; x<512; ++x)
    for (int64_t y=0; y<512; ++y) {
      int64_t g=std::gcd(x,y);
      assert(${gcd}(x,y,&out) && out==g);
      assert(${lcm}(x,y,&out) && out==(g ? x*y/g : 0));
    }`);
// Cover power-of-two splits, irregular radix buckets, a top just above
// the bitset budget and the six-digit decimal domain including 1000000.
for(const [m,top] of [[2,1024*1025-1],[3,729*730-1],[5,625*626-1],
    [7,343*344-1],[8,512*513-1],[9,729*730-1],[10,1000*1001-1]]){
  const count=kernel(hits(m,top),'freq'+m,'digitShift',top);
  const rev=kernel(reverse(m,top),'rev'+m,'digitParts',top);
  const pal=kernel(reverse(m,top,true),'pal'+m,'digitParts',top);
  tests.push(`for(int64_t x=0; x<=${top}; ++x) {
    int64_t rev=0, counts[${m}]={};
    for(int64_t q=x;q;q/=${m}){rev=rev*${m}+q%${m}; ++counts[q%${m}];}
    assert(${rev}(x,0,&out) && out==rev);
    assert(${pal}(x,0,&out) && out==(rev==x));
    for(int64_t d=0; d<${m}; ++d)
      assert(${count}(x,d,&out) && out==counts[d]);
  }`);
}
// The decimal selector uses the wrapping multiply only below the
// reciprocal guard. The next bound and UINT32_MAX take the modulo path.
for(const [i,limit] of [33554431,33554432,4294967295].entries()){
  const top=1000000;
  const src=hits(10,top).replace(head(top),head(top,limit));
  const count=kernel(src,'wideKey'+i,'digitShift',top,limit);
  const lowered=cpp[cpp.length-2];
  assert.equal(lowered.includes('429496730u'),i===0);
  tests.push(`for(int64_t x=0; x<=${top}; ++x){
    int64_t counts[10]={};
    for(int64_t q=x; q; q/=10) ++counts[q%10];
    for(int64_t key=${limit}LL-9; key<=${limit}LL; ++key)
      assert(${count}(x,key,&out) && out==counts[key%10]);
  }`);
}
// A modulus large enough to need all 32 bits for the selected fields.
for(const m of [11,13,16]){
  const top=m*(m+1)-1;
  const r=emit(hits(m,top));
  assert(r.ok,r.message);
  const at=r.code.indexOf('static inline bool raptor_run_try(');
  assert(at>=0 && r.code.includes('digitShift'));
  cpp.push('namespace packed'+m+' {',r.code.slice(at,r.code.indexOf('\n}',at)+2),'}');
  tests.push(`for(int64_t x=0; x<=${top}; ++x){
    int64_t counts[${m}]={};
    for(int64_t q=x; q; q/=${m}) ++counts[q%${m}];
    for(int64_t key=0; key<=${top}; ++key)
      assert(packed${m}::raptor_run_try(x,key,&out) && out==counts[key%${m}]);
  }`);
}
for(const src of [
  divisor(true).replace('u * v','u * u'),
  divisor(false).replace('var tail =','var tail: int[0..4294967295] ='),
  hits(10,1001000),hits(11,14000),
  hits(10,55000).replace('found += 1','found += 2'),
  hits(10,55000).replace('current % 10','current % 9'),
  hits(10,55000).replace('current / 10','current / 9'),
  hits(10,55000).replace('var target =','var target: int[0..9] ='),
  reverse(10,1001000),
  reverse(10,90000).replace('result * 10','result * 9')
]){
  const r=emit(src);
  assert(r.ok,r.message);
  assert(!/smallGcd|digitShift|digitParts/.test(r.code),src);
}
const temp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-wordselect-'));
try{
  const exe=path.join(temp,'native');
  cp.execFileSync('g++',['-x','c++','-std=c++17','-O2','-fsanitize=undefined',
    '-fno-sanitize-recover=all','-','-o',exe],{input:[...cpp,...tests,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS centered GCD, checked LCM, digit reversal and packed counts. Native, VM and rejection checks passed.');
}finally{fs.rmSync(temp,{recursive:true,force:true})}
