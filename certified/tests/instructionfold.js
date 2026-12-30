'use strict';

const assert=require('node:assert/strict'),fs=require('node:fs');
const os=require('node:os'),path=require('node:path'),cp=require('node:child_process');
const emit=require('../src/emit'),E=require('../src/engine'),VM=require('../src/vm');

const nearest=m=>`halt def rounded(value: int[0..1000000], other: int[0..1000000]) -> int:
    var whole = value / ${m}
    var tail = value % ${m}
    if tail > ${m/2}:
        return whole + 1
    if tail == ${m/2} and whole % 2 == 1:
        return whole + 1
    return whole
`;
const mix=m=>`halt def mix(a: int[0..1000000], b: int[0..1000000]) -> int:
    var first = a % ${m}
    var last = b % ${m}
    var weight = a / ${m} % ${m}
    return (first * weight + last * (${m-1} - weight) + ${m/2-1}) / ${m-1}
`;

const code=['#include <stdint.h>','#include <cassert>','#include <algorithm>'];
const tests=['int main(){','int64_t out = -1;'];
function kernel(source,id,key){
  const r=emit(source);
  assert(r.ok,r.message);
  const at=r.code.indexOf('static inline bool raptor_run_try(');
  const kernel=r.code.slice(at,r.code.indexOf('\n}',at)+2);
  assert(at>=0&&kernel.includes(key),source);
  code.push('namespace '+id+' {',kernel,'}');
  const call=id+'::raptor_run_try';
  tests.push(`out = -1;
    assert(!${call}(-1,0,&out) && out == -1);
    assert(!${call}(0,1000001,&out) && out == -1);
    assert(!${call}(0,0,nullptr));`);
  const fn=E.compile(source,{identities:false});
  for(const x of [0,1,2,3,49,50,51,149,150,151,255,256,65535,999999,1000000]){
    const y=1000000-x;
    const r=VM.execute(fn,[BigInt(x),BigInt(y)]);
    assert(r.ok,source);
    tests.push(`assert(${call}(${x},${y},&out) && out == ${r.value});`);
  }
  return call;
}

for(const m of [6,10,100,254,1000]){
  const call=kernel(nearest(m),'round'+m,'scaledQuotient');
  tests.push(`for (int64_t x=0;x<=1000000;++x) {
    int64_t q=x/${m}, r=x%${m};
    if (r>${m/2} || (r==${m/2} && q%2==1)) ++q;
    assert(${call}(x,0,&out) && out == q);
  }`);
}
for(const m of [4,16,256]){
  const call=kernel(mix(m),'mix'+m,'mixDelta');
  tests.push(`for (int64_t w=0;w<${m};++w)
    for (int64_t x=0;x<${m};++x)
    for (int64_t y=0;y<${m};++y){
      int64_t expected=(x*w+y*(${m-1}-w)+${m/2-1})/${m-1};
      assert(${call}(x+w*${m},y,&out) && out == expected);
    }`);
}

for(const src of [
  nearest(100).replace('tail >','tail >='),
  nearest(100).replace('whole % 2 == 1','whole % 2 == 0'),
  nearest(100).replace('0..1000000','-1..1000000'),
  nearest(100).replace('0..1000000','0..4294967295'),
  nearest(64),mix(10),mix(512),
  mix(256).replace('255 - weight','254 - weight'),
  mix(256).replace('+ 127','+ 128'),
  mix(256).replace('first * weight','last * weight'),
  mix(256).replace('var last =','var last: int[0..255] =')
]){
  const r=emit(src);
  assert(r.ok,r.message);
  assert(!/scaledQuotient|mixDelta/.test(r.code),src);
}
const temp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-instruction-'));
try{
  const exe=path.join(temp,'native');
  cp.execFileSync('g++',['-x','c++','-std=c++17','-O2','-fsanitize=undefined',
    '-fno-sanitize-recover=all','-','-o',exe],{input:[...code,...tests,'}'].join('\n')});
  cp.execFileSync(exe);
  console.log('PASS reciprocal rounding and interpolation, exhaustive native checks, VM comparisons and rejection guards.');
}finally{fs.rmSync(temp,{recursive:true,force:true})}
