'use strict';
process.env.RAPTOR_EXPERIMENTAL_FOLDS='carry';
const assert = require('assert'),emit = require('../src/emit');
function check(src,want) {
  const out=emit(src);
  assert(out.ok, out.message || out.code);
  assert.strictEqual(out.code.includes('satCarry'), want,src);
  if(want){
    const k=out.code.indexOf('satCarry');
    for(const guard of ['if (!out)','uint64_t(w0) - 1ULL','uint64_t(w1) - 1ULL'])
      assert(out.code.slice(0,k).includes(guard),guard);
  }
}
function make(m) {return `halt def clipped(s: int[1..1000000], t: int[1..1000000]) -> int:
    var p = t % ${m}
    var q = s % ${m}
    if p + q > ${m-1}:
        return ${m-1}
    return p + q
`}
for(const m of [256,65536,4294967296]) check(make(m),true);
for(const m of [31,128,1024,65535,65537]) check(make(m),false);
check(make(65536).replace('return p + q','return p + p'),false);
check(make(65536).replace('return 65535','return 65534'),false);
check(make(65536).replace('> 65535','> 65536'),false);
check(make(65536).replace('% 65536','% 256'),false);
check(make(65536).replace('[1..','[-100..'),false);
check(make(65536).replace('-> int:', '-> int[0..65535]:'),false);
console.log('all 14 source checks passed');
