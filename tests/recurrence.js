'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const cp=require('node:child_process'),R=require('../certified/src/engine');
const vm=require('../certified/src/vm'),fast=require('../certified/src/fast');
const emit=require('../certified/src/emit'),table=require('../certified/src/recurrence');
const max=(1n<<63n)-1n;
const source=(m,body,top=1000000n)=>`halt def sequence(n: int[0..${top}], extra: int[1..11]) -> int:
    var left = n % ${m}
${body}
`;
const product=source(21,`    var product = 1
    while left > 0:
        product *= left
        left -= 1
    return product`);
const terms=source(43,`    var older = 0
    var current = 1
    while left > 0:
        let next = older + 2 * current
        older = current
        current = next
        left -= 1
    return older`,max);
const alternating=source(19,`    var s = 1
    var idx = 1
    while left > 0:
        s *= idx
        if idx % 2 == 0:
            s += 1
        else:
            s -= 1
        idx += 1
        left -= 1
    return s`);
const signed=source(11,`    var state = -7
    while left > 0:
        state = (state * 5) / 3 + state % 3
        left -= 1
    return state`).replace('    var left','    require n >= extra\n    var left');
const shifted=source(1024,`    var remain = left + 1
    var total = 0
    while remain > 0:
        if left % remain == 0:
            total += 1
        remain -= 1
    return total`);
let cpp='#include <cassert>\n',checks='int main(){int64_t out;\n',accepted=0,cases=0;
function compare(src,mod,top=1000000n){
  const fns=R.compile(src),name='raptor_seq'+accepted++,kernel=fast(fns,name);
  const reference=R.compile(src,{optimize:false});
  assert(kernel.includes('recurrenceTable'),src);
  cpp+=kernel;
  const call=(a,b,dest='&out')=>name+'_try('+fast.lit(a)+','+fast.lit(b)+','+dest+')';
  const expected=[];
  for(let n=BigInt(mod);n<2n*BigInt(mod);n++){
    const r=vm.execute(reference,[n,7n]);
    assert(r.ok);
    expected.push(fast.lit(r.value));
  }
  checks+='{const int64_t expected[] = {'+expected.join(',')+'};\n'+
    'for(int i=0;i<'+mod+';++i) assert('+name+'_try(i+'+mod+',7,&out) && out==expected[i]);}\n';
  cases+=mod;
  {
    const n=top;
    const expected=vm.execute(reference,[n,7n]);
    assert(expected.ok);
    checks+='assert('+call(n,7n)+' && out == '+fast.lit(expected.value)+');\n';
    cases++;
  }
  const bad=[call(-1n,1n),call(8n,0n),call(8n,12n),call(8n,1n,'nullptr')];
  if(top<max)bad.push(call(top+1n,1n));
  if(src===signed)bad.push(call(2n,7n));
  for(const c of bad)checks+='out=123;assert(!'+c+' && out==123);\n';
}
// Three moduli of n share one period of 60. A short-circuit suppresses
// an otherwise invalid division when the first residue is zero.
const mixed=source(12,`    if left == 0 or 40 / left > 4 and n % 20 != 1:
        return n % 15
    return left`);
compare(mixed,60);
// A larger straight-line domain is allowed only within the data budget.
const compact=source(640,`    if left == 0:
        return extra % 10
    return left % 7`);
compare(compact,640);
assert.equal(fast(R.compile(compact)).match(/recurrenceTable\[\] = \{([^}]+)\}/)[1].split(',').length,6400);
// The common period is 60. The bounded native index uses the high six
// bits of a low-word product, leaving four unused buckets.
const buckets=fast(R.compile(mixed));
assert.match(buckets,/\* 71582789u\) >> 26/);
assert.equal(buckets.match(/recurrenceTable\[\] = \{([^}]+)\}/)[1].split(',').length,64);
const plain=fast(R.compile(mixed.replace('0..1000000','0..4294967296')));
assert.equal(plain.match(/recurrenceTable\[\] = \{([^}]+)\}/)[1].split(',').length,60);
compare(product,21);
compare(terms,43,max);
compare(alternating,19);
compare(signed,11);
compare(shifted,1024);
assert(emit(terms).code.includes('recurrenceTable'));

// Each near miss must fall back without writing even part of a table.
let rejected=0;
function refuse(src,change=()=>{},options={}){
  const fn=R.compile(src,options)[0];
  change(fn);
  const env=new Map(fn.params.map(p=>[p.name,{id:p.name,lo:p.domain[0],hi:p.domain[1]}]));
  assert.equal(table(fn,env,()=>assert.fail('partial table'),fast.lit),false,src);
  rejected++;
}
refuse(compact.replace('return left % 7','return left')); // 6400 two-byte entries exceed 8 KiB
refuse(product.replace('0..1000000','-1..1000000'));
refuse(product.replace('n % 21','n % 1025'));
const over=product.replace('n % 21','n % 22');
refuse(over); // 21! exceeds int64_t
// The raw table interpreter must decline the overflowing intermediate.
// Earlier exact algebra can eliminate it, so check that path independently.
const canceled=product.replace('product *= left','product = (product * 9223372036854775807) * 0 + 2');
refuse(canceled,undefined,{optimize:false});
compare(canceled,21);
refuse(product.replace('product *= left','product *= extra'));
refuse(product.replace('product *= left','product *= n'));
refuse(product.replace('product *= left','product *= extra % 51')); // 21*51 exceeds 1024 entries
refuse(product.replace('product *= left','product = min(product, left)'));
refuse(product.replace('left -= 1','left -= 2'));
refuse(product,fn=>{fn.service=true});
refuse(product,fn=>{fn.body[1].domain=[0n,10n]});
refuse(product,fn=>{fn.body[1].fit=[{k:'over',check:true,limit:10n}]});
refuse(product,fn=>{fn.body[2].body[0].e.wraps=true});
refuse(product,fn=>{fn.body[2].body[0].e={k:'binary',op:'/',a:{k:'num',v:5n},b:{k:'num',v:0n}}});
// The ordinary checked path remains usable, and overflow requests a retry
// without publishing a partial result.
const fallback=fast(R.compile(over),'raptor_over');
assert(fallback.includes('__builtin_mul_overflow')&&!fallback.includes('recurrenceTable'));
cpp+=fallback;
checks+='assert(raptor_over_try(20,1,&out) && out==INT64_C(2432902008176640000));\n'+
  'out=19;assert(!raptor_over_try(21,1,&out) && out==19);\n';
const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'raptor-recurrence-'));
try{
  const bin=path.join(dir,'check');
  cp.execFileSync('g++',['-x','c++','-std=c++17','-O1','-fsanitize=undefined','-fno-sanitize-recover=all','-o',bin,'-'],{input:cpp+checks+'}\n'});
  cp.execFileSync(bin);
  console.log(accepted+' recurrence tables matched '+cases+' VM results, guard checks passed and '+rejected+' near misses were refused');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
