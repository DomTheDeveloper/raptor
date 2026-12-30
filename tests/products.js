'use strict';
const assert=require('node:assert/strict');
const engine=require('../certified/src/engine'),vm=require('../certified/src/vm');
const fast=require('../certified/src/fast'),emit=require('../certified/src/emit');
const table=require('../certified/src/recurrence');
const programs=[
  [9,18,`halt def powers(a: int[1..1000000], b: int[1..1000000]) -> int:
    var x = a % 9 + 1
    var n = b % 18
    var s = 1
    while n > 0:
        s = s * (x)
        n -= 1
    return s
`],
  [7,17,`halt def geometric(a: int[1..1000000], b: int[1..1000000]) -> int:
    var x = a % 7 + 2
    var n = b % 17
    var s = 0
    while n > 0:
        s = s * x + 1
        n -= 1
    return s
`],
  [25,25,`halt def choose(a: int[1..1000000], b: int[1..1000000]) -> int:
    var n = a % 25
    var k = b % 25
    if k > n:
        return 0
    var x = k
    var s = 1
    while x > 0:
        s = s * (n + 1 - x) / (k + 1 - x)
        x -= 1
    return s
`],
  [100,1,`halt def us_change(a: int[1..1000000], b: int[1..1000000]) -> int:
    var x = a % 100
    var s = x / 25
    x = x % 25
    s += x / 10
    x = x % 10
    return s + x / 5 + x % 5
`],
  [11,5,`halt def signed_table(a: int[1..1000000], b: int[1..1000000]) -> int:
    var n = a % 11
    var p = b % 5
    while n > 0:
        p -= 1
        n -= 1
    return p
`]
];
let checked=0,code='#include <cassert>\n',calls='int main(){int64_t out;\n';
for(const [i,[m,n,src]] of programs.entries()){
  const fns=engine.compile(src),f=fns[0],reference=engine.compile(src,{optimize:false});
  // A conservative upper bound beyond uint32_t forces the plain remainder
  // index for direct inspection. The native test uses the actual domain
  // and checks its bucketed index against the same VM values.
  const env=new Map(f.params.map(p=>[p.name,{id:p.name,lo:p.domain[0],hi:1n<<32n}]));
  const lines=[];
  assert(table(f,env,s=>lines.push(s),String));
  const cells=lines[0].split('{')[1].split('}')[0].split(',').map(BigInt);
  assert.equal(cells.length,m*n);
  const name='raptor_prod'+i;
  const kernel=fast(fns,name);
  assert(kernel.includes('recurrenceTable')&&emit(src).code.includes('recurrenceTable'));
  if(m===100){
    assert.equal(kernel.match(/recurrenceTable\[\] = \{([^}]+)\}/)[1].split(',').length,128);
    assert.match(kernel,/\* 42949673u\) >> 25/);
  }
  code+=kernel;
  for(let j=0;j<n;++j)for(let k=0;k<m;++k){
    const a=BigInt(k+m),b=BigInt(j+n);
    const value=vm.execute(reference,[a,b]);
    assert(value.ok);
    assert.equal(cells[k+m*j],value.value);
    calls+='assert('+name+'_try('+a+','+b+',&out) && out=='+fast.lit(value.value)+');\n';
    // Also check the largest argument in each residue, where drift from
    // a rounded multiplier is greatest.
    const last=(x,m)=>x+(1000000n-x)/BigInt(m)*BigInt(m);
    calls+='assert('+name+'_try('+last(a,m)+','+last(b,n)+',&out) && out=='+fast.lit(value.value)+');\n';
    checked++;
  }
  calls+='out=9;assert(!'+name+'_try(0,1,&out) && out==9);\n';
}
console.log(checked+' residue tuples agreed with the VM');
if(process.argv.includes('--native')){
  const fs=require('node:fs'),cp=require('node:child_process');
  const dir=fs.mkdtempSync(require('node:path').join(require('node:os').tmpdir(),'product-'));
  try{
    cp.execFileSync('g++',['-std=c++17','-O2','-fsanitize=undefined','-fno-sanitize-recover=all','-x','c++','-','-o',dir+'/check'],{input:code+calls+'}\n'});
    cp.execFileSync(dir+'/check');
  }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
