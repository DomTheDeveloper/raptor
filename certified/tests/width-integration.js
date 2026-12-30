'use strict';
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const assert=require('node:assert/strict'),cp=require('node:child_process');
const root=path.resolve(__dirname,'../..');
const emit=require('../src/emit');
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-integration-'));
function cli(...args){
 return cp.execFileSync('python3',['raptor',...args],{cwd:root,encoding:'utf8',stdio:'pipe'});
}
const euclid=`def f(a: int[0..2000000000], b: int[0..2000000000]) -> int:
    var x = a
    var y = b
    while y > 0:
        var t = x % y
        x = y
        y = t
    if x > 0:
        return a * b / x
    return 0
`;
const coins=`def f(a: int[1..1000000], b: int[1..1000000]) -> int:
    var x = a % 100
    var s = x / 25
    x = x % 25
    s += x / 10
    x = x % 10
    return s + x / 5 + x % 5
`;
const dist=`def f(a: int[1..1000000], b: int[1..1000000]) -> int:
    var x = a % 1000
    var y = b % 1000
    var u = a / 1000
    var v = b / 1000
    return x * x + y * y + u * u + v * v - 2 * (x * y + u * v)
`;
try{
 const file=path.join(tmp,'average.cpp');
 for(const src of ['examples/byte-average.rap','examples/byte-bounds.rap']){
  const {plan,batch}=JSON.parse(cli('widths',src));
  assert.deepEqual(plan.inputs.map(x=>x.type),['u8','u8']);
  assert.equal(plan.output.type,'u8');
  assert.equal(plan.intermediates[0].type,'u16');
  assert.equal(plan.scalar.bits,32);
  assert.equal(batch.lanes,32);
 }
 assert.equal(JSON.parse(cli('emit-batch','examples/byte-bounds.rap','-o',file)).pattern,'average');
 const previous=fs.readFileSync(file);
 assert.throws(()=>cli('emit-batch','examples/byte-average.rap','-o',file));
 assert.deepEqual(fs.readFileSync(file),previous);
 const reject=path.join(tmp,'partial.rap'),bad=path.join(tmp,'partial.cpp');
 fs.writeFileSync(reject,'def partial(x: u8, y: u8):\n    require x < y\n    return x+y');
 assert.throws(()=>cli('emit-batch',reject,'-o',bad));assert(!fs.existsSync(bad));
 const lcm=emit(euclid);
 assert(lcm.ok&&lcm.code.includes('while (remY)'));
 for(const s of [euclid.replace('x % y','y % y'),
   euclid.replace('return a * b','return a + b'),euclid.replaceAll('2000000000','4000000000')]){
  const out=emit(s);
  assert(out.ok&&!out.code.includes('while (remY)'),out.message);
 }
 assert(emit(coins).code.includes('recurrenceTable'));
 assert(emit(dist).code.includes('lowDiff*lowDiff'));
 const binary=path.join(tmp,'test');
 const cpp='#define main hidden_main\n'+lcm.code+'\n#undef main\n'+previous.toString()+`
#include <cassert>
#include <numeric>
int main(){
 uint8_t a[65], b[65], c[65];
 for(unsigned i=0;i<65;i++){a[i]=255-i;b[i]=254;}
 raptor_run_batch(a,b,c,65);
 for(unsigned i=0;i<65;i++)assert(c[i]==(509-i)/2);
 int64_t out=-1;
 assert(!raptor_run_try(-1,1,&out) && out==-1);
 assert(!raptor_run_try(1,2000000001,&out) && out==-1);
 for(int64_t x : {0,1,2,3,5,255,65535,65536,1836311903,1999999999,2000000000})
 for(int64_t y : {0,1,2,4,127,65536,1134903170,1999999999,2000000000})
    assert(raptor_run_try(x,y,&out) && out==std::lcm(x,y));
}`;
 cp.execFileSync('g++',['-x','c++','-std=c++17','-O2','-fsanitize=undefined','-fno-sanitize-recover=all','-','-lgmpxx','-lgmp','-o',binary],{input:cpp});
 cp.execFileSync(binary);
 console.log('PASS width CLI, inferred batch, two prior fast paths, Euclidean loop guards and 99 boundary pairs.');
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
