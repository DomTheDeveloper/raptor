'use strict';
// From the repository root run node tests/arithfold.js. Compare the compiled
// kernels with exact execution and perturb each pattern to force fallback.
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os');
const {execFileSync}=require('node:child_process');
const engine=require('../certified/src/engine'),vm=require('../certified/src/vm');
const fast=require('../certified/src/fast'),fold=require('../certified/src/arithfold');
const digits=`    var x = a
    var s = 0
    while x > 0:
        s = s * 7 + x % 7
        x = x / 7
`;
const cases=[
  [`    var x = a % 43
    var y = b % 43
    if y < x:
        return 43 + y - x
    return y - x`,'43 + y','44 + y'],
  [`    var q = a / 14
    var r = a % 14
    if r > 7:
        return q + 1
    if r == 7 and q % 2 == 1:
        return q + 1
    return q`,'r == 7','r == 6'],
  [`    var x = a
    while x > 12:
        x = x / 13 + x % 13
    return x`,'> 12','> 13'],
  [`    if a <= 19:
        return 8 * a + 1
    if a <= 23:
        return 77 + 4 * a
    return 146 + a`,'77 +','78 +'],
  [`    var level = a % 101
    var gain = b % 31
    var i = 9
    while i > 0:
        level += gain
        if level > 89:
            level = 89
        if level < 15:
            level = 0
        else:
            level -= 15
        i -= 1
    return level`,'level -= 15','level -= 16'],
  [`    var x = a
    var i = 11
    while i > 0:
        x = (15 * x + b) / 16
        i -= 1
    return x`,'15 * x','14 * x'],
  [digits+'    return s','s * 7','s * 6'],
  [digits+`    if s == a:
        return 1
    return 0`,'s == a','s != a']
];
const top=343*343+342;
const args=[0,1,6,7,8,14,15,18,19,20,21,22,23,24,30,31,42,43,44,49,88,89,90,100,101,
  342,343,344,2401,16806,16807,top-343,top-342,top];
const kernels=[],checks=[];
for(const [i,[body,from,to]] of cases.entries()){
  const src='halt def f(a: int[0..'+top+'], b: int[0..'+top+']) -> int:\n'+body+'\n';
  const ast=engine.compile(src),name='raptor_arithmetic'+i;
  const env=new Map(['a','b'].map(id=>[id,{id,lo:0n,hi:BigInt(top)}]));
  const accepts=fn=>fold(fn,env,()=>{},fast.lit);
  assert(accepts(ast[0]),src);
  assert(!accepts(engine.compile(src.replace(from,to))[0]),src);
  const copy=engine.compile(src);
  copy[0].body.at(-1).e.check=true;
  assert(!accepts(copy[0]));
  const cpp=fast(ast,name);
  assert(cpp.includes('foldResult'),src);
  kernels.push(cpp);
  checks.push('out = -7; if ('+name+'_try(-1,0,&out) || '+name+'_try(0,'+(top+1)+',&out) || out != -7) return 1;');
  const expected=[];
  for(const a of args)for(const b of args){
    const result=vm.execute(ast,[BigInt(a),BigInt(b)]);
    assert(result.ok);
    expected.push(fast.lit(result.value));
  }
  checks.push('{ const int64_t expected[] = {'+expected.join(',')+'}; unsigned at = 0;',
    'for (int64_t a : values) for (int64_t b : values) if (!'+name+'_try(a,b,&out) || out != expected[at++]) return 2; }');
}
const input=kernels.join('\n')+'\nint main(){int64_t out; const int64_t values[] = {'+args.join(',')+'};\n'+checks.join('\n')+'\n}\n';
const dir=fs.mkdtempSync(os.tmpdir()+'/raptor-arithmetic-');
try{
  execFileSync(process.env.CXX||'g++',['-std=c++17','-O2','-x','c++','-','-o',dir+'/test'],{input});
  execFileSync(dir+'/test');
  console.log('Arithmetic reductions passed',args.length**2*cases.length,'native comparisons');
}finally{fs.rmSync(dir,{recursive:true,force:true})}
