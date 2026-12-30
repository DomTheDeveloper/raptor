'use strict';
// Exercise the checked program, the public C++ entry (including its word
// specialization), and the GMP implementation against an independent oracle.
// --extended adds mixed operations, uncommon intervals and larger input grids.
const assert=require('node:assert/strict');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const {execFileSync}=require('node:child_process');
const E=require('../src/engine'),VM=require('../src/vm'),emit=require('../src/emit');
const native=process.argv.includes('--native'),extended=process.argv.includes('--extended');
const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
const programs=[];
let cases=0,exact=0;
function check(source,rows){
  const compiled=E.compile(source);
  for(const [x,y,want] of rows){
    const result=VM.execute(compiled,[x,y]);
    assert.equal(result.ok?result.value:result.code,want,source+' at '+[x,y]);
    cases++;
  }
  programs.push({source,rows});
}

// The excluded zero can be either endpoint of a divisor interval. A
// divisor spanning both signs still permits signed MIN / -1 to overflow.
check('def f(x: u8, y: int{-255..0}) -> int{-255..0}:\n    require y != 0\n    return x / y',
  [[255n,-1n,-255n],[5n,-2n,-2n],[255n,0n,'Invalid']]);
const guarded='def f(x: u8, y: u8) -> u8:\n    require y != 0\n    return x / y';
check(guarded,[[255n,1n,255n],[255n,255n,1n],[1n,0n,'Invalid'],[256n,1n,'Invalid']]);
assert.equal(E.check(guarded.replace('    require y != 0\n','')).code,'DivideByZero');
assert.equal(E.check(guarded.replaceAll('u8','i8')).code,'Range');

// The outer Result supplies the range for mixed exact/policy expressions.
// An unconstrained result with no possible error needs a proper diagnostic.
for(const [expr,fn] of [
  ['(x + 1 if x > 0 else y)',(x,y)=>x>0n?x+1n:y],
  ['min(x + 1, y)',(x,y)=>min(x+1n,y)],
  ['max(x + 1, y)',(x,y)=>max(x+1n,y)]
]){
  const source='def f(x: wrap u8, y: int) -> Result[u8]:\n    return '+expr+'?';
  const rows=[];
  for(const x of [0n,1n,254n,255n])for(const y of [-(1n<<140n),-1n,0n,255n,256n,1n<<140n]){
    const z=fn(x,y);
    rows.push([x,y,z<0n?'Underflow':z>255n?'Overflow':z]);
  }
  check(source,rows);
  const err=E.check(source.replace('Result[u8]','Result[int]'));
  assert.equal(err.code,'TypeMismatch',source);
  assert.match(err.message,/No error to propagate/);
}

// A closed, fitting numeric operand takes the other side's policy. Explicit
// int conversions and constants outside the range retain exact arithmetic.
for(const mode of ['wrap','clamp']){
  const header='def f(x: '+mode+' u8, y: int):\n    return x + ';
  for(const one of ['(3 % 2)','(-3 & 3)','abs(-1)','((-3 >> 1) + 3)'])
    check(header+one,[[254n,0n,255n],[255n,0n,mode==='wrap'?0n:255n]]);
  check(header+'int(1)',[[255n,0n,256n]]);
  check(header+'abs(-256)',[[255n,0n,511n]]);
}

const domains=[];
for(const bits of [8n,16n,32n,64n]){
  const half=1n<<(bits-1n);
  domains.push(['i'+bits,-half,half-1n],['u'+bits,0n,2n*half-1n]);
}
if(extended)for(const [lo,hi] of [[1n,12n],[-128n,0n],[-100n,-30n],[20n,100n]])
  domains.push(['int{'+lo+'..'+hi+'}',lo,hi]);
for(const [type,lo,hi] of domains)for(const mode of ['wrap','clamp']){
  const width=hi-lo+1n;
  const fit=mode==='wrap'?x=>((x-lo)%width+width)%width+lo:x=>max(lo,min(hi,x));
  const values=[lo,lo+1n,-2n,-1n,0n,1n,2n,hi-1n,hi];
  if(extended)values.push(lo/2n,lo/3n,-65536n,-128n,-5n,7n,31n,127n,255n,65535n,
    1n<<32n,(1n<<63n)-1n,1n<<63n,hi/2n);
  const inputs=new Set(values.filter(x=>lo<=x&&x<=hi));
  const ops=[
    ['x / y',(x,y)=>x/y],['x % y',(x,y)=>x%y],
    ['(x / y) * y + x % y',(x,y)=>fit(fit(x/y)*y)+fit(x%y)]
  ];
  if(extended)ops.push(
    ['(x + y) * x',(x,y)=>fit(x+y)*x],
    ['(x*y) - (y*x)',()=>0n],
    ['min(x + y, y - x) + x',(x,y)=>min(fit(x+y),fit(y-x))+x],
    ['max(x * y, x - y) - y',(x,y)=>max(fit(x*y),fit(x-y))-y],
    ['(x / y) + x',(x,y)=>fit(x/y)+x],
    ['(x % y) + x',(x,y)=>fit(x%y)+x],
    ['abs(x) + y',(x,y)=>fit(x<0n?-x:x)+y],
    ['x**3 + y',(x,y)=>fit(x**3n)+y],
    ['(x << 7) + y',(x,y)=>fit(x<<7n)+y],
    ['(x >> 3) + y',(x,y)=>fit(x>>3n)+y],
    ['(x + y if x > y else x * y) + x',(x,y)=>fit(x>y?x+y:x*y)+x],
    ['(x << 0) + y',(x,y)=>fit(x)+y],
    ['(x >> 0) + y',(x,y)=>fit(x)+y],
    ['x**0 + y',(x,y)=>fit(1n)+y],
    ['(x * y) + (x / y)',(x,y)=>fit(x*y)+fit(x/y)]
  );
  const T=mode+' '+type;
  for(const [expr,calc] of ops){
    const guard=/[%/]/.test(expr)&&lo<=0n&&hi>=0n;
    const source='def f(x: '+T+', y: '+T+') -> '+T+':\n    '+
      (guard?'require y != 0\n    ':'')+'return '+expr;
    const rows=[];
    for(const x of inputs)for(const y of inputs)
      rows.push([x,y,guard&&y===0n?'Invalid':fit(calc(x,y))]);
    check(source,rows);
  }
}

// Compile generated programs in small batches, each in its own namespace.
// Supply arguments at runtime so GCC cannot precompute the test answers.
function batch(group,dir){
  const headers=new Set(),units=[],calls=[],data=[];
  for(const [i,{source,rows}] of group.entries()){
    const out=emit(source,'raptor_run',{lanes:false});
    assert.ok(out.ok,source+'\n'+out.message);
    for(const inc of out.code.match(/^#include .+$/gm))headers.add(inc);
    units.push('namespace kernel'+i+' {\n'+out.code+'\n}');
    const checks=['raptor_run'];
    if(out.fast){checks.push('raptor_run_exact');exact+=rows.length}
    calls.push('case '+i+': '+checks.map(name=>
      'if (!matches(kernel'+i+'::'+name+'(x,y),x,y,want,'+
      JSON.stringify(source+' via '+name)+')) return 1;').join(' ')+' break;');
    for(const [x,y,want] of rows)data.push([i,x,y,want].join(' '));
  }
  const main=`
template<class A> bool matches(const A &answer, const mpz_class &x, const mpz_class &y,
                               const std::string &want, const char *source) {
  const auto actual = answer ? answer.value.get_str() : std::string(answer.error);
  if (actual == want) return true;
  std::cerr << source << " at " << x << ", " << y
            << " expected " << want << " got " << actual << std::endl;
  return false;
}
int main(){
  mpz_class x, y; std::string want; int id;
  for (int row=0; row<${data.length}; ++row) {
    if (!(std::cin >> id >> x >> y >> want)) return 2;
    switch (id) {
      ${calls.join('\n')}
      default: return 3;
    }
  }
}`;
  fs.writeFileSync(path.join(dir,'check.cpp'),[...headers,...units,main].join('\n'));
  execFileSync(process.env.CXX||'g++',['-std=c++17','-O2','-fsanitize=undefined',
    '-fno-sanitize-recover=all','check.cpp','-pthread','-lgmpxx','-lgmp','-o','check'],{cwd:dir});
  execFileSync(path.join(dir,'check'),[],{input:data.join('\n')+'\n'});
}
if(native){
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-numeric-'));
  try{
    for(let i=0;i<programs.length;i+=24)batch(programs.slice(i,i+24),dir);
    assert.ok(exact>0);
  }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',programs.length,'numeric programs,',cases,'VM comparisons,',
  native?cases:0,'native comparisons,',exact,'additional GMP comparisons');
