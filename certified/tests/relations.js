'use strict';
// Logic, relations between variables, local arrays, recurrences and input requirements.
const fs=require('fs'),os=require('os'),path=require('path'),cp=require('child_process'),R=require('../src/errors'),emit=require('../src/emit');
let checks=0;
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-rel-')),jobs=[];
const same=(got,want,what)=>{checks++;if(got!==want)throw Error(what+'\nwanted '+want+'\ngot    '+got)};
// yes: accepted, with [arguments, answer or error name] pairs for the interpreter and the native program.
function yes(src,...cases){
 const c=R.check(src);same(c.ok?'accepted':c.code+' '+c.message,'accepted',src);
 const e=emit(src);same(e.ok,true,src);jobs.push([src,e.code,cases]);
 for(const [args,want] of cases){const r=R.run(src,args);same(r.ok?String(r.value):r.code,String(want),src+JSON.stringify(args))}
}
// Only a halting claim needs a halting proof.
const no=(src,code)=>{const c=R.check(code==='UnboundedError'?src.replace('def main','halt def main'):src);same(c.ok?'accepted':c.code,code,src)};
const main=(params,...body)=>'def main('+params+') -> int:\n'+body.map(s=>'    '+s+'\n').join('');
// Precedence: or, and, not, comparison. The right side runs only when it matters.
yes(main('a: int, b: int','if a == 1 or b == 1 and a == 2:','    return 1','return 0'),[[1,0],1],[[2,1],1],[[3,1],0]);
yes(main('a: int, b: int','if not a < b and b != 0 and a / b > 1:','    return 1','return 0'),[[6,2],1],[[6,0],0],[[1,2],0]);
yes(main('a: int','if a == 0 or 10 / a == 5:','    return 1','return 0'),[[0],1],[[2],1],[[3],0]);
no(main('a: int','if a != 0 or 10 / a == 5:','    return 1','return 0'),'DivideByZeroError');
no(main('a: int','if a and a > 1:','    return 1','return 0'),'TypeMismatchError');
no(main('a: int','let and: int = a','return a'),'SyntaxError');
// Local arrays: every position is checked, inputs stay read-only.
yes(main('n: int','require n >= 0 and n < 3','var a: int[=3] = 7','a[n] = 1','a[n] += 4','return a[0] * 100 + a[1] * 10 + a[2]'),[[0],577],[[2],775],[[3],'InvalidError']);
yes(main('n: int','var a: int[=3] = 1','for x in a:','    a[2] += x','return a[2]'),[[0],6]);
no(main('n: int','var a: int[=3] = 0','a[3] = 1','return a[0]'),'OutOfBoundsError');
no(main('n: int','var a: int[=3] = 0','a[n] = 1','return a[0]'),'OutOfBoundsError');
yes(main('a: int[=3]','a[0] = 1','return a[0]'),[[[5,6,7]],1]);
no(main('n: int','var a: int[=3] = 0','return a'),'TypeMismatchError');
// Requirements between inputs: checked on entry, assumed inside, proved at calls.
const gap='def gap(a: int, b: int) -> int:\n    require a < b\n    return 100 / (b - a)\n';
yes(gap,[[1,3],50],[[3,3],'InvalidError'],[[4,3],'InvalidError']);
yes(gap+main('x: int, y: int','if x < y:','    return gap(x, y)','return gap(y, x + 1)'),[[1,5],25],[[5,5],100]);
no(gap+main('x: int, y: int','return gap(x, y)'),'RangeError');
yes(main('a: int[4], i: int','require i >= 0 and i < len(a)','return a[i]'),[[[5,6],1],6],[[[5,6],2],'InvalidError'],[[[],0],'InvalidError']);
no(main('a: int, b: int','require a < b','if a <= 0:','    return 0','return main(a - 1, b)'),'ContractError');
// Recurrences keep only what they need. Bases must cover every value reached.
const fib=(...bases)=>main('n: int','require n >= 0',...bases,'return main(n - 1) + main(n - 2)');
yes(fib('if n <= 1:','    return n'),[[0],0],[[1],1],[[90],'2880067194370816120'],[[300],String((()=>{let a=0n,b=1n;for(let i=0;i<300;i++)[a,b]=[b,a+b];return a})())]);
no(fib('if n == 0:','    return 0'),'UnboundedError');
no(fib('if n == 1:','    return 1'),'UnboundedError');
no(main('n: int','if n == 0:','    return 0','if n == 1:','    return 1','return main(n - 1) + main(n - 2)'),'UnboundedError');
// Loops that need two variables, and near misses.
const search=(start,step)=>main('a: int[9], x: int','var lo: int = '+start,'var hi: int = len(a)','while lo < hi:','    let m: int = (lo + hi) / 2','    if a[m] < x:','        lo = '+step,'    else:','        hi = m','return lo');
yes(search('0','m + 1'),[[[1,3,5],4],2],[[[],4],0],[[[1,3],9],2]);
no(search('0','m'),'UnboundedError');
// Division truncates: from lo = -1, hi = 0 the middle is 0 and nothing moves.
no(search('-9','m + 1'),'UnboundedError');
no(main('n: int','require n >= 1','var x: int = n','while x != 1:','    if x % 2 == 0:','        x = x / 2','    else:','        x = 3 * x + 1','return x'),'UnboundedError');
// Declared ranges and output contracts.
yes('def main(p: int, q: int) -> int:\n    require p <= q\n    ensure result >= p and result <= q\n    return p + (q - p) / 2\n',[[1,4],2],[[-5,-4],-5]);
no('def main(p: int, q: int) -> int:\n    require p <= q\n    ensure result > p\n    return p + (q - p) / 2\n','CounterexampleError');
// Longer inputs.
yes('def main(a: int[1000000]) -> int:\n    var s: int = 0\n    for x in a:\n        s += x\n    return s\n',[[Array.from({length:5000},(_,i)=>i)],12497500]);
// The solver calls a system impossible only if no integer point in a box satisfies it.
{
 const {infeasible}=require('../src/relations');let seed=7,impossible=0;
 const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n};
 for(let k=0;k<6000;k++){
  const rows=Array.from({length:2+rnd(5)},()=>[rnd(15)-7,rnd(7)-3,rnd(7)-3,rnd(7)-3]);
  const facts=rows.map(([c,...a])=>({c:BigInt(c),t:new Map(a.map((x,i)=>['xyz'[i],BigInt(x)]).filter(x=>x[1]))}));
  if(!infeasible(facts,()=>{}))continue;
  impossible++;
  for(let x=-7;x<8;x++)for(let y=-7;y<8;y++)for(let z=-7;z<8;z++)
   if(rows.every(([c,a,b,d])=>c+a*x+b*y+d*z>=0))throw Error('Solver missed '+[x,y,z]+' in '+JSON.stringify(rows));
 }
 checks+=impossible;if(impossible<200)throw Error('Too few impossible systems: '+impossible);
}
// One native build for every accepted program.
const runs=process.argv.includes('--native')?jobs:[];
Promise.all(runs.map(([src,code,cases],i)=>new Promise((done,fail)=>{
 const f=path.join(dir,'p'+i);fs.writeFileSync(f+'.cpp',code);
 cp.execFile('g++',['-std=c++17','-O1','-w',f+'.cpp','-lgmpxx','-lgmp','-o',f],e=>{
  if(e)return fail(e);
  try{for(const [args,want] of cases){
   const r=cp.spawnSync(f,args.map(x=>JSON.stringify(x)),{encoding:'utf8'});
   same((r.stdout||r.stderr).trim(),String(want),'native '+src);
  }done()}catch(x){fail(x)}
 });
}))).then(()=>console.log('PASS '+checks+' checks of logic, the solver, relations, local arrays, recurrences and input requirements'+(runs.length?', natively too.':'.')),e=>{console.error(e.message);process.exitCode=1})
 .finally(()=>fs.rmSync(dir,{recursive:true}));
