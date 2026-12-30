'use strict';
// Grammar boundaries, checked desugaring and a deterministic differential
// corpus. Add --native to run the same observable trace through emitted C++.
const assert=require('node:assert/strict');
const R=require('../src/errors'),E=require('../src/engine'),VM=require('../src/vm');
const main=expr=>'def f() -> int:\n    return '+expr;
let checks=0;
function accept(source,want,args=[],trace=[]){
 const seen=[];
 const result=R.run(source,args,{writeLine:x=>{seen.push(String(x));return true}});
 assert.ok(result.ok,result.code+' '+result.message+'\n'+source);
 assert.equal(result.value,want,source);
 assert.deepEqual(seen,trace,source);
 checks++;
}
function reject(source,code='SyntaxError',line=2){
 const result=R.check(source);
 assert.equal(result.code,code,source);
 assert.equal(result.line,line,source);
 checks++;
}

// A keyword glued to an integer is not a separate token. In particular,
// a malformed binary literal must not turn into two valid expressions.
for(const bad of ['1if true else 9','0x1if true else 9','1 if 2==2and 1==1 else 7',
 '1 if 0b1in range(2) else 4','0x','0b','0b12','0xg','0b_1','0xff_','1__0','2_',
 '1 + (2 * 3]','1 +','1 + π','"unclosed','1\u0000','1 +\t2'])reject(main(bad));
accept('def f():\r\n    print("x#y") # " ignored\r\n    return 0b10_10 + 0Xf_F',265n,[],['x#y']);
accept(main('1'+'_0'.repeat(40)),10n**40n);
for(const n of [62,63,64,4094])accept(main('0x'+'f'.repeat(n)),(1n<<BigInt(4*n))-1n);
reject(main('0x'+'f'.repeat(4095)),'BudgetError');
const named=n=>'def '+'x'.repeat(n)+'() -> int:\n    return 2';
accept(named(64),2n);
reject(named(65),'BudgetError',1);
const deepest=n=>main('('.repeat(n)+'3'+')'.repeat(n));
accept(deepest(40),3n);
reject(deepest(41),'BudgetError');
reject(main('sum(1 for i in range('.repeat(42)+'1'+'))'.repeat(42)),'BudgetError');
reject('def f():\n  return 1');
reject('def f():\n        return 1');
accept(main('1')+'\n'.repeat(254),1n);
reject(main('1')+'\n'.repeat(255),'BudgetError',257);

// Only record constructors admit names. Inlining an intrinsic used to
// discard names before the record checker could see the invalid call.
for(const expr of ['abs(unused=-1)','sum(q=[1,2])','min(x=1,y=2,z=3)','max(x=1,y=2)'])reject(main(expr));
const point='record Point:\n    x: int\n    y: int\n';
accept(point+main('Point(y=2, x=3).x'),3n);
reject(point+main('Point(x=1, x=2).x'),'DuplicateError',5);
reject(point+main('Point(x=1, z=2).x'),'NameError',5);

// Prefix operators, ternaries, chained comparisons and boolean typing.
accept(main('-2 ** 2 + (-2) ** 2'),0n);
accept(main('1 if not not true and false or not 3 < 1 else 5'),1n);
accept(main('1 if not not not false else 5'),1n);
reject('def f(x: int) -> int:\n    return not (not x)','TypeMismatchError');
reject(main('1 + not true'));
accept('def f() -> int:\n    var n=0\n    while true and n < 2:\n        n += 1\n    return n',2n);
const loop=condition=>'halt def f(xs: int[10]) -> int:\n    var i = 0\n    while '+condition+':\n        i += 1\n    return i';
accept(loop('i in xs and i < 10'),2n,[[0,1,3]]);
accept(loop('i in range(len(xs))'),3n,[[0,1,3]]);
const pop=condition=>'def f(x: int) -> int:\n    list xs=[1,2]\n    while '+condition+':\n        break\n    return len(xs)';
accept(pop('pop(xs) == 2 and x == 1'),1n,[0n]);
accept(pop('x == 1 and pop(xs) == 2'),2n,[0n]);
accept(pop('pop(xs) == 2 or x == 1'),1n,[1n]);
accept(pop('x == 1 or pop(xs) == 2'),2n,[1n]);

// A resizing helper's contract belongs before the local copy for its
// standalone analysis, and still has to be established at each call.
const remove='def remove(xs: int[3]) -> int:\n    require len(xs) > 0\n    let item = pop(xs)\n    return item\n';
accept(remove+'def demo() -> int:\n    list ys: int[3] = [7,9]\n    return remove(ys)*10+len(ys)',91n);
reject(remove+'def demo() -> int:\n    list ys: int[3] = []\n    return remove(ys)','RangeError',7);

const log='def log(n: int[0..9]) -> int[0..9]:\n    print(n)\n    return n\n';
// The middle of a chain is copied by the parser. A nested call requires
// the same explicit binding as a call at the root of that expression.
for(const middle of ['log(1)','(1 if log(0)==0 else 0)','[log(1), 2][0]'])
 reject(log+main('1 if 0 < '+middle+' < 2 else 0'),'SyntaxError',5);
accept(log+'def f() -> int:\n    let n = log(1)\n    return 1 if 0 < n < 2 else 0',1n,[],['1']);
accept('def f() -> int:\n    var a: int[=2][=2] = 0\n    list xs=[0,1]\n    a[xs[-1]][pop(xs)] += 1\n    return 10*len(xs)+a[1][1]',11n);
const effects=log+`def demo() -> int:
    var grid: int[=2][=2] = 0
    grid[log(1)][log(0)] += log(3)
    if 1 in [1, log(4), log(5)]:
        grid[0][0] += 1
    if 0 in range(1, log(6)):
        return 0
    list xs = [1,2]
    while pop(xs) == 2 and 0 == 1:
        break
    return grid[0][0] + grid[1][0] + len(xs)`;
const trace=['1','0','3','4','5','6'];
accept(effects,5n,[],trace);
accept(log+main('1 if true or 0 in [log(1), log(2)] else 9'),1n);

// A flat expression can approach the token limit without deep parentheses.
// Subtraction makes a change in evaluation order observable.
const long='def f(x: int) -> int:\n    return x'+'-1'.repeat(2031);
accept(long,-2024n,[7n]);
const printed=require('../src/emit')(long);
assert.ok(printed.ok,printed.message);
assert.ok(printed.code.length>0);

// Check all ordered pairs of ordinary arithmetic operators. The oracle
// independently selects the grouping and uses BigInt truncation. The
// right operand of a quotient or remainder cannot vanish in this corpus.
const ops={
 '+':[1,(a,b)=>a+b],'-':[1,(a,b)=>a-b],
 '*':[2,(a,b)=>a*b],'/':[2,(a,b)=>a/b],'%':[2,(a,b)=>a%b],
};
let differential=0;
for(const [op,[p,f]] of Object.entries(ops))for(const [other,[q,g]] of Object.entries(ops)){
 const source='def f(x: int) -> int:\n    return x '+op+' -7 '+other+' 3';
 for(const optimize of [false,true]){
  const program=E.compile(source,{optimize});
  for(const x of [-1n,0n,1n,-7n,7n,-11n,11n,2n**63n,-(2n**90n)]){
   const expected=p>=q?g(f(x,-7n),3n):f(x,g(-7n,3n));
   assert.equal(VM.execute(program,[x]).value,expected,source+' for '+x);
   differential++;
  }
 }
}

const native=process.argv.includes('--native');
if(native){
 const fs=require('node:fs'),path=require('node:path'),os=require('node:os'),cp=require('node:child_process');
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'raptor-syntax-'));
 try{
  const emitted=require('../src/emit')(effects);
  assert.ok(emitted.ok,emitted.message);
  fs.writeFileSync(path.join(dir,'effects.cpp'),emitted.code);
  cp.execFileSync(process.env.CXX||'g++',['-std=c++17','-O3','-fsanitize=undefined',
   '-fno-sanitize-recover=all','effects.cpp','-lgmpxx','-lgmp','-o','effects'],{cwd:dir});
  const output=cp.execFileSync(path.join(dir,'effects'),[],{encoding:'utf8'});
  assert.equal(output,[...trace,'5',''].join('\n'));
 }finally{fs.rmSync(dir,{recursive:true,force:true})}
}
console.log('PASS',checks,'syntax and evaluation checks,',differential,'VM results'+(native?', native effect trace':''));
