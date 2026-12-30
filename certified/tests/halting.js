'use strict';
// node halting.js [--native] [--src DIR]. The halting machine's answers, its evidence and its limits.
const fs=require('fs'),path=require('path'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),H=require(src+'/halt.js'),R=require(src+'/engine.js');
let checks=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.join(' '))};
const dir=path.join(__dirname,'../../examples/halting'),load=n=>fs.readFileSync(path.join(dir,n+'.rap'),'utf8');
const when=xs=>xs.map(x=>x.when).sort().join(' | ');
// verdict, exact, halting inputs, inputs that never halt
const want={
 halve:['halts',true,'always',''],
 stream:['never',true,'','always'],
 countdown:['depends',true,'n >= 0','n <= -1'],
 even:['depends',true,'n >= 0 and n is even','n <= -1 | n is odd'],
 drift:['depends',true,'n <= 0 | step <= -1','n >= 1 and step >= 0'],
 gcd:['depends',true,'a == b | a >= 1 and b >= 1','a <= 0 and b >= 1 | b <= 0 and a > b | b <= 0 and b > a'],
 fib:['depends',true,'n >= 0','n <= -1'],
 collatz:['unknown',false],
 find:['depends',true]};
for(const f of fs.readdirSync(dir))ok(want[f.replace('.rap','')],'no expectation for',f);
for(const [name,[verdict,exact,halts,never]] of Object.entries(want)){
 const src=load(name),r=H.decide(src);
 ok(r.ok&&r.verdict===verdict&&r.exact===exact,name,r.verdict,r.message);
 if(halts!==undefined){ok(when(r.halts)===halts,name,when(r.halts));ok(when(r.never)===never,name,when(r.never))}
 ok(r.keyword===r.declared,name,'keyword',r.keyword);
 for(const x of [...r.halts,...r.never])ok(x.example&&x.why.length&&!x.why.join().includes('$'),name,JSON.stringify(x,(k,v)=>k==='cell'?0:v));
 if(r.finite)ok(R.check(r.finite).ok,name,'offered program is refused');
 ok(H.report(r).length<4000&&!H.report(r).includes('undefined'),name,'report');
}
// Every program in HALTING.md must give the answer printed below it.
const page=fs.readFileSync(path.join(__dirname,'../HALTING.md'),'utf8'),shown=[...page.matchAll(/```raptor\n([\s\S]*?)```[\s\S]*?```text\n([\s\S]*?)```/g)];
ok(shown.length===19,'examples in HALTING.md');
for(const [,src,text] of shown)if(/^\w+Error/.test(text)){
 const e=R.check(src);ok(!e.ok&&e.code+'Error at line '+e.line+' — '+e.message===text.trimEnd(),'HALTING.md differs\n'+JSON.stringify(e));
}else ok(H.report(H.decide(src)).startsWith(text.trimEnd())&&R.check(src).ok,'HALTING.md differs\n'+H.report(H.decide(src)));
// One input at a time.
for(const [name,args,verdict,value] of [['countdown',[5],'halts','0'],['countdown',[-5],'never'],['even',[7],'never'],['even',[8],'halts','0'],
 ['collatz',[27],'halts','111'],['gcd',[12,18],'halts','6'],['gcd',[0,3],'never'],['find',[1,2],'never'],['fib',[-3],'never'],['fib',[9],'halts']]){
 const r=H.decide(load(name),{args});
 ok(r.ok&&r.verdict===verdict&&(value===undefined||r.value===value),name,args,r.verdict,r.value,r.message);
}
// A counter that is only returned must not hide a repeated state.
ok(/x = \d+/.test(H.decide(load('find'),{args:[1,2]}).why[0])&&!/ n = /.test(H.decide(load('find'),{args:[1,2]}).why[0]),'irrelevant counter shown');
// An answer must not depend on the keyword that was written.
for(const k of ['','halt ','nohalt ','mayhalt ','finite ','open ']){const r=H.decide(load('even').replace('splithalt ',k));ok(r.verdict==='depends',k,r.verdict)}
// Two loops may pass through equal values. Only a return to the same loop repeats.
ok(H.decide('def f(n: int) -> int:\n    var x: int = 1\n    while x == 1:\n        x = n\n    x = 1\n    while x == 1:\n        x = n\n    return x\n',{args:[0]}).verdict==='halts','two loops');
// The example for a proved part may need a long list.
{const r=H.decide('def f(a: int[100]) -> int:\n    var x: int = 0\n    while len(a) > 50:\n        x += 1\n    return x\n');
ok(r.verdict==='depends'&&r.exact&&when(r.never)==='len(a) >= 51',H.report(r))}
// Every call of a sum counts, not only the first.
// x falls and y rises. All small inputs halt, but one far away does not: the proof has to compare both numbers.
{const r=H.decide('def f(n: int) -> int:\n    var x: int = n\n    var y: int = 0\n    while x > 0 or y == 1000:\n        if x > 0:\n            x = x - 1\n            y = y + 1\n    return y\n');ok(r.verdict==='depends'&&r.halts.map(h=>h.when).join()==='n <= 999,n >= 1001',H.report(r))}
{const r=H.decide('def f(n: int) -> int:\n    if n <= 0:\n        return 0\n    return f(n - 1) + f(n + 1)\n');ok(r.verdict==='depends'&&r.exact&&when(r.halts)==='n <= 0'&&when(r.never)==='n >= 1',H.report(r))}
// With a range on every variable, the answer is exact and says which inputs.
{const r=H.decide(load('find')),e='0 to 14 in steps of 2',o='1 to 15 in steps of 2',is=(a,b)=>'seed is '+a+' and goal is '+b;
ok(when(r.halts)===is(e,e)+', or '+is(o,o)&&when(r.never)===is(e,o)+', or '+is(o,e),H.report(r))}
{const slide='def slide(n: int[0..9]) -> int:\n    var x: int[0..9] = n\n    while x > 0:\n        if x < 5:\n            x = x - 1\n        else:\n            x = 5 + (x + 1) % 5\n    return x\n',r=H.decide(slide);
ok(r.verdict==='depends'&&r.exact&&when(r.halts)==='n <= 4'&&when(r.never)==='n >= 5',H.report(r))}
{const r=H.decide('def f(a: int[0..9]) -> int:\n    var x: int[0..9] = a\n    while x != 6:\n        x = x * x % 10\n    return x\n');
ok(r.exact&&when(r.halts)==='a is 2, 4, 6, 8'&&when(r.never)==='a is 0, 1, 3, 5, 7, 9',H.report(r))}
{const r=H.decide('def f(a: int[0..19]) -> int:\n    var x: int[0..19] = a\n    while x != 1:\n        x = x * x % 20\n    return x\n');
ok(r.exact&&when(r.halts)==='a is 1, 3, 7, 9, 11, 13, 17, 19',H.report(r))}
// An empty group of inputs must not stop the machine from trying them all.
{const r=H.decide('def f(a: int[0..5], b: int[-2..1]) -> int:\n    var x: int[-4..4] = b % 5\n    while a + x < b:\n        while a - 6 > a:\n            x = (b - x + x) % 5\n            x = x % 5\n        x = (x + b - (1 - a)) % 5\n    return x + x\n');
ok(r.verdict==='halts'&&r.exact,H.report(r))}
// Slow inputs get a second, longer run.
{const r=H.decide('def f(a: int[0..9]) -> int:\n    var x: int[0..99999] = a\n    while x != 5:\n        x = (x * 21 + 7) % 100000\n    return x\n');
ok(r.verdict==='halts'&&r.exact,H.report(r))}
// No range is given and no single rule fits. The pattern is guessed and then proved for every integer.
{const loop=(test,step,head='')=>'def f(a: int) -> int:\n    var x: int = a\n    while '+test+':\n        '+step+'\n    return x\n';
for(const [src,verdict,halts,never] of [
 [loop('x % 2 == 1','x = x - 2'),'halts','always',''],
 [loop('x != 3','x = (x * 5 + 2) % 16'),'depends','a >= 1 and a is odd','a <= 0, or a is even'],
 [loop('x != 12','x = x % 10'),'depends','a == 12','a <= 11 | a >= 13'],
 [loop('x != 3 and x < 1000','x = 3 * x - 5'),'depends','a >= 3','a <= 2'],
 [loop('x % 7 != 3','x = x + 14'),'depends',undefined,undefined],
 ['def f(a: int) -> int:\n    if a % 2 == 0:\n        return a\n    if a % 3 == 1:\n        return f(a + 1)\n    return f(a / 2)\n','halts','always','']]){
 const r=H.decide(src);
 ok(r.ok&&r.verdict===verdict&&r.exact&&(halts===undefined||when(r.halts)===halts&&when(r.never)===never),H.report(r));
}
// The printed number of trips covers the inputs that were settled by running them.
{const P=require(path.join(src,'predict.js')),R=require(path.join(src,'engine.js'));
const p=P.predict(R.compile('def f(a: int) -> int:\n    var x: int = a\n    while x > 0:\n        if x < 50:\n            x = x - 1\n    return x\n',{optimize:false,probe:{given:[],ghosts:[],effort:20000}}).at(-1));
ok(p&&p.longest>=49,'trips '+p?.longest)}
// Wrong guesses on purpose. Only the proof stands between them and a wrong answer.
{const P=require(path.join(src,'predict.js')),R=require(path.join(src,'engine.js')),good={...P.limits};Object.assign(P.limits,{runs:14,trips:3});
const says=(body,a)=>P.predict(R.compile('def f(a: int) -> int:\n    var x: int = a\n'+body+'    return x\n',{optimize:false,probe:{given:[],ghosts:[],effort:20000}}).at(-1))?.says(a);
for(const [body,a,truth] of [
 ['    while x > 20:\n        x = x + 1\n',30n,'never'],                       // leads to a larger number
 ['    while x > 20:\n        x = 2 * x / 2\n',30n,'never'],                   // leads to itself
 ['    while x > 20:\n        x = 2 * x - 40\n',50n,'never'],                  // smaller at first, larger later
 ['    var y: int = 0\n    while y < x:\n        y = y + 1\n',9n,'halts'],     // x stays, but y moves
 ['    while x != 20:\n        x = x\n',20n,'halts']]){const s=says(body,a);ok(s===undefined||s===truth,body+' '+s)}
Object.assign(P.limits,good)}
// Two inputs without ranges: both answers are regions of the plane.
{const P=require(path.join(src,'regions.js')),R=require(path.join(src,'engine.js')),good={...P.limits},f=(ps,body)=>'def f('+ps.map(p=>p+': int').join(', ')+') -> int:\n'+body;
const ask=s=>P.predict(R.compile(s,{optimize:false,probe:{given:[],ghosts:[],effort:20000}}).at(-1)),sorted=t=>t.split(' | ').map(r=>r.split(' and ').sort().join(' and ')).sort().join(' | '),told=(p,k)=>sorted(p.describe(k).map(x=>x.when).join(' | '));
const gcd=f(['a','b'],'    if a == b:\n        return a\n    if a > b:\n        return f(a - b, b)\n    return f(a, b - a)\n'),
nested=f(['a','b'],'    var x: int = a\n    while x > 0:\n        var y: int = b\n        while y != 0:\n            y = y - 1\n        x = x - 1\n    return x\n'),
meet=f(['a','b'],'    var x: int = a\n    while x != b:\n        x += 2\n    return x\n'),
row=f(['a','b'],'    var x: int = a\n    var y: int = b\n    while x > 3:\n        x = x + 1\n    while y > 4:\n        y = y - 1\n    return y\n'),
once=f(['a','b'],'    var x: int = a\n    while x > 12:\n        var y: int = b\n        while y > 0:\n            y = 0\n        x = x + 1\n    return x\n'),
twice=f(['a','b'],'    if a <= 0 or b <= 0:\n        return b\n    return f(a - 1, b) + f(a, b - 1)\n'),
all=[[gcd,'a == b | a >= 1 and b >= 1','a <= 0 and a != b | a >= 1 and b <= 0'],[nested,'a <= 0 | b >= 0','b <= -1 and a >= 1'],[meet,'a - b is even and a <= b','a - b is odd | a > b'],[row,'a <= 3','a >= 4'],[once,'a <= 12','a >= 13'],[twice,'always','']];
// Guesses from very few runs are often wrong. The answers have to be the same, though the words may differ.
const usual=new Map(),spots=n=>Array.from({length:400},(_,i)=>Array.from({length:n},(_,j)=>BigInt((i*(2*j+3)*7+(i>>j)*5+j*3)%19-9)));
const agree=(p,s,h,n)=>{
 if(!usual.has(s)){usual.set(s,p);return told(p,'halts')===sorted(h)&&told(p,'never')===sorted(n)}
 return spots(p.inputs.length).every(v=>p.says(v)===usual.get(s).says(v)&&['halts','never'].every(k=>p.describe(k).some(x=>x.holds(v))===(p.says(v)===k)))};
for(const [side,trips] of [[good.side,good.trips],[2,4],[3,8]]){Object.assign(P.limits,{side,trips,far:side===good.side,near:side===good.side?good.near:8});
  for(const [s,h,n] of all){const p=ask(s);ok(p&&agree(p,s,h,n),'regions',s,p&&told(p,'halts')+' / '+told(p,'never'))}}
Object.assign(P.limits,good);
const g=ask(gcd),big=10n**40n;ok(g.says([big,big+1n])==='halts'&&g.says([big,0n])==='never'&&g.says([-big,-big])==='halts'&&g.says([-big,1n])==='never');
// No region of this kind describes these. The predictor has to stay silent.
for(const s of [f(['a','b'],'    var y: int = b\n    while y != 3:\n        y = y + a\n    return y\n'),f(['a','b'],'    var x: int = a\n    while x > 1:\n        if x % 2 == 0:\n            x = x / 2\n        else:\n            x = 3 * x + 1\n    return x\n')])ok(ask(s)===null,s);
// The machine gives each region a reason and an example.
{const r=H.decide(nested);ok(r.verdict==='depends'&&r.exact&&[...r.halts,...r.never].every(x=>x.example&&x.why.length),H.report(r))}
ok(H.decide(meet,{args:[4,big+1n]}).verdict==='never');
// Any number of inputs. Splitting by the sign of each would take 2 to the power n cells.
const names=n=>Array.from({length:n},(_,i)=>'a'+i),list=(xs,x)=>xs.map((v,i)=>i+1===xs.length?v:v+x).join('');
const sum=n=>f(names(n),'    var x: int = '+list(names(n),' + ')+'\n    while x != 0:\n        x -= 1\n    return x\n'),
line=n=>f(names(n),names(n).map((v,i)=>'    var x'+i+': int = '+v+'\n').join('')+names(n).map((v,i)=>'    while x'+i+' != 0:\n        x'+i+' -= 1\n').join('')+'    return x0\n'),
turn=n=>f(names(n),'    if a0 < 0:\n        return a0\n    return f('+list([...names(n).slice(1),'a0 - 1'],', ')+')\n'),
order=n=>f(names(n),'    var x: int = 0\n    while '+list(names(n).slice(1).map((v,i)=>'a'+i+' > '+v),' or ')+':\n        x += 1\n    return x\n'),
tree=n=>f(names(n),'    if '+list(names(n).map(v=>v+' <= 0'),' or ')+':\n        return 0\n    return '+list(names(n).map((_,i)=>'f('+list(names(n).map((v,j)=>i===j?v+' - 1':v),', ')+')'),' + ')+'\n'),
sums=n=>list(names(n),' + ');
for(const [src,h,n] of [[sum(3),sums(3)+' >= 0',sums(3)+' <= -1'],[sum(12),sums(12)+' >= 0',sums(12)+' <= -1'],
 [line(4),'a0 >= 0 and a1 >= 0 and a2 >= 0 and a3 >= 0','a0 <= -1 | a1 <= -1 | a2 <= -1 | a3 <= -1'],[turn(5),'always',''],
 [order(5),'a0 <= a1 and a1 <= a2 and a2 <= a3 and a3 <= a4','a0 > a1 | a1 > a2 | a2 > a3 | a3 > a4'],[tree(6),'always','']])
 for(const side of [good.side,3]){Object.assign(P.limits,{side,far:side===good.side});const p=ask(src);ok(p&&agree(p,src,h,n),'many inputs',src,p&&told(p,'halts')+' / '+told(p,'never'))}
Object.assign(P.limits,good);
{const r=H.decide(sum(65));ok(r.ok===false&&/At most 64/.test(r.message),'65 inputs are refused',r.message)}
// Small inputs suggest a quantity that falls. Beyond 20 it does not, and the proof has to see that.
for(const [s,h,n] of [[f(['a','b'],'    var x: int = a\n    var y: int = b\n    while x > 0 or y > 0:\n        if y > 0:\n            y -= 1\n            if x > 20:\n                x += 1\n        else:\n            x -= 1\n            if x > 20:\n                y = 5\n    return x\n'),[[3,3],[0,9],[-4,2]],[[30,0],[25,3],[90,-1]]],
 [f(['a','b','c'],'    var x: int = a + b + c\n    while x != 0:\n        if x > 0:\n            x -= 1\n        else:\n            if x > -20:\n                x += 1\n            else:\n                x -= 1\n    return x\n'),[[3,3,3],[-9,-2,-3],[50,1,-9]],[[-20,0,0],[-30,5,1],[9,-60,2]]],
 [f(['a','b'],'    var x: int = a\n    var y: int = b\n    while x > 0:\n        if x > 20:\n            x = x\n        else:\n            x -= 1\n    return y\n'),[[3,3],[20,9],[-4,2]],[[30,0],[21,3],[90,-1]]]])
 for(const some of [{},{side:2,far:false},{side:3,far:false},{side:2,far:false,trips:8}]){Object.assign(P.limits,good,some);const p=ask(s);
  if(p)ok(h.every(v=>p.says(v.map(BigInt))==='halts')&&n.every(v=>p.says(v.map(BigInt))==='never'),'a quantity that only seems to fall',s,JSON.stringify(some));else ok(some.side,'not predicted',s)}
Object.assign(P.limits,good);
{const v=names(12).map((_,i)=>i?1n:-11n),p=ask(sum(12));ok(p.says(v)==='halts'&&p.says([-12n,...v.slice(1)])==='never'&&p.says([10n**40n-11n,...v.slice(1)])==='halts');
const r=H.decide(sum(12));ok(r.verdict==='depends'&&r.exact&&r.halts[0].example&&R.check(r.finite).ok,H.report(r));
const go=R.run(sum(20).replace(') -> int:',') -> int:\n    require '+sums(20)+' >= 0'),names(20).map(()=>2n));ok(go.ok&&go.value===0n,'twenty inputs run',go.message)}
}
// Endless streams: every answer of every read counts. "The stream decides" needs one stream of each kind.
{const read=(b,end,err)=>'        match read_byte():\n'+[['ok(b)',b],['err(EndOfFileError)',end],['err(ReadError)',err||['return -1']]].map(([t,l])=>'            '+t+':\n'+l.map(x=>'                '+x+'\n').join('')).join('');
const f=(ps,start,test,...arms)=>'def f('+ps.map(p=>p+': int').join(', ')+') -> int:\n    var x: int = '+start+'\n    while '+test+':\n'+read(...arms)+'    return x\n';
const P=require(path.join(src,'regions.js')),good={...P.limits},all=[
 [f(['n'],'n','x > 0',['if b == 10:','    x -= 1'],['return x']),'n <= 0','','n >= 1'],
 [f(['n'],'n','x != 0',['x = x - 1'],['x = x - 1'],['x = x - 1']),'n >= 0','n <= -1',''],
 [f(['n'],'0','x < n',['x = x + b'],['return x']),'n <= 0','','n >= 1'],
 [f(['n'],'0','x < n',['x = x + b + 1'],['return x']),'always','',''],
 [f([],'0','x >= 0',['x = x + b'],['x = x + 1'],['x = x + 1']),'','always',''],
 [f([],'0','x == 0',['if b != 32:','    x = b'],['return -1']),'','','always'],
 [f(['a','c'],'a','x > 0',['if b == 43:','    x = x + 1','else:','    x = x - c'],['x = x - 1'],['x = x - 1']),'a <= 0','','a >= 1'],
 [f(['a'],'a','x != 0',['x = x - 2'],['x = x - 4'],['x = x - 2']),'a == 0','a <= -1 | a is odd','a >= 0 and a != 0 and a is even'],
 [f(['a'],'a','x != 5',['x = b'],['x = 6'],['x = 6']),'a == 5','','a != 5'],
 [f(['a'],'a','x < 0 or x > 5',['if x > 5:','    x += 1'],['if x > 5:','    x += 1','else:','    x = 0'],['x += 1']),'0 <= a <= 5','a >= 6','a <= -1'],
 [f(['a'],'a','x > 0 or x < -5',['if x < -5:','    x -= 1'],['if x < -5:','    x -= 1','else:','    x = 0'],['x -= 1']),'-5 <= a <= 0','a <= -6','a >= 1'],
 [f(['a'],'a','x != 500',['x = b'],['x = 6'],['x = 6']),'a == 500','a != 500','']];
for(const [s,h,n,m] of all){const r=H.decide(s),t=xs=>xs.map(x=>x.when).join(' | ');
 // A byte has no upper limit in the proof, so the last program may stay open, but it may not be wrong.
 if(s.includes('500')){ok(!r.mixed?.length&&r.verdict!=='halts',H.report(r));continue}
 ok(r.ok&&r.exact&&t(r.halts)===h&&t(r.never)===n&&t(r.mixed||[])===m,'stream',s,H.report(r));
 for(const x of r.mixed||[])ok(x.ends&&x.runs,'example streams',H.report(r))}
const one=(s,...a)=>H.decide(s,{args:a});
ok(one(all[0][0],-3).verdict==='halts'&&one(all[0][0],3).verdict==='depends'&&one(all[1][0],-1).verdict==='never'&&/It halts if it reads: end of file/.test(H.report(one(all[0][0],3))),'one input and a stream');
// A stream with a fixed length would end these runs. An endless one does not have to.
ok(/runs forever if it reads: 0 again and again/.test(H.report(H.decide(all[0][0]))));
// The same with a guesser that hears only one answer, or sees very little. The proof has to notice the others.
const down=['x -= 1'],stay=['x = x'],traps=[f(['a'],'a','x > 0',down,stay,down),f(['a'],'a','x > 0',down,down,stay),f(['a'],'a','x > 0',['if b == 0:','    x -= 1'],down,down),
 f(['a'],'a','x > 0',['if b != 0:','    x -= 1'],down,down),f(['a'],'a','x > 0',['if x > 20:','    x += 1','else:','    x -= 1'],['if x > 20:','    x += 1'],stay),
 f(['a'],'a','x > 0',['if x == 7:','    x = 7','else:','    x -= 1'],down,stay)];
const near=Array.from({length:61},(_,i)=>i-30),sides=s=>{const r=H.decide(s);return [r,near.map(a=>r.side([BigInt(a)])?.verdict)]};
let kept=0,none=0;
for(const s of [...all.filter(x=>/a: int\)|n: int\)/.test(x[0])&&!x[0].includes('500')).map(x=>x[0]),...traps]){
 Object.assign(P.limits,good);const [r,want]=sides(s);ok(r.exact,'trap',s,H.report(r));let k=0;
 for(const some of [{only:[0]},{only:[1]},{only:[0,'EndOfFileError']},{only:['ReadError']},{side:2,far:false},{side:3,far:false,trips:4},{side:2,far:false,only:[10]}]){
  Object.assign(P.limits,good,some);const [r,got]=sides(s+'\n'.repeat(++k));
  got.forEach((x,i)=>x==='unknown'?none++:(kept++,ok(x===want[i],'a wrong guess was believed',s,JSON.stringify(some),near[i],x,want[i],H.report(r))))}}
ok(kept>1000&&none>100,'the starved guesser should be right at times and silent at times',kept,none);
Object.assign(P.limits,good);
// Byte 77 keeps this one going. The guesser does not try 77, so it may not say "halts".
ok(H.decide('def f() -> int:\n    var x: int = 0\n    while x == 0:\n'+read(['if b * 5 != 385:','    x = 1'],['x = 1'],['x = 1'])+'    return x\n').verdict==='unknown','an answer that was not tried');
}
// Collatz has no known proof, and powers of three have no such pattern. Neither may be claimed.
for(const src of [load('collatz'),loop('x != 3','x = x / 3')])ok(!H.decide(src).exact,'claimed too much')}
{const r=H.decide(loop('x != 12','x = x - 5'),{args:[10n**30n]});function loop(t,s){return 'def f(a: int) -> int:\n    var x: int = a\n    while '+t+':\n        '+s+'\n    return x\n'}
ok(r.verdict==='never',H.report(r))}
// Still refused, or answered with care.
const w=(test,step,head='def f(n: int) -> int:')=>head+'\n    var x: int = n\n    while '+test+':\n        x = '+step+'\n    return x\n';
for(const [src,verdict] of [[w('x * x >= 0','x + 1'),'never'],[w('x > 0','x / 2'),'halts'],[w('x != 0','x / 2'),'halts'],[w('x > 0','x'),'depends'],
 [w('x > 10','x + 1'),'depends'],[w('x != 5','x - 1'),'depends'],[w('x % 2 == 0','x + 2'),'depends'],[w('x > 0','x - 1','def f(n: int[-5..-1]) -> int:'),'halts'],
 ['def f(n: int) -> int:\n    while true:\n        if n > 3:\n            return n\n','depends'],
 ['def f(n: int) -> int:\n    return f(n)\n','never']]){
 const r=H.decide(src);ok(r.ok&&r.verdict===verdict,src,r.verdict,r.message);
}
ok(!H.decide('def f(n: int) -> int:\n    return 1 / n\n').ok,'an unsafe program is refused first');
ok(H.decide(load('countdown'),{args:[1,2]}).code==='Arity','arity');
ok(H.decide(load('collatz'),{args:[0]}).code==='Invalid','input outside the contract');
// Inputs that no proof settles must be named, not forgotten.
{const r=H.decide('def f(a: int) -> int:\n    if a % 3 == 1:\n        return a\n    return f(a / 3)\n');
 ok(r.ok&&!r.exact&&when(r.unknown.map(when=>({when})))==='a >= 4 and a leaves 0 when divided by 3 | a >= 4 and a leaves 2 when divided by 3','an open part is named',r.exact,r.unknown)}
// Tail recursion is now a loop for the ordinary checker too.
const tails=[
 ['def gcd(a: int, b: int) -> int:\n    require a >= 1 and b >= 1\n    if a == b:\n        return a\n    if a > b:\n        return gcd(a - b, b)\n    return gcd(a, b - a)\n',[[12,18],[7,7],[1,9],[270,192]],a=>{let [x,y]=a;while(y)[x,y]=[y,x%y];return BigInt(x)}],
 ['def pow(b: int, e: int, r: int) -> int:\n    require e >= 0\n    if e == 0:\n        return r\n    if e % 2 == 1:\n        return pow(b * b, e / 2, r * b)\n    return pow(b * b, e / 2, r)\n',[[3,0,1],[3,13,1],[-2,31,5],[7,100,1]],([b,e,r])=>BigInt(b)**BigInt(e)*BigInt(r)],
 ['def swap(a: int, b: int, n: int) -> int:\n    require n >= 0\n    if n <= 0:\n        return a - b\n    if n > 50:\n        return swap(b, a, n - 2)\n    return swap(b, a + 1, n - 1)\n',[[1,2,0],[1,2,1],[5,9,7],[3,8,61]],([a,b,n])=>{while(n>0)[a,b,n]=n>50?[b,a,n-2]:[b,a+1,n-1];return BigInt(a-b)}]];
for(const [src,cases,f] of tails)for(const c of cases){const r=R.run(src,c);ok(r.ok&&r.value===f(c),src,c,r.value,r.message)}
// First a stops rising, and only then does b count. The reason has to say it in this order.
{const r=H.decide(`def f(a: int, b: int) -> int:
    if a == 1:
        return a
    if b >= 4:
        return f(b % 2, -1 * b + 2)
    return f(a + 1, b / 3)
`);ok(/-\(a\) never rises and has a floor\. So it does not change from some trip on\. Then each trip gets closer to b <= -1/.test(r.halts[0].why[0]),'the order of a reason',r.halts[0].why)}
// A shorter reason is looked for with weaker claims. What can only run under these is not taken for code that runs.
{const r=H.decide(`def main(xs: int[0..4][4], n: int[0..3], m: int[0..4]) -> int:
    var a: bool[=5] = false
    var bad = 0
    for x in xs:
        a[x] = true
    a[n] = true
    var f = 0
    var v = 0
    while v < 5:
        if v < 0 or v >= 5:
            break
        if a[v]:
            f = v
        if n != 2:
            v += 1
    assert f >= 0
    return f
`);ok(r.verdict==='depends'&&r.never.length===1&&/v == 0 holds before the first trip/.test(r.never[0].why[0]),'the reason of an endless loop',r.verdict,r.never.map(x=>x.why))}
if(process.argv.includes('--native')){
 const os=require('os'),cp=require('child_process'),emit=require(src+'/emit.js'),d=fs.mkdtempSync(path.join(os.tmpdir(),'halting-'));
 try{
  for(const [i,[src,cases,f]] of tails.entries()){
   const e=emit(src);ok(e.ok,'emit',e.message);
   const file=path.join(d,i+'.cpp'),exe=path.join(d,''+i);fs.writeFileSync(file,e.code);
   cp.execFileSync('g++',['-std=c++17','-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all',file,'-lgmpxx','-lgmp','-o',exe],{stdio:'inherit'});
   for(const c of cases){const out=cp.execFileSync(exe,c.map(String),{env:{...process.env,ASAN_OPTIONS:'detect_leaks=0'}}).toString().trim();ok(BigInt(out)===f(c),'native',src,c,out)}
  }
 }finally{fs.rmSync(d,{recursive:true,force:true})}
}
console.log('PASS '+checks+' halting checks.');
