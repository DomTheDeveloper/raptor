'use strict';
// node decided.js [PART/PARTS] [--src DIR]. Limits that differ by input, loops with two numbers, nests, squares and log log n, all against real runs.
const path=require('path'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),R=require(src+'/engine.js'),C=require(src+'/cost.js'),T=require(src+'/theory.js'),V=require(src+'/vm.js'),Fate=require(src+'/fate.js');
const which=process.argv.slice(2).find(x=>/^\d+\/\d+$/.test(x)),[part,parts]=which?which.split('/').map(Number):[0,1];
let checks=0,turn=0;const text=w=>typeof w==='string'?w:JSON.stringify(w,(k,v)=>typeof v==='bigint'?String(v):v),ok=(x,...why)=>{checks++;if(!x)throw Error(why.map(text).join(' '))},mine=()=>turn++%parts===part;
// This suite intentionally studies programs with nonterminating inputs.
const def=(head,...body)=>'mayhalt def '+head+' -> int:\n'+body.map(l=>'    '+l).join('\n')+'\n';
const one=(t,...b)=>def('f(n: int)','var x = n','while '+t+':',...b.map(l=>'    '+l),'return x');
const two=(x,y,t,u,v)=>def('f(n: int)','var x = '+x,'var y = '+y,'while '+t+':','    let z = '+u,'    y = '+v,'    x = z','return x');
const nest=(s,t,u,...first)=>def('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = '+s,'    while '+t+':',...first.map(l=>'        '+l),'        j = '+u,'        c += 1','return c'),out=['if j < 2:','    return c'];
const run=(fns,args,most=200000)=>{const M={};let over=false;const r=V.execute(fns,args,{meter:M,trip:()=>(over=(M.steps||0)>most)});return {...M,ok:r.ok,over,invalid:r.code==='Invalid'}};
// ---- Both sides for every input.
const some=[1n,2n,3n,5n,9n,31n,64n,100n,257n,1000n,1500n];
const programs=[
 ['squares are fast',nest('0','j < n','j * j + 1'),'Θ(n log log n)'],
 ['squares up to i',nest('1','j < i','j * j + 1'),'Θ(n log log n)'],
 ['squares in the test too',nest('0','j * j < i','j * j + 1'),'Θ(n log log n)'],
 ['squares up to n / i',nest('0','j * i < n','j * j + 1'),'Θ(n)'],
 ['squares from i',nest('i','j < n','j * j + 1'),'Θ(n)'],
 ['one squared number',def('f(n: int)','var j = 0','var c = 0','while j < n:','    j = j * j + 1','    c += 1','return c'),'Θ(log log n)'],
 ['squares and more',def('f(n: int)','var j = 2','var c = 0','while 3 * j * j + 5 < n:','    j = 2 * j * j + 3 * j + 7','    c += 1','return c'),'Θ(log log n)'],
 ['down from n',nest('n','i % j != 0','j - 1',...out),'Θ(n^2)'],
 ['halves that seldom divide',nest('n','i % j != 0','j / 2',...out),'Θ(n log n)'],
 ['up from i below n / i',nest('i','j * i < n','j + 1'),'Θ(n log n)'],
 ['doubles from i',nest('i','j < n','2 * j'),'Θ(n)'],
 ['roots with a number that falls',nest('0','j * j < i','j - 1'),'Θ(n^1.5)'],
 ['no room for a trip',nest('n','j < n','2 * j'),'Θ(n)'],
 ['one trip less than none',def('f(n: int)','require n >= 0','var j = n','var c = 0','while j < n + 1:','    j = j * j + 2','    c += 1','return c'),'Θ(1)'],
 ['roots with a number that falls from 1',nest('1','j * j < i','j - 1'),'Θ(n^1.5)'],
 ['the same way for all large inputs',nest('2','i % j != 0','j - i',...out),'Θ(1)'],
 ['squares against a number',one('x * x < 1000','x = x - 1'),'Θ(1)'],
 ['squares against a number, 2',one('1000 > x * x','x = x - 2'),'Θ(1)'],
 ['two numbers that cross',two('n','0','x > y','x - 1','y + 1'),'Θ(n)'],
 ['a sum against a sum',two('1','n','x < y','x + y','y + 1'),'Θ(1)'],
];
for(const [name,s,time] of programs)if(mine()){
 const r=C.study(s,{runs:false}).functions[0],fns=R.compile(s),f=fns[0],find=n=>fns.find(g=>g.name===n);ok(r.both?.time.big===time&&r.both.time.exact!==false,name,r.both,'expected',time);
 const l=C.limits(f,find,R.decl),both=C.sides(f,find,R.decl,l);
 for(const n of [...some,0n,-1n,-7n,-40n,...time.includes('log log n)')&&!time.includes('n log')?[1n<<40n,1n<<300n]:[]]){
  const M=run(fns,[n],3000000);if(M.over||M.invalid)continue;ok(M.ok,name,n,M);const z=C.sizing(f,[n]),least=both.time.from?.([n]);
  ok(M.steps<=C.evaluate(l.time,z)&&M.peak<=C.evaluate(l.space,z),name,n,M,C.evaluate(l.time,z));if(least!=null)ok(M.steps>=least-1e-6,name,n,M,'at least',least);
 }
}
// ---- Inputs in groups: each group ends within its limit, or never.
const holds=(when,n)=>when==='always'||when.split(', or ').some(w=>w.split(' and ').every(p=>{
 let m;const mod=(n,k)=>((n%k)+k)%k;
 if(m=/^n is (even|odd)$/.exec(p))return mod(n,2n)===(m[1]==='even'?0n:1n);
 if(m=/^n leaves ([\d, or]+) when divided by (\d+)$/.exec(p))return m[1].split(/, | or /).some(r=>mod(n,BigInt(m[2]))===BigInt(r));
 if(m=/^n is (-?\d+) to (-?\d+)$/.exec(p))return n>=BigInt(m[1])&&n<=BigInt(m[2]);
 if(m=/^n is ([-\d, to]+(?: or -?\d+)?)$/.exec(p))return m[1].split(/, | or /).some(v=>{const [a,b]=v.split(' to ');return b?n>=BigInt(a)&&n<=BigInt(b):n===BigInt(v)});
 if(m=/^n (<=|>=|==|<|>|!=) (-?\d+)$/.exec(p)){const v=BigInt(m[2]);return {'<=':n<=v,'>=':n>=v,'==':n===v,'<':n<v,'>':n>v,'!=':n!==v}[m[1]]}
 if(m=/^(-?\d+) <= n <= (-?\d+)$/.exec(p))return n>=BigInt(m[1])&&n<=BigInt(m[2]);
 throw Error('cannot read '+p)}));
// What a printed limit such as 7 n log log n + 3 sqrt(n) + 26 says for n.
const worth=(s,n)=>{const z=Number(n<0n?-n:n||1n),d=v=>BigInt(v).toString(2).length;return s.replace(/ steps?| words?/g,'').split(' + ').reduce((sum,t)=>{let v=1;t=t.replace(/log log n/g,()=>(v*=d(d(z)),'')).replace(/log\(n\)\^(\d+)/g,(_,k)=>(v*=d(z)**+k,'')).replace(/log n/g,()=>(v*=d(z),'')).replace(/sqrt\(n\)/g,()=>(v*=Math.sqrt(z),'')).replace(/n\^([\d.]+)/g,(_,k)=>(v*=z**+k,'')).replace(/\bn\b/g,()=>(v*=z,'')).replace(/[*\s,]/g,'');if(t&&!/^[\d.]+$/.test(t))throw Error('cannot read '+s);return sum+v*(t?+t:1)},0)};
const groups=[
 ['twice as fast one way',one('x > 0','if x % 2 == 0:','    x = x / 2','else:','    x = x + 1')],
 ['five classes',one('x > 0','if x % 5 == 0:','    x = x - 5','else:','    x = 2 * x')],
 ['odd falls by 3',one('x != 1','if x % 2 == 0:','    x = x - 1','else:','    x = x + 3')],
 ['thirds down or up',one('x != 1','if x % 3 == 0:','    x = 3 * x - 1','else:','    x = x / 2')],
 ['a class that never ends',one('x > 0','if x % 3 == 0:','    x = x - 3','else:','    x = 5 * x + 1')],
 ['the same down to 1',one('x > 1','if x % 3 == 0:','    x = x - 3','else:','    x = 5 * x + 1')],
 ['squares of odd numbers',one('x * x < 1000','x = 2 * x + 1')],
 ['halves of squares',one('x * x < 1000','x = x / 2')],
 ['down to 2, up from odd numbers',one('x > 1','if x % 2 == 0:','    x = x - 2','else:','    x = 5 * x + 1'),['Θ(n)']],
 ['down from even numbers, long',one('x > 0','if x % 2 == 0:','    x = 5 * x + 1','else:','    x = x - 2'),['Θ(n)']],
 ['down by 3 or half',one('x != 1','if x % 2 == 0:','    x = x - 3','else:','    x = x / 2'),['Θ(log n)']],
 ['up by 3 or half',one('x != 1','if x % 2 == 0:','    x = x + 3','else:','    x = x / 2'),['Θ(log n)','Θ(log n)']],
 ['a third or down by 2',one('x != 1','if x % 3 == 0:','    x = x / 3','else:','    x = x - 2'),['Θ(log n)']],
 ['they meet',two('n','0','x != y','x - 1','y + 1'),['Θ(n)']],
 ['they meet below',two('1','n','x != y','x - 1','y + 1'),['Θ(n)']],
 ['up to 0 by 3',one('x != 0','x = x + 3'),['Θ(n)']],
 ['few inputs end',two('n','1','x != y','2 * x','y - 1'),['Θ(1)']],
 ['three inputs end',two('n','1','x != y','x - y','x + y'),['Θ(1)']],
 ['down for ever, but for one trip',nest('1','j < i','j - 1')],
 ['down for ever by i',nest('1','j < i','j - i')],
 ['up for ever',nest('1','j > 0','j * j + 1')],
 ['a divisor that is passed',nest('2','i % j != 0','j * j + 1',...out)],
];
for(const [name,s,times] of groups)if(mine()){
 const r=C.study(s,{runs:false}).functions[0],fns=R.compile(s);
 if(!r.ends){ok(r.both.time.big,name,r);continue}
 ok(!r.ends.open.length&&r.ends.cases.every(c=>c.time.big),name,r.ends);
 if(times)ok(r.ends.cases.map(c=>c.time.big).join()===times.join(),name,r.ends.cases,'expected',times);
 for(let n=-70n;n<=300n;n++){
  const M=run(fns,[n],60000),c=r.ends.cases.filter(c=>holds(c.when,n)),never=r.ends.never.some(w=>holds(w,n));
  ok(never?M.over||!M.ok:M.ok&&!M.over&&c.length>=1,name,n,M,r.ends.cases.map(c=>c.when),r.ends.never);
  for(const g of c)for(const [k,got] of [['time',M.steps],['space',M.peak]])ok(got<=worth(g[k].most,n),name,n,k,got,'and at most',g[k].most,g.when);
 }
}
// ---- Traps: every input is decided, though nobody has to say which is which.
const traps=[
 ['a falling and a rising number',two('0','n','x < y','x + 1','y - x')],
 ['product and sum',two('0','n','x * y < n','x + 1','y - 1')],
 ['a sum that turns',two('n','1','x > 0','x - y','y - x')],
 ['difference',two('n','0','x != y','x - 1','x + y')],
];
for(const [name,s] of traps)if(mine()){
 const r=C.study(s,{runs:false}).functions[0],fns=R.compile(s);
 if(!r.beyond||r.beyond.kind!=='decided'){ok(r.both.time.big||r.ends&&!r.ends.open.length,name,r);continue}
 ok(r.ends.sure&&r.limit.length&&r.limit.every(c=>/^O\(/.test(c.time)),name,r.limit);
 // At most so many steps for a run that ends.
 const d=Fate.settle(fns[0],s,{R,limits:C.limits});ok(d&&d.traps.length&&d.cases.length,name,'settled');let ended=0;
 const is=(when,n)=>!when||when.replace(/\(?\b0 - (\d+)\)?/g,'-$1').split(' and ').every(p=>holds(p,n));
 for(let n=-60n;n<=160n;n++){const M=run(fns,[n],60000),g=d.cases.filter(c=>is(c.when,n));ok(g.length||d.between!==null&&n<d.between&&-n<d.between,name,'no group has',n,d.cases.map(c=>c.when));if(M.over)continue;ended++;for(const c of g)ok(M.ok&&M.steps<=C.evaluate(c.r.time,C.sizing(fns[0],[n]))&&M.peak<=C.evaluate(c.r.space,C.sizing(fns[0],[n])),name,n,M,c.when,C.show(c.r.time))}
 ok(ended>0&&ended<221,name,'ended',ended);
 const line=r.beyond.lines[0][1];ok(/Every input is decided\. After at most .* it never ends then\./.test(line),line);
}
// ---- Every large input takes the same way: compared with the runs themselves.
if(mine()){
 const same=(s,K,yes)=>{const f=R.compile(s)[0],a=T.alike(f,K);ok(a===yes,'alike',s,a);if(a){const [p,q]=[run([f],[K]),run([f],[-K])];for(const n of [K+1n,2n*K+1n,1n<<62n,1n<<200n]){const u=run([f],[n]),v=run([f],[-n]);ok(u.steps===p.steps&&v.steps===q.steps&&u.peak===p.peak&&v.peak===q.peak,'the same steps',s,n,u,p)}}};
 same(nest('2','i % j != 0','j - i',...out),64n,true);
 same(def('f(n: int)','if n < 63:','    return 1','return 2'),64n,true);same(def('f(n: int)','if n < 65:','    return 1','return 2'),64n,false);same(def('f(n: int)','if n == 64:','    return 1','return 2 + 3'),64n,false);
 same(def('f(n: int)','if 0 - n < 0 - 100:','    return 1','return 2'),64n,false);same(def('f(n: int)','if 3 * n - n < 2 * n + 1:','    return 1','return 2'),64n,true);
 same(def('f(n: int)','if n % 2 == 0:','    return 1','return 2'),64n,false);same(def('f(n: int)','if n / 200 == 0:','    return 1','return 2'),64n,false);same(def('f(n: int)','if n * n < 5000:','    return 1','return 2'),64n,false);
 same(def('f(n: int)','var x = 1','while x < 50:','    x = x + 7','if x > n or n < 0 - 5:','    return x','return n - n'),64n,true);same(def('f(n: int)','var x = 1','while x < n:','    x = x + 7','return x'),64n,false);
 same(def('f(n: int)','if n < 5000000000 * 5000000000:','    return 1','return 2'),64n,false);
}
// ---- x * x against a number says the same as two tests of x.
if(mine()){
 const e=s=>R.compile(def('f(x: int)','if '+s+':','    return 1','return 0'))[0].body[0].e;let n=0;
 const value=(e,x)=>e.k==='num'?BigInt(e.v):e.k==='name'?x:e.k==='logic'?(e.op==='and'?value(e.a,x)&&value(e.b,x):value(e.a,x)||value(e.b,x)):{'<':(a,b)=>a<b,'<=':(a,b)=>a<=b,'>':(a,b)=>a>b,'>=':(a,b)=>a>=b,'*':(a,b)=>a*b}[e.op](value(e.a,x),value(e.b,x));
 for(const c of [0,1,2,3,4,5,8,9,10,15,16,17,24,25,26,1000,1023,1024,1025])for(const op of ['<','<=','>','>='])for(const s of ['x * x '+op+' '+c,c+' '+op+' x * x']){const t=e(s),f=T.flat(t);if(f){n++;for(let x=-40n;x<=40n;x++)ok(value(t,x)===value(f,x),s,x,f)}}
 ok(n>=130,'flat',n);ok(!T.flat(e('x * x < x'))&&!T.flat(e('x + x < 9'))&&!T.flat(e('x * x == 9')),'not squares');
}
// ---- A header that has an upper end keeps it when a run is looked at in a mirror.
if(mine())for(const s of [def('f(n: int)','require n <= 0 - 1','var x = n','while x * x < 1000:','    x = 2 * x','return x'),def('g(x: int)','return x * x')+def('f(n: int)','require n <= 0 - 1','var x = n','while g(x) < 1000:','    x = 2 * x','return x'),
 def('f(n: int)','require n <= 0 - 9','var x = n','while x != 0:','    x = x / 2','return x')]){
 const fns=R.compile(s),f=fns.at(-1),find=n=>fns.find(g=>g.name===n);let l=null;try{l=C.limits(f,find,R.decl)}catch(e){if(!/limit/.test(e.message))throw e}
 for(let n=-600n;n<=-1n;n++){const M=run(fns,[n]);if(l&&M.ok)ok(M.steps<=C.evaluate(l.time,C.sizing(f,[n])),'mirror',s,n,M.steps,C.show(l.time))}
}
// The same with an upper end only: the run for -1000 is the longest.
if(mine())for(const [s,low] of [[def('f(n: int[-1000..3])','var x = n','var c = 0','while x != 0:','    x = x / 2','    c = c + 1','return c'),40n],[def('f(n: int[-1000..3])','var x = n','var c = 0','while x != 0:','    if x % 2 == 0:','        x = x / 2','    else:','        x = x / 3','    c = c + 1','return c'),50n]]){
 const fns=R.compile(s),b=C.study(s,{runs:false}).functions[0].both.time;ok(b.limit>=low&&b.big==='\u0398(log n)','an upper end',s,b);for(let n=-1000n;n<=3n;n++){const M=run(fns,[n]);ok(M.ok&&BigInt(M.steps)<=b.limit,'an upper end',s,n,M,b.limit)}
}
// ---- The numbers in the limits, as they were proved. One that gets better needs a look, not only a new test.
const numbers=[
 ['cubes',def('f(n: int)','var x = 2','while x * x < n:','    x = x * x * x + 1','return x'),'7 log log n + 26','11','n >= 64'],
 ['a divisor by halves',nest('n','i % j != 0','j / 2'),'7 n log n + 9 n + 6','0.428 n log n + 6','n >= 64'],
 ['a divisor with a way to the end',nest('n','i % j != 0','j / 2','if j < 1000000:','    j = 2'),'10 n log n + 9 n + 6','8 n + 6','n >= 64'],
 ['up to n / i by doubling',def('f(n: int)','var c = 0','var i = 1','while i <= n:','    var j = 1','    while i * j < n:','        j = j * 2','        c += 1','    for k in range(j):','        c += 1','    i += 1','return c'),'12 n^2 + 38 n + 5','5 n + 5','n >= 64'],
 ['1 + 2 + 3',def('f(n: int)','var x = 0','var s = n','while s > 0:','    x = x + 1','    s = s - x','return x'),'12 sqrt(n) + 5','3.53 sqrt(n) + 5','n >= 64'],
 ['1 + 2 + 4',def('f(n: int)','var x = 1','var s = n','while s >= 0:','    s = s - x','    x = x * 2','return x'),'16 log n + 23','log n + 5','n >= 64'],
 ['over after the first trip',two('0','n','x * y < n','x + y','y'),'13'],
 ['over after a few trips',two('n','0','x * y < n','x - 1','x + y'),'54'],
 ['squares in a nest',nest('1','j * j < i','j * j + 1'),'8 n log log n + 33 n + 6','0.799 n log log n + 33','n >= 65536'],
 ['up from below 0',def('f(n: int)','require n <= 0 - 5','var x = n','while x < 0:','    x = x + 1','return x'),'4 n + 4','3 n + 4','n <= -64'],
 ['halves below 0',def('f(n: int)','require n <= 0 - 5','var x = n','var c = 0','while x < 0:','    x = x / 2','    c = c + 1','return c'),'6 log n + 5','4.28 log n + 5','n <= -64'],
];
for(const [name,s,most,least,when] of numbers)if(mine()){const b=C.study(s,{runs:false}).functions[0].both.time;ok(b.most===most&&(!least||b.least===least&&b.when===when),name,[b.most,b.least,b.when],'expected',[most,least,when])}
// Two traps, one for each side of 0.
if(mine()){const r=C.study(two('n','1','x != y','x','x + y'),{runs:false}).functions[0],l=r.beyond?.lines[0][1];ok(r.ends.sure&&!r.ends.never.includes('always')&&l.includes('x < y and x >= 0, or x > y and x <= 0'),'two traps',r.ends,l)}
// What holds in all short runs is not a proof: this one ends at 5000.
if(mine()){
 const s=one('x != 0','if x == 5000:','    x = 0','else:','    x = x + 1'),r=C.study(s,{runs:false}).functions[0];ok(!r.ends.sure&&r.beyond?.kind!=='decided'&&r.ends.never.join()==='n >= 5001','it ends at 5000',r.ends.never,r.beyond);
 for(const n of [1n,4000n,4999n,5000n]){ok(run(R.compile(s),[n]).ok,'it ends',n)}
}
// ---- log log n in claims and formulas.
if(mine()){
 const s=programs.find(p=>p[0]==='one squared number')[1],claim=c=>{try{return C.study(s.replace(' -> int:',' -> int time O('+c+'):'),{runs:false}).ok}catch(e){if(!e?.diagnostic)throw e;return e.code}};
 ok(claim('log log n')===true&&claim('log(log n)')===true&&claim('log n')===true&&claim('sqrt(n)')===true,'claims that hold');ok(claim('1')!==true,'O(1) is too low',claim('1'));ok(claim('log log log n')==='Syntax','three logs',claim('log log log n'));
 const n=C.size('n'),l=x=>C.formula([[1n,C.mono([[x,[0,1,0]]])]]),ll=l('log n'),none=(a,b)=>!C.covers(a,b).length,digits=v=>v.toString(2).length;
 ok(none(l('n'),ll)&&!none(ll,l('n'))&&none(n,ll)&&none(C.product(n,l('n')),C.product(n,ll))&&!none(C.product(n,ll),C.product(n,l('n')))&&none(C.product(n,ll),n)&&!none(n,C.product(n,ll)),'log log n is below log n and above 1');
 for(const v of [1n,2n,3n,4n,1000n,1n<<64n,1n<<1000n])ok(C.evaluate(ll,()=>v)===digits(digits(v)),'the digits of the digits',v);
}
if(parts===1)ok(checks>=4500,'checks',checks);
console.log('PASS '+checks+' checks of limits by input, two numbers, nests, squares and log log n.');
