'use strict';
// node theory.js [PART/PARTS] [--src DIR]. Rules from mathematics, loops decided class by class, and what is known about open problems.
const path=require('path'),fs=require('fs'),at=process.argv.indexOf('--src'),src=at<0?path.join(__dirname,'../src'):path.resolve(process.argv[at+1]),R=require(src+'/engine.js'),C=require(src+'/cost.js'),T=require(src+'/theory.js'),F=require(src+'/frontier.js'),H=require(src+'/halt.js'),V=require(src+'/vm.js');
const which=process.argv.slice(2).find(x=>/^\d+\/\d+$/.test(x)),[part,parts]=which?which.split('/').map(Number):[0,1];
let checks=0,turn=0;const ok=(x,...why)=>{checks++;if(!x)throw Error(why.map(w=>typeof w==='string'?w:JSON.stringify(w,(k,v)=>typeof v==='bigint'?String(v):v)).join(' '))},mine=()=>turn++%parts===part;
const def=(head,...body)=>'def '+head+' -> int:\n'+body.map(l=>'    '+l).join('\n')+'\n';
// Cost analysis can study loops without requiring a termination proof.
// Keep the explicit halt and nohalt claims below separate from these fixtures.
const mayDef=(...args)=>'mayhalt '+def(...args);
const prime=def('is_prime(n: int)','if n < 2:','    return 0','var i = 2','while i * i <= n:','    if n % i == 0:','        return 0','    i += 1','return 1');
const six=def('is_prime(n: int)','if n < 2:','    return 0','if n < 4:','    return 1','if n % 2 == 0 or n % 3 == 0:','    return 0','var i = 5','while i * i <= n:','    if n % i == 0 or n % (i + 2) == 0:','        return 0','    i += 6','return 1');
const gcd=def('gcd(a: int, b: int)','var x = a','var y = b','while y != 0:','    let r = x % y','    x = y','    y = r','return x');
// ---- Name, program, time and space of its last function, and inputs for real runs.
const programs=[
 ['Newton',def('f(n: int)','if n < 1:','    return 0','var x = n','while x * x > n:','    x = (x + n / x) / 2','return x'),'Θ(log n)','Θ(1)',[[5n],[99n],[12345n],[1n<<40n]]],
 ['Newton with y ahead',def('f(n: int)','if n < 2:','    return max(n, 0)','var x = n','var y = (x + 1) / 2','while y < x:','    x = y','    y = (x + n / x) / 2','return x'),'Θ(log n)','Θ(1)',[[5n],[99n],[12345n]]],
 ['cube root',def('f(n: int)','if n < 1:','    return 0','var x = n','while x * x * x > n:','    x = (2 * x + n / (x * x)) / 3','return x'),'Θ(log n)','Θ(1)',[[5n],[99n],[12345n]]],
 ['signed gcd',gcd,'Θ(log b)','Θ(1)',[[-377n,233n],[377n,-233n],[5n,0n],[1n<<30n,3n]]],
 ['primes up to n',prime+def('f(n: int)','var c = 0','for k in range(2, n + 1):','    c += is_prime(k)','return c'),'Θ(n^1.5 / log n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['primes by steps of 6',six+def('f(n: int)','var c = 0','var k = 0','while k < n:','    if is_prime(k) == 1:','        c += k','    k += 1','return c'),'Θ(n^1.5 / log n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['least divisors',mayDef('f(n: int)','var c = 0','for k in range(2, n + 1):','    var i = 2','    while k % i != 0:','        i += 1','    c += i','return c'),'Θ(n^2 / log n)','Θ(1)',[[9n],[100n],[600n]]],
 ['sum of gcd',gcd+def('f(n: int)','var c = 0','for i in range(1, n + 1):','    c += gcd(n, i)','return c'),'Θ(n log n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['sum of gcd by calls',def('gcd(a: int, b: int)','if b == 0:','    return a','return gcd(b, a % b)')+def('f(n: int)','var c = 0','for i in range(1, n + 1):','    if gcd(i, n) == 1:','        c += 1','return c'),'Θ(n log n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['pairs without a common divisor',def('f(n: int)','var c = 0','for a in range(1, n + 1):','    for b in range(1, n + 1):','        var x = a','        var y = b','        while y > 0:','            let r = x % y','            x = y','            y = r','        c += x','return c'),'Θ(n^2 log n)','Θ(1)',[[9n],[70n]]],
 ['next prime',prime+def('f(n: int)','var k = n','while is_prime(k) == 0:','    k += 1','return k'),'O(n^1.5)','Θ(1)',[[0n],[90n],[1328n],[-20n]]],
 ['binomial',def('f(n: int, k: int)','if k <= 0 or k >= n:','    return 1','return f(n - 1, k - 1) + f(n - 1, k)'),'Θ(choose(n, k))','Θ(n^2 / log n)',[[9n,4n],[12n,6n],[5n,0n],[5n,7n]]],
 ['grid paths',def('f(a: int, b: int)','if a == 0 or b == 0:','    return 1','return f(a - 1, b) + f(a, b - 1)').replace(':\n',':\n    require a >= 0 and b >= 0\n'),'Θ(choose(a + b, a))','Θ(a^2 / log a + b^2 / log b)',[[3n,4n],[6n,6n],[0n,9n]]],
 ['edit distance',def('f(a: int, b: int)','if a <= 0:','    return b','if b <= 0:','    return a','return min(min(f(a - 1, b), f(a, b - 1)), f(a - 1, b - 1)) + 1'),'Θ(runs(a, b))','Θ(a + b)',[[3n,4n],[6n,6n],[0n,9n]]],
 ['half and less',def('f(n: int)','if n < 2:','    return 1','return f(n / 2) + f(n - 1)'),'Θ(runs(n))','Θ(n log n)',[[9n],[40n],[-3n]]],
 ['less and half',def('f(n: int)','if n < 2:','    return 1','return f(n - 1) + f(n / 2)'),'Θ(runs(n))','Θ(n)',[[9n],[40n]]],
 ['partitions into powers of 2',def('f(n: int)','if n <= 1:','    return 1','if n % 2 == 1:','    return f(n - 1)','return f(n - 1) + f(n / 2)'),'Θ(runs(n))','Θ(n)',[[9n],[40n]]],
 ['thirds',def('f(n: int)','var x = n','while x > 3:','    if x % 3 == 0:','        x = x / 3','    elif x % 3 == 1:','        x = 2 * x + 1','    else:','        x = x + 1','return x'),'Θ(log n)','Θ(1)',[[9n],[64n],[99999n],[-5n]]],
 ['numbers below 0 too',def('f(n: int)','var x = n','while x != 1:','    if x % 3 == 0:','        x = 2 * x + 1','    else:','        x = x / 3','return x'),'Θ(log n)','Θ(1)',[[9n],[64n],[-99999n],[0n]]],
 ['odd numbers are slow',def('f(n: int)','var x = n','while x > 0:','    if x % 2 == 0:','        x = x / 3','    else:','        x = x - 2','return x'),'Θ(n)','Θ(1)',[[9n],[64n],[999n]]],
 ['three down, one up',def('f(n: int)','var x = n','while x > 1:','    if x % 2 == 0:','        x = x - 3','    else:','        x = x + 1','return x'),'Θ(n)','Θ(1)',[[9n],[64n],[999n]]],
 ['a test that fails at once',def('f(n: int)','require n <= 1','var x = n','while x > 1:','    x = x + 1','return x'),'Θ(1)','Θ(1)',[[1n],[-9n]]],
 ['squares below a thousand',def('f(n: int)','var x = n','while x * x < 1000:','    x = x + 3','return x'),'Θ(1)','Θ(1)',[[1n],[-9n],[-31n],[-32n]]],
 ['steps as long as the way',def('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = 0','    while j < i:','        j = j + i','        c += 1','return c'),'Θ(n)','Θ(1)',[[9n],[64n]]],
 ['one trip and out',def('f(n: int)','var x = 1','var y = n','while x != y:','    let z = x + y','    y = y + 1','    x = z','return x'),'Θ(1)','Θ(1)',[[1n],[9n],[-9n]]],
 ['up to a number that falls',def('f(n: int)','var x = n','var y = 1','var t = 0','while x > y:','    x = x - 1','    y = 2 * y','    t += 1','return t'),'Θ(log n)','Θ(1)',[[1n],[9n],[1000n]]],
 ['roots added up',def('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = 0','    while j * j < i:','        j += 1','        c += 1','return c'),'Θ(n^1.5)','Θ(1)',[[9n],[100n],[2000n]]],
 ['logs added up',def('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = 1','    while j < i:','        j = 2 * j','        c += 1','return c'),'Θ(n log n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['digits of n / i',def('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = 1','    while j * i < n:','        j = 2 * j','        c += 1','return c'),'Θ(n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['n / i^2',def('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = 1','    while j * i < n:','        j += i','        c += 1','return c'),'Θ(n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['n / i by a product',def('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = 1','    while j * i < n:','        j += 1','        c += 1','return c'),'Θ(n log n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['from 1 up it ends',def('f(n: int)','require n >= 1','var x = n','while x != 1:','    if x % 2 == 0:','        x = x / 2','    else:','        x = x + 1','return x'),'Θ(log n)','Θ(1)',[[1n],[9n],[99999n]]],
 ['a ball that is thrown',def('f(h: int, v: int)','var x = h','var y = v','while x > 0:','    x = x + y','    y = y - 10','return x'),'Θ(v + sqrt(h))','Θ(1)',[[0n,9n],[9n,0n],[1000n,-3n],[50n,900n],[100000n,100n]]],
 ['a ball with twice the speed',def('f(n: int)','var x = n','var y = n','while x > 0:','    x = x + 2 * y','    y = y - 3','return x'),'Θ(n)','Θ(1)',[[0n],[9n],[1000n],[-5n]]],
 ['a ball that is hardly faster',def('f(n: int)','require n >= 0','var h = n','var v = 0 - 1','var c = 0','while h > 0:','    h = h + v','    if h == 3:','        v = v - 1','    c += 1','return c'),'O(n)','Θ(1)',[[9n],[100n],[2000n]]],
 ['exactly three trips',def('f(n: int)','var x = 1','var c = 0','while x < 20:','    c = c + 5 + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9','    x = x * x + 1','return c'),'Θ(1)','Θ(1)',[[0n],[9n]]],
];
const say=b=>b.big;
for(const [name,s,time,space,inputs] of programs)if(mine()){
 const r=C.study(s,{runs:false}).functions.at(-1),fns=R.compile(s),f=fns.at(-1),find=n=>fns.find(g=>g.name===n);
 ok(r.both.time.big===time&&r.both.space.big===space,name,[r.both.time.big,r.both.space.big],'expected',[time,space]);
 const all=C.study(s,{budget:1}).functions.at(-1);ok(all.name===f.name,name);
 // Real runs stay between the limits.
 const l=C.limits(f,find,R.decl),both=C.sides(f,find,R.decl,l),x=l.exact;
 for(const a of inputs){
  const M={},out=V.execute(fns,a,{meter:M});ok(out.ok,name,out);const n=C.sizing(f,a),most=C.evaluate(l.time,n),room=C.evaluate(l.space,n),least=both.time.from?.(a);
  ok(M.steps<=most&&M.peak<=room,name,a,M,most,room);if(least!=null)ok(M.steps>=least,name,a,M,'at least',least);
  if(x){const k=Number(T.named(x.name,f,a));ok(M.steps<=Number(x.most)*k&&M.steps>=Number(x.least)*k,name,a,M,'runs',k,x)}
 }
}
// ---- How many runs: the rule against counted calls, and the closed forms against the rule.
if(mine())for(const [s,inputs] of [[programs.find(p=>p[0]==='binomial')[1],[...Array(80)].map((_,i)=>[BigInt(i%10),BigInt(i>>3)])],[programs.find(p=>p[0]==='grid paths')[1],[...Array(49)].map((_,i)=>[BigInt(i%7),BigInt(i/7|0)])],[programs.find(p=>p[0]==='edit distance')[1],[...Array(36)].map((_,i)=>[BigInt(i%6),BigInt(i/6|0)])],[programs.find(p=>p[0]==='half and less')[1],[...Array(30)].map((_,i)=>[BigInt(i-2)])]]){
 const f=R.compile(s)[0],k=T.closed(f);
 for(const a of inputs){let calls=0;const g=xs=>{calls++;const at=new Map(f.params.map((p,i)=>[p.name,xs[i]]));const run=b=>{for(const y of b){if(y.k==='if'){const r=run(value(y.e,at)?y.yes:y.no);if(r)return r}else if(y.k==='return'){count(y.e,at);return 1}}return 0};run(f.body)},value=(e,at)=>e.k==='num'?e.v:e.k==='name'?at.get(e.name):e.k==='logic'?e.op==='or'?value(e.a,at)||value(e.b,at):value(e.a,at)&&value(e.b,at):{'<':(a,b)=>a<b,'<=':(a,b)=>a<=b,'>':(a,b)=>a>b,'>=':(a,b)=>a>=b,'==':(a,b)=>a===b,'-':(a,b)=>a-b,'+':(a,b)=>a+b,'/':(a,b)=>a/b}[e.op](value(e.a,at),value(e.b,at)),count=(e,at)=>{if(e.k==='call'&&e.name===f.name)g(e.args.map(x=>value(x,at)));else for(const x of [e.a,e.b,...e.args||[]])if(x)count(x,at)};g(a);
  ok(T.runs(f,a)===BigInt(calls),'runs',a,calls,T.runs(f,a));
  if(k?.kind==='choose'&&a.every(x=>x>=0n)&&(!s.includes('k >=')||a[0]>=a[1]))ok(2n*T.named(k.name,f,a)-1n===BigInt(calls),'choose',k.name,a,calls);
 }
}
// ---- Loops decided by remainders, all of a kind, against runs of every input.
const one=['x - 1','x - 2','x - 3','x / 2','x / 3','x + 1','x + 3','2 * x','2 * x + 1','3 * x + 1','3 * x - 1','5 * x + 1'],step=t=>{const m=/^(?:(\d) \* )?x(?: ([-+\/]) (\d+))?(?: \+ (\d+))?$/.exec(t),a=BigInt(m[1]||1),d=BigInt(m[3]||0),e=BigInt(m[4]||0);return m[2]==='/'?x=>x/d+e:m[2]==='-'?x=>a*x-d:x=>a*x+d};
// And some that are odd only for small numbers: they go below 0 first, or have far to go.
const far=a=>a==='x - 1'||a==='x / 2'?['2 * x - 6','3 * x - 9','4 * x - 30','x / 2 + 40','x / 3 + 90','x / 9 + 200']:[];
let settled=0,open=[];
for(const [t,go] of [['x > 1',x=>x>1n],['x != 1',x=>x!==1n],['x > 0',x=>x>0n]])for(const m of [2,3])for(const a of one)for(const b of [...one,...far(a)])if(a!==b&&mine()){
 const s=R.compile(mayDef('f(n: int)','var x = n','while '+t+':','    if x % '+m+' == 0:','        x = '+a,'    else:','        x = '+b,'return x'))[0].body[1],k=T.settle(s),name=t+', % '+m+': '+a+' | '+b;
 if(!k){open.push(name);continue}settled++;
 const A=step(a),B=step(b),size=x=>x<0n?-x:x,lost=v=>k.stay.some(c=>c.side===(v<0n?-1n:1n)&&size(v)%c.M===c.r&&size(v)>=c.M*c.q0+c.r)||k.rounds.some(l=>l.includes(v));
 for(let n=k.wild?-90n:k.floor?-9n:0n;n<=240n;n++){
  let x=n,j=0n,far=0n,never=false;const seen=new Set();
  while(go(x)&&j<=600n){if(lost(x))never=true;if(never||seen.has(x))break;seen.add(x);if(size(x)>far)far=size(x);x=x%BigInt(m)===0n?A(x):B(x);j++}
  const ends=!go(x);ok(ends!==(never||seen.has(x)||j>600n),name,n);ok(ends!==never,name,String(n),'ends',ends,'said to stay',never);
  if(ends){const d=k.linear?size(n):BigInt(size(n).toString(2).length);ok(j<=k.K*d+k.C,name,n,'trips',j,k.K,k.C);ok(far<=k.rise*size(n)+k.high,name,n,'goes up to',far,k.rise,k.high)}
  if(!k.all)continue;ok(ends,name,n);
 }
 // Within J trips a large number falls to the share p, or below where it was: every remainder, just above where that begins and far above.
 if(!k.stay.length||k.stay.every(c=>c.M<=k.M))for(const base of [k.from+1n,1n<<70n])for(let i=0n;i<(k.M<600n?k.M:600n);i++)for(const n of k.wild?[base+i,-base-i]:[base+i]){
  let x=n,j=0;while(j<k.J&&go(x)&&!lost(x)&&!(k.linear?size(x)<size(n):Number(size(x))<=k.p*Number(size(n))*(1+1e-9))){x=x%BigInt(m)===0n?A(x):B(x);j++}
  ok(!go(x)||lost(x)||(k.linear?size(x)<size(n):Number(size(x))<=k.p*Number(size(n))*(1+1e-9)),name,'a round from',n,'leaves',x,k.p,k.J);
 }
 if(k.steady&&k.steady.side>0n){const q=k.steady;for(let i=q.q0;i<q.q0+40n;i++){let x=q.M*i+q.r,j=0n;const n=x;while(go(x)&&j<=2000n){x=x%BigInt(m)===0n?A(x):B(x);j++}ok(j*q.M*q.by>=BigInt(q.j)*(n-q.M*q.q0-q.r),name,'steady',n,j,q)}}
}
// A bound that rises, and a test that stays true after x * i has passed n: if there is a limit, runs keep to it.
if(mine()){
 const loop=(t,...b)=>mayDef('f(n: int, i: int)','require i >= 1','var x = 1','var y = n','var c = 0','while '+t+':','    x = 2 * x',...b.map(z=>'    '+z),'    c += 1','return c');let limits=0;
 for(const s of [...['1','3','x','n','y / 2','c + 1'].map(z=>loop('x < y','y = y + '+z)),...['x * i < n or c < 9','x * i <= n or c < 5','x * i < n + 9 and c < 900','x * i != n and x * i < n + 5'].map(z=>loop(z))]){
  const fns=R.compile(s),f=fns[0],find=n=>fns.find(g=>g.name===n);let l=null;try{l=C.limits(f,find,R.decl)}catch(e){if(!/limit/.test(e.message))throw e}
  if(l?.time)for(const n of [0n,1n,2n,65535n,1n<<40n])for(const i of [1n,3n,1000n]){limits++;const M={},out=V.execute(fns,[n,i],{meter:M});ok(out.ok&&M.steps<=C.evaluate(l.time,C.sizing(f,[n,i])),'goes past its limit',s,n,i,M.steps)}
 }
 ok(limits>=45,'limits',limits);
}
// The part of this lower limit that is paid back is too small to be seen in runs, so the formula itself is compared.
if(mine()){
 const s=C.report({functions:[C.study(programs.find(p=>p[0]==='logs added up')[1]).functions[0]]});ok(s.includes('at least 1.01 n log n + 2.83 n + 0.118 n / log n + 6 steps when n >= 64'),'logs are paid back',s);
}
// A capped search for a divisor. Numbers without a prime below 200 always go the whole way, however few of the others do.
if(mine())for(const t of ['k % i != 0 and i < 200','i < 200 and k % i != 0','i * i <= k and i < 200 and k % i != 0']){
 const s=def('f(n: int)','var c = 0','for k in range(2, n + 1):','    var i = 2','    while '+t+':','        i += 1','    c += i','return c'),f=R.compile(s)[0],n=1n<<300n;
 let share=1;for(let p=2;p<200;p++)if([...Array(p).keys()].slice(2).every(q=>p%q))share*=1-1/p;
 ok(C.evaluate(C.limits(f,()=>null,R.decl).time,C.sizing(f,[n]))/Number(n)>=share*198*4,'a capped search',s,share);
}
// Numbers that go below 0 first: the small ones end, and those from 189 up or from 6 up do not.
if(mine())for(const [body,go,step_,below] of [
 [['while x != 0:','    if x > 0:','        x = 0 - x / 9','    elif x < 0 - 20:','        x = x - 2','    else:','        x = x + 1'],x=>x!==0n,x=>x>0n?-(x/9n):x<-20n?x-2n:x+1n,'n >= 1'],
 [['while x > 0:','    if x % 2 == 0:','        x = 2 * x - 6','    else:','        x = 0'],x=>x>0n,x=>x%2n===0n?2n*x-6n:0n,'n >= 1']]){
 const k=T.settle(R.compile(mayDef('f(n: int)','var x = n',...body,'return x'))[0].body[1]);ok(k&&!k.all&&!k.plus,'settled',body);
 for(let n=-60n;n<=400n;n++){let x=n,j=0;const lost=v=>k.stay.some(c=>c.side===(v<0n?-1n:1n)&&(v<0n?-v:v)%c.M===c.r&&(v<0n?-v:v)>=c.M*c.q0+c.r);let never=false;while(go(x)&&j++<400){if(lost(x)){never=true;break}x=step_(x)}
  let y=n,i=0;while(go(y)&&i++<400)y=step_(y);ok(never===go(y),'comes to a class that stays',body,n,never)}
 const claim=need=>R.check('halt '+def('f(n: int)','require '+need,'var x = n',...body,'return x')).ok;ok(!claim(below),'should not be accepted',below,body);
}
if(parts===1)ok(settled>=700,'settled',settled,open.length);
// ---- Open problems: what is said about them, and that it is said.
const collatz=(t,a,b)=>def('f(n: int)','var x = n','while '+t+':','    if x % 2 == 0:','        x = '+a,'    else:','        x = '+b,'return x');
if(mine()){
 const k=C.study('mayhalt '+collatz('x > 1','x / 2','3 * x + 1'),{runs:false,beyond:60000}).functions[0],said=k.beyond.lines.map(l=>l.join(': ')).join('\n');
 ok(k.beyond.kind==='remainders'&&said.includes('3n + 1')&&said.includes('2,114 of the 65,536')&&said.includes('Every n from 0 to 1,000,000 ends')&&said.includes('837,799, with 524 trips'),said);
 ok(/trips\(3\)/.test(C.report({functions:[k]}))&&k.beyond.price.least&&k.beyond.price.most,k.beyond.price);
 const five=C.study('mayhalt '+collatz('x > 1','x / 2','5 * x + 1'),{runs:false,beyond:60000}).functions[0].beyond.lines.map(l=>l.join(': ')).join('\n');
 ok(!five.includes('Collatz (1937)')&&five.includes('13, 66, 33')&&five.includes('17 again')&&five.includes('should grow'),five);
 for(const near of [['x > 1','x / 2','3 * x - 1'],['x > 1','x / 2','3 * x + 3'],['x > 1','x / 2 + 1','3 * x + 1']])ok(!JSON.stringify(C.study('mayhalt '+collatz(...near),{runs:false,beyond:60000}).functions[0].beyond?.lines||'').includes('3n + 1'),near);
}
if(mine()){
 const twin=C.study(prime+mayDef('f(n: int)','var k = n','while is_prime(k) == 0 or is_prime(k + 2) == 0:','    k += 1','return k'),{runs:false,beyond:60000}).functions.at(-1);
 ok(twin.beyond.lines.some(l=>l[0]==='open'&&l[1].includes('twin prime'))&&!twin.both.time.most,twin.beyond);
 // A function that calls itself is a loop as well.
 const again=C.study(mayDef('f(n: int)','if n <= 1:','    return 0','if n % 2 == 0:','    return f(n / 2)','return f(3 * n + 1)'),{runs:false,beyond:60000}).functions[0];ok(again.beyond.lines[0][1].includes('3n + 1'),again.beyond);
}
// ---- Found by the census: a counter next to a loop is no reason to refuse it, and the compiler itself has to end.
if(mine()){
 const s=mayDef('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = i','    while i % j != 0:','        j = 2 * j','        c += 1','return c'),r=R.check(s);ok(r.ok&&r.mode==='mayhalt','a counter',r.message||'');
 const t=Date.now();C.growth(mayDef('f(n: int)','var c = 0','for i in range(1, n + 1):','    var j = 1','    while j * i < n:','        j = j * j + 1','        c += 1','return c'));ok(Date.now()-t<60000,'the compiler takes too long',Date.now()-t);
}
// ---- A number that nothing is known about may decide. Then nothing is claimed.
if(mine())for(const body of [['var go = 1','while go == 1:','    go = n % 2','return go'],['var x = n','while x > 1:','    if x < 5 and m > 3:','        x = x + 1','    else:','        x = x / 2','return x'],['var x = n','while x > 1:','    if x < 9:','        x = m / 2','    else:','        x = x / 3','return x'],['var x = n','while x > m:','    x = x / 2','return x']]){
 const s=mayDef('f(n: int, m: int)',...body),k=T.settle(R.compile(s)[0].body[1]);ok(!k,'settled',s,k&&k.x);
 const b=C.study(s,{runs:false,beyond:60000}).functions[0].beyond;ok(!b||b.lines.every(l=>l[0]==='expected'||!/ ends/.test(l[1])),s,b);
}
// ---- What the header rules out is not an input.
if(mine())for(const [need,out] of [['n >= 0',/n = 0 never ends/],['n >= 1',/Every n from 1 to 1,000,000 ends/]]){
 const s=mayDef('f(n: int)','require '+need,'var x = n','while x != 1:','    if x % 2 == 0:','        x = x / 2','    else:','        x = 3 * x + 1','return x'),l=C.study(s,{runs:false,beyond:60000}).functions[0].beyond.lines.map(l=>l[1]).join(' ');
 ok(out.test(l)&&/never ends/.test(l)===(need==='n >= 0'),'inputs of 3n + 1',need,l);
}
// 3 comes to 0, and stays there. 0 is no input, but 3 is.
if(mine()){
 const s=mayDef('f(n: int)','require n >= 1','var x = n','while x != 1:','    if x % 2 == 0:','        x = x / 2','    elif x % 4 == 3:','        x = x - 3','    else:','        x = 5 * x + 3','return x'),l=C.study(s,{runs:false,beyond:60000}).functions[0].beyond.lines.map(l=>l[1]).join(' ');
 ok(/n = 3 never ends\. It comes to 0/.test(l)&&!/n = 0 /.test(l),'a run to 0',l);
}
// ---- Up and then down, and loops that only look like it.
if(mine())for(const [test,x,y,yes] of [['x > 0','x + y','y - 1',true],['x > 0','x - y','y + 1',true],['x > y','x + y','y - 1',true],['x > 0','x + 3 * y + 5','y - 2',true],
  ['x > 0','x + y','y / 2',false],['x > 0','x + y * y','y - 1',false],['x > 0','x - 1 + y','y',false],['x > 0','x + y','y + 1',false],['x != 0','x + y','y - 1',false],['x > 0','x + y','0 - y',false]]){
 const s=def('f(a: int, b: int)','var x = a','var y = b','while '+test+':','    let z = '+x,'    y = '+y,'    x = z','return x').replace('def ','halt def '),r=R.check(s);ok(r.ok===yes,'up and down',s,r.message||'accepted');
}
// ---- 0 times anything is 0.
if(mine())for(const [y,test,yes] of [['y / 2','x * y < n',true],['3 * y','n > y * x',true],['x * y','x * y < n',true],['y + 1','x * y < n',false],['y','x * y < n - 1',false],['y','x + y < n',false]]){
 const s=def('f(n: int)','require n >= 1','var x = n','var y = 0','while '+test+':','    x = x + 1','    y = '+y,'return x').replace('def ','nohalt def '),r=R.check(s);ok(r.ok===yes,'zero times',s,r.message||'accepted');
}
// ---- halt takes the same proofs, and only these.
if(mine()){
 for(const [s,yes] of [['halt '+programs.find(p=>p[0]==='thirds')[1],true],['halt '+programs.find(p=>p[0]==='numbers below 0 too')[1],true],['halt '+collatz('x > 1','x / 2','3 * x + 1'),false],['halt '+collatz('x != 1','x / 2','x + 1'),false],['halt '+collatz('x > 1','x / 2','x + 1'),true],['halt '+collatz('x > 1','x / 3','x + 1'),true],['halt '+collatz('x > 1','x + 2','x / 3'),false],
  ['halt '+prime+'halt '+def('f(n: int)','var k = n','while is_prime(k) == 0:','    k += 1','return k'),true],['halt '+prime+'halt '+def('f(n: int)','var k = n','while is_prime(k) == 0 or is_prime(k + 2) == 0:','    k += 1','return k'),false],
  ['halt '+prime.replace('return 1','return 0')+'halt '+def('f(n: int)','var k = n','while is_prime(k) == 0:','    k += 1','return k'),false],['halt '+prime+'halt '+def('f(n: int)','var k = n','while is_prime(k) == 0:','    k += 2','return k'),false],['halt '+prime+'halt '+def('f(n: int)','var k = n','while is_prime(k) == 1:','    k += 1','return k'),false]]){const r=R.check(s);ok(r.ok===yes,yes?'should halt':'should not be accepted',s,r.message||'')}
}
console.log('PASS '+checks+' checks of rules from mathematics: '+programs.length+' programs, '+settled+' loops decided by remainders and '+open.length+' left open'+(which?', part '+which:'')+'.');
if(process.env.OPEN)console.log(open.join('\n'));
