'use strict';
/* The prover takes short cuts. None of them may change an answer.

   1. relations.js eliminates unknowns with machine numbers, and with long ones if they do not
      fit. The plain version below says what the answer is and how much effort it costs.
   2. Answers are kept for the next time the same question comes. Here every program is
      compiled among others that differ from it in one place, and again on its own with
      nothing kept. Code, reports and refusals must be the same.

   kernel.js [K/N] [--src DIR] runs a part. */
const path=require('path'),at=process.argv.indexOf('--src');
const src=path.resolve(at<0?path.join(__dirname,'../src'):process.argv[at+1]);
const [part,parts]=/^\d+\/\d+$/.test(process.argv[2]||'')?process.argv[2].split('/').map(Number):[0,1];
let seed=11;const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n};
const abs=a=>a<0n?-a:a,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const floorDiv=(a,b)=>{const q=a/b;return a%b<0n?q-1n:q};
const named=(t,sign)=>[...t.keys()].sort().map(m=>m+':'+sign*t.get(m)).join(' ');
function plain(facts,spend){
 let rows=new Map(),dead=false;
 function put(rows,c,t){
  if(!t.size){if(c<0n)dead=true;return}
  let g=0n;for(const a of t.values())g=gcd(g,a);
  t=new Map([...t].map(([m,a])=>[m,a/g]));c=floorDiv(c,g);
  const key=named(t,1n),old=rows.get(key);
  if(!old||c<old.c)rows.set(key,{c,t});
 }
 const sum=(t,x,u,y)=>{const out=new Map([...t].map(([m,v])=>[m,v*x]));for(const [m,v] of u){const w=(out.get(m)??0n)+v*y;if(w)out.set(m,w);else out.delete(m)}return out};
 for(const p of facts){put(rows,p.c,p.t);if(dead)return true}
 // Two opposite rows are an equation. Use it first if an unknown stands there alone.
 for(let again=true;again;){
  again=false;
  for(const {c,t} of rows.values()){
   const other=rows.get(named(t,-1n)),unit=[...t].find(([,a])=>abs(a)===1n);
   if(!other||c+other.c!==0n||!unit)continue;
   const [x,sign]=unit,next=new Map();
   for(const r of rows.values()){const k=-(r.t.get(x)??0n)*sign;put(next,r.c+c*k,k?sum(r.t,1n,t,k):r.t);if(dead)return true}
   spend(rows.size);rows=next;again=true;break;
  }
 }
 for(;;){
  const count=new Map();
  for(const {t} of rows.values())for(const [m,a] of t){const n=count.get(m)||[0,0];n[a>0n?0:1]++;count.set(m,n)}
  let best=null,cost=Infinity;
  for(const [m,[a,b]] of count)if(a*b-a-b<cost){cost=a*b-a-b;best=m}
  if(best===null)return false;
  const next=new Map(),plus=[],minus=[];
  for(const [key,r] of rows){const a=r.t.get(best);if(a===undefined)next.set(key,r);else(a>0n?plus:minus).push(r)}
  spend(plus.length*minus.length+1);
  for(const p of plus)for(const q of minus){
   const a=p.t.get(best),b=-q.t.get(best),g=gcd(a,b);
   put(next,p.c*(b/g)+q.c*(a/g),sum(p.t,b/g,q.t,a/g));
   if(dead)return true;
   if(next.size>160)return false;
  }
  rows=next;
 }
}
let systems=0,yes=0,long=0;
if(part===0){
 const {infeasible}=require(path.join(src,'relations.js'));
 // Coefficients of one digit, of a word, around the largest exact double, and far beyond.
 const size=[()=>rnd(7)-3,()=>rnd(2)?rnd(5)-2:(rnd(2)?1:-1)*rnd(2**30),()=>rnd(2)?rnd(3)-1:(rnd(2)?1:-1)*(2**53-rnd(3)),()=>rnd(3)-1];
 for(let k=0;k<24000;k++){
  const kind=k%8<5?0:k%8-4,most=3+rnd(6),names=Array.from({length:most},(_,i)=>'v'+(k%5)+'_'+i),facts=[];
  const number=()=>kind===3&&!rnd(3)?BigInt(rnd(3)-1)*(1n<<BigInt(50+rnd(60)))+BigInt(rnd(5)):BigInt(size[kind]());
  for(let i=2+rnd(kind?7:12);i;i--){
   const t=new Map();for(let j=1+rnd(3);j;j--){const a=number();if(a)t.set(names[rnd(most)],a)}
   const f={c:BigInt(rnd(21)-12)*(kind&&rnd(2)?number()||1n:1n),t};facts.push(f);
   if(!rnd(5))facts.push({c:-f.c,t:new Map([...t].map(([m,a])=>[m,-a]))});   // an equation
   if(!rnd(6))facts.push({c:f.c+BigInt(rnd(3)-1),t:new Map([...t].reverse())});  // nearly the same again
  }
  if(kind===1){   // the answer depends on the last digit of a product: m * m - (m-1) * (m+1) = 1
   const m=BigInt(2**28+rnd(2**30)),s=rnd(2)?1n:-1n,[x,y]=names,of=(c,...a)=>facts.push({c,t:new Map(a)});facts.length=0;
   of(0n,[x,m],[y,-(m-s)]);of(-1n,[x,-(m+s)],[y,m]);of(m*BigInt(rnd(5)-2),[y,rnd(2)?1n:-1n]);
  }
  if(kind>1&&k%3===0){   // the answer depends on the rounding of a sum: long numbers cancel, and g * y + c is left
   const L=(1n<<BigInt(60+rnd(40)))+1n,g=BigInt(2+rnd(9)),b=BigInt(1+rnd(9)),c=BigInt(rnd(90)-45),d=BigInt(rnd(60)-30),[x,y]=names;facts.length=0;
   facts.push({c,t:new Map([[x,L],[y,g+b]])},{c:d,t:new Map([[x,-L],[y,-b]])},{c:-floorDiv(c+d,g)-BigInt(rnd(3)-1),t:new Map([[y,-1n]])});
  }
  const run=f=>{let cost=0;return [f(facts,n=>cost+=n),cost]+''};
  const want=run(plain),got=run(infeasible),again=run(infeasible);
  if(got!==want||again!==want)throw Error('The solver says '+got+' and then '+again+', and the plain one '+want+' about '+facts.map(f=>f.c+' '+named(f.t,1n)).join(' ; '));
  systems++;if(want.startsWith('true'))yes++;if(kind>1)long++;
 }
 if(yes<4000||yes>20000)throw Error('Too one-sided: '+yes+' of '+systems);
}
// least.js: is x never negative? The same x with other facts and other least values is another question.
let questions=0,proved=0;
if(part===0){
 const {World,atom,con,add,mul,scale}=require(path.join(src,'least.js')),names=['i','k','n'];
 const some=()=>{let x=con(BigInt(rnd(7)-3));for(let j=1+rnd(3);j;j--){let t=atom(names[rnd(3)]);if(!rnd(3))t=mul(t,atom(names[rnd(3)]));x=add(x,scale(t,[BigInt(rnd(7)-3),1n]))}return x};
 for(let k=0;k<1500;k++){
  const x=some(),facts=[some(),some(),some()];
  for(let j=0;j<12;j++){
   const given=facts.filter(()=>rnd(2)),low=names.filter(()=>rnd(4)).map(n=>[n,BigInt(rnd(3))]);
   const ask=how=>{const w=new World();for(const [n,v] of low)w.low.set(n,v);const left=w.left,yes=how(w);return yes+' for '+(left-w.left)};
   const want=ask(w=>{w.stop=w.left-700;return w.prove_(x,given,4)}),got=ask(w=>w.prove(x,given));
   if(got!==want)throw Error('A kept answer about '+[...x].map(([m,t])=>t.c[0]+' '+m).join(' + ')+' is '+got+' and not '+want);
   questions++;if(want.startsWith('true'))proved++;
  }
 }
 if(proved<1000)throw Error('Too few are proved: '+proved);
}
// Two questions with the same number in the table of kept answers, and with different answers.
if(part===0){
 const {infeasible}=require(path.join(src,'relations.js')),L=1n<<32n,f=(c,...a)=>({c,t:new Map(a)}),none=()=>{};
 const pairs=[[[f(-2n*L,['cx',1n]),f(L,['cx',-1n])],[f(-L,['cx',1n]),f(2n*L,['cx',-1n])]],[[f(-5n,['cx',1n],['cy',3n]),f(4n,['cx',-1n],['cy',-3n])],[f(-5n,['cx',1n+L],['cy',3n]),f(4n,['cx',-1n],['cy',-3n])]]];
 for(const [i,[a,b]] of pairs.entries())if(!infeasible(a,none)||infeasible(b,none)||!infeasible(a,none))throw Error('Two questions are taken for the same one: the '+(i?'factors':'constants')+' differ.');
}
const p=(...x)=>x.join('\n')+'\n';
// A program and the places where the others differ from it.
const families=[
 [p('halt def main(n: int, k: int) -> int:','    require n >= 0','    var s: int = 0','    var i: int = 0','    while i < n:','        s = s + i','        i = i + 1','    return s'),
  ['n: int,','n: int[0..100],'],['n: int,','n: int[0..1000],'],['i < n','i <= n'],['i + 1','i + 2'],['s + i','s + k'],['s + i','s - i'],['n >= 0','n >= 1'],['n >= 0','n >= 0 and k >= 0'],['var i: int = 0','var i: int = 1']],
 [p('halt def main(a: int[10], x: int) -> int:','    var n: int = 0','    var i: int = 0','    while i < len(a):','        if a[i] == x:','            n = n + 1','        i = i + 1','    return n'),
  ['int[10]','int[20]'],['i < len(a)','i <= len(a)'],['a[i]','a[i + 1]'],['a[i]','a[0]'],['var i: int = 0','var i: int = 1'],['n + 1','n + a[i]'],['n + 1','n + x']],
 [p('halt def step(n: int) -> int:','    require n >= 1','    ensure result >= 0 and result < n','    return n / 2','','halt def main(n: int) -> int:','    require n >= 0','    var x: int = n','    var c: int = 0','    while x > 0:','        x = step(x)','        c = c + 1','    return c'),
  ['result < n','result <= n'],['n / 2','n - 1'],['n / 2','n / 3'],['x > 0','x > 1'],['result >= 0 and ',''],['c + 1','c + x'],['    ensure result >= 0 and result < n\n','']],
 [p('halt def gcd(a: int, b: int) -> int:','    require a >= 0 and b >= 0','    if b == 0:','        return a','    return gcd(b, a % b)','','halt def main(a: int, b: int) -> int:','    require a >= 0 and b >= 0','    return gcd(a, b)'),
  ['a % b','a - a / b * b'],['return a\n','return a + 1\n'],['gcd(a, b)\n','gcd(b, a)\n'],['    return gcd(a, b)','    return gcd(a, b) + gcd(b, a)'],['a: int, b: int) -> int:\n    require a >= 0 and b >= 0\n    return gcd','a: int[0..99], b: int[0..99]) -> int:\n    return gcd']],
 [p('def main(n: int) -> int:','    var x: int = n','    while x != 0:','        x = x - 1','    return x'),
  ['x - 1','x - 2'],['x - 1','x + 1'],['x != 0','x > 0'],['x != 0','x < 0'],['int = n','int = n * n'],['int = n','int = 7'],['int = n','int = 0 - 7'],['def main','somehalt def main'],['def main','splithalt def main'],['x - 1','x / 2']],
 [p('halt def main(n: int) -> int:','    require n >= 1','    var x: int = n','    var y: int = 1','    while x > y:','        x = (x + y) / 2','        y = n / x','    return x'),
  ['var y: int = 1','var y: int = 0'],['x > y','x >= y'],['/ 2','/ 3'],['n >= 1','n >= 0'],['return x','return y']],
 [p('halt def main(n: int, m: int) -> int:','    var t: int = 0','    for i in range(8):','        for j in range(8):','            if i < n:','                t = t + i * j + m','    return t'),
  ['range(8)','range(9)'],['i * j','i + j'],['i * j','j * j'],['+ m','- m'],['i < n','j < n'],['m: int)','m: int[0..5])'],['m: int)','m: nonzero int)']],
 [p('halt def main(p: int, q: int) -> int:','    require p <= q','    ensure result >= p','    var x: int = p','    while x < q:','        x = x + 1','    return x'),
  ['p <= q','p <= q + 5'],['p <= q','p >= q'],['p <= q','p < q'],['result >= p','result == q'],['p <= q\n    ensure result >= p','p <= q + 5\n    ensure result == q'],['result >= p','result > p'],['p <= q\n    ensure result >= p','p < q\n    ensure result > p']],
 [p('halt def fib(n: int) -> int:','    require n >= 0','    if n < 2:','        return n','    return fib(n - 1) + fib(n - 2)','','halt def main(n: int) -> int:','    require n >= 0','    return fib(n)'),
  ['fib(n - 2)','fib(n - 1)'],['n < 2','n < 3'],['return n\n','return 1\n'],['return fib(n)','return fib(n + 1)'],['fib(n - 1) + ','']],
 [p('def main(n: int) -> int:','    var x: int = n','    var c: int = 0','    while x > 1:','        if x % 2 == 0:','            x = x / 2','        else:','            x = x + 1','        c = c + 1','    return c'),
  ['x + 1','x + 3'],['x + 1','x + 5'],['x + 1','x - 1'],['x + 1','x * 3 - 1'],['x / 2','x / 4'],['x > 1','x > 3'],['x > 1','x != 1'],['x % 2','x % 3']],
 [p('def f(q: int[9], n: int) -> int:','    if n <= 0:','        return len(q)','    if len(q) < 9:','        append(q, n)','    let a = f(q, n - 1)','    return a * 10 + len(q)','def main(n: int[0..8]) -> int:','    list q: int[9] = [4]','    let r = f(q, n)','    return r + len(q)'),
  ['return a * 10','return a * 11'],['n - 1','n - 2'],['len(q) < 9','len(q) < 8'],['len(q) < 9','len(q) <= 9'],['n <= 0','n < 0'],['return len(q)','return 0'],['int[0..8]','int[0..9]'],['int[0..8]','int'],['return a * 10 + len(q)','return pop(q)']],
 [p('def f(e: int[0..3][=4], u: int[0..3], seen: bool[=4]):','    if seen[u]:','        return','    seen[u] = true','    f(e, e[u], seen)','    f(e, 3 - u, seen)','def main(e: int[0..3][=4]) -> int:','    var seen: bool[=4] = false','    f(e, 0, seen)','    return 1 if seen[3] else 0'),
  ['seen[u] = true','seen[0] = true'],['seen[u] = true','seen[u] = false'],['if seen[u]','if not seen[u]'],['3 - u','u'],['f(e, 3 - u, seen)','f(e, e[e[u]], seen)'],['    if seen[u]:\n        return\n','']],
];
const load=()=>{for(const k of Object.keys(require.cache))if(k.startsWith(src+path.sep))delete require.cache[k];const of=f=>require(path.join(src,f));return {emit:of('emit.js'),cost:of('cost.js'),engine:of('engine.js'),halt:of('halt.js')}};
const text=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?v+'n':v instanceof Map?[...v]:v);
const said=f=>{try{return text(f())}catch(e){if(!e?.diagnostic)throw e;return text(e.diagnostic)}};
const ask=(m,s)=>({code:said(()=>m.emit(s)),limits:said(()=>m.cost.proved(s,m.engine.compile(s).at(-1).name)),halting:said(()=>{const r=m.halt.decide(s);return r.ok?m.halt.report(r):r})});
// What a function promised before is part of the question.
if(part===0){
 const R=load().engine,s='def f(n: int) -> int:\n    if n > 100:\n        return n - 10\n    return f(f(n + 11))\ndef main(n: int) -> int:\n    return f(n)\n',n=o=>(R.promised(R.compile(s,o)).get('f')||[]).length,said=[n(),n({promised:new Map([['f',[]]])}),n()];
 if(!said[0]||said[1]||said[2]!==said[0])throw Error('A function that may promise nothing promises '+said[1]+' things, and '+said[0]+' without that.');
}
let programs=0,used=0;
families.forEach(([base,...changes],k)=>{
 if(k%parts!==part)return;
 const all=[base,...changes.map(([a,b])=>{if(!base.includes(a))throw Error('No '+a+' in '+base);return base.replaceAll(a,b)})];
 const alone=all.map(s=>ask(load(),s)),shared=load(),same=new Map(all.map(s=>[s.length,s]));
 const check=(s,want)=>{said(()=>shared.engine.check(same.get(s.length)));const got=ask(shared,s);for(const part of ['code','limits','halting'])if(got[part]!==want[part])throw Error('After other programs the '+part+' differ from those of a first compilation.\n'+s+'\n'+want[part].slice(0,1500)+'\n'+got[part].slice(0,1500));programs++};
 all.forEach((s,i)=>check(s,alone[i]));
 for(let i=all.length-1;i>=0;i--)check(all[i],alone[i]);   // and in another order, with everything kept
 // An answer that was kept costs the effort that it took, so the work on a program is the same as well.
 if(k<2){
  const work=(first,s)=>{const m=load(),L=require(path.join(src,'relations.js')),old=L.analyze;let sum=0;L.analyze=(...x)=>{const r=old(...x);sum+=r.work;return r};const go=s=>said(()=>m.engine.compile(s,{spans:new Map(),effort:2500,optimize:false,smart:false,machine:false}));first.forEach(go);sum=0;go(s);return sum};
  const own=work([],base),later=work(all.slice(1),base);if(!own||own!==later)throw Error('The work on a program is '+own+', and after others '+later+'.');
 }
 used+=shared.engine.again.again;if(shared.engine.again.strange)throw Error('An analysis read something that is not part of the question.');
});
if(used<5)throw Error('Hardly anything was kept: '+used);
console.log('PASS '+(part?'':systems+' systems ('+yes+' impossible, '+long+' with long numbers) agree with the plain solver, '+questions+' kept answers with fresh ones ('+proved+' proved), and ')+programs+' compilations among others agree with the first ones ('+used+' answers used again).');
