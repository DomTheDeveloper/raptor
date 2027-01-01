/* The halting machine. Given a program, answer one of
     halts     every admitted input reaches a return
     never     no admitted input does
     depends   some do and some do not, with proof of each
     unknown   this machine cannot tell
   No machine can answer every program, so "unknown" can never be removed.
   Every other answer comes from the checker's own proofs (halt.js only chooses
   which conditions on the inputs to try) or from running one input until it
   returns or repeats an earlier state exactly. */
const Halting=(()=>{
'use strict';
const node=typeof module!=='undefined'&&module.exports;
const R=node?require('./engine.js'):Raptor,VM=node?require('./vm.js'):ExactVM,Guess=node?require('./predict.js'):Prediction,Areas=node?require('./regions.js'):Regions;
const limits={effort:20000,total:400000,judgements:400,depth:5,trips:20000,bits:4096,examples:3000,inputs:4096};
const num=v=>({k:'num',v:BigInt(v),line:0}),ref=name=>({k:'name',name,line:0}),bin=(op,a,b)=>({k:'binary',op,a,b,line:0});
const signs={'<':(a,b)=>a<b,'<=':(a,b)=>a<=b,'>':(a,b)=>a>b,'>=':(a,b)=>a>=b,'==':(a,b)=>a===b,'!=':(a,b)=>a!==b};
// Evaluate a requirement on concrete inputs.
function evaluate(e,env){
 if(e.k==='num')return e.v;
 if(e.k==='name')return env.get(e.name);
 if(e.k==='call')return BigInt(env.get(e.args[0].name).length);
 if(e.k==='logic')return e.op==='and'?evaluate(e.a,env)&&evaluate(e.b,env):evaluate(e.a,env)||evaluate(e.b,env);
 const a=evaluate(e.a,env),b=evaluate(e.b,env);
 return signs[e.op]?signs[e.op](a,b):e.op==='+'?a+b:e.op==='-'?a-b:e.op==='%'?a%b:a*b;
}
/* A condition on the inputs: what the prover assumes, how to test it on real
   inputs, how to say it, and the conditions that cover the opposite. */
const most=(t,k)=>({key:t.text+'<='+k,term:t,hi:k,given:bin('<=',t.e,num(k)),not:()=>[least(t,k+1n)]});
const least=(t,k)=>({key:t.text+'>='+k,term:t,lo:k,given:bin('>=',t.e,num(k)),not:()=>[most(t,k-1n)]});
const upto=(a,b)=>({pair:[a.text,b.text],key:a.text+' <= '+b.text,text:a.text+' <= '+b.text,given:bin('<=',a.e,b.e),not:()=>[above(a,b)]});
const above=(a,b)=>({above:[a.text,b.text],key:a.text+' > '+b.text,text:a.text+' > '+b.text,given:bin('>',a.e,b.e),not:()=>[upto(a,b)]});
// Any comparison. One of the form x + c <= k is written as a bound on x.
const across=e=>{
 const one=x=>x.k==='name'?[x,0n]:x.k==='binary'&&'+-'.includes(x.op)&&x.b.k==='num'&&x.a.k==='name'?[x.a,x.op==='+'?x.b.v:-x.b.v]:null,l=e.b.k==='num'&&one(e.a);
 if(l){const t={text:l[0].name,e:ref(l[0].name)},k=e.b.v-l[1];if(e.op==='<=')return most(t,k);if(e.op==='>=')return least(t,k)}
 const show=x=>x.k==='num'?String(x.v):x.k==='name'?x.name:show(x.a)+' '+x.op+' '+(x.b.k==='binary'?'('+show(x.b)+')':show(x.b)),text=show(e.a)+' '+e.op+' '+show(e.b);
 return {key:text,text,given:e,not:()=>[across({...e,op:{'<':'>=','<=':'>','>':'<=','>=':'<'}[e.op]})]};
};
const rest=(t,m,r)=>({key:t.text+'%'+m+'='+r,term:t,m,r,ghost:'$'+t.text+'/'+m,
 given:bin('==',t.e,bin('+',bin('*',num(m),ref('$'+t.text+'/'+m)),num(r))),
 not:()=>Array.from({length:Number(m)},(_,i)=>BigInt(i)).filter(i=>i!==r).map(i=>rest(t,m,i))});
const test=(c,env)=>c.pass?c.pass(env):c.m?((evaluate(c.term.e,env)%c.m)+c.m)%c.m===c.r:evaluate(c.given,env);
// Say a list of conditions, joining bounds on one term.
function say(cell){
 const out=[],bounds=new Map(),pairs=new Set(cell.filter(c=>c.pair).map(c=>c.text));
 for(const c of cell){
  // a <= b and b <= a
  if(c.pair&&pairs.has(c.pair[1]+' <= '+c.pair[0])){const [a,b]=c.pair;if(cell.find(x=>x.pair&&[a,b].includes(x.pair[0])&&[a,b].includes(x.pair[1]))===c)out.push(a+' == '+b);continue}
  if(c.m)out.push(c.m===2n?c.term.text+' is '+(c.r?'odd':'even'):c.term.text+' leaves '+c.r+' when divided by '+c.m);
  else if(c.term){const b=bounds.get(c.term.text)||{};if(c.lo!==undefined&&(b.lo===undefined||c.lo>b.lo))b.lo=c.lo;if(c.hi!==undefined&&(b.hi===undefined||c.hi<b.hi))b.hi=c.hi;bounds.set(c.term.text,b)}
  else out.push(c.text);
 }
 return R.plainly([...[...bounds].map(([t,b])=>b.lo===b.hi?t+' == '+b.lo:b.lo===undefined?t+' <= '+b.hi:b.hi===undefined?t+' >= '+b.lo:b.lo+' <= '+t+' <= '+b.hi),...out].join(' and '))||'always';
}
const walk=(x,f)=>{if(Array.isArray(x))x.forEach(y=>walk(y,f));else if(x&&typeof x==='object'){f(x);for(const k of Object.keys(x))if(k!=='probe')walk(x[k],f)}};

/* under: 'when' looks only at the inputs that meet the function's own condition,
   'otherwise' only at the others. */
function machine(source,entry,under,fault){
 const cache=new Map(),about=JSON.stringify(fault);let spent=0,count=0;
 // One question to the checker: with these conditions, does the entry halt, never halt, or neither?
 function judge(cell,explain=false){
  const key=cell.map(c=>c.key).sort().join('&')+(explain?'!':'');
  if(cache.has(key))return cache.get(key);
  if(!explain&&cell.length&&(count>=(fault?250:limits.judgements)||spent>=limits.total))return {tired:true};
  count++;
  const ghosts=new Map(cell.filter(c=>c.ghost).map(c=>[c.ghost,{name:c.ghost,type:'int',declaration:'int'}]));
  const put=fault=>R.compile(source,{optimize:false,entry,probe:{under,fault,given:cell.map(c=>({e:c.given,line:0})),ghosts:[...ghosts.values()],explain,effort:explain?100000:limits.effort}});
  let fns;
  try{fns=put(fault)}
  // The whole program passed. A refusal of one part only means no answer for it.
  catch(e){if(!e?.diagnostic||!cell.length)throw e;const out={refused:e.code};cache.set(key,out);return out}
  let f=fns.at(-1),p=f.probe,out={fns,f,empty:p.empty,halts:!p.open.length&&p.sound,never:p.never,why:p.why,open:p.open};
  spent+=p.work||0;
  // Does every one of these inputs come to a bad operation, by induction over the calls?
  if(f.deepest&&fault&&!fault.pass&&fault.handled===undefined&&(fault.site===undefined||fault.open.length===1)&&!settled(out)&&!ghosts.size&&!cell.some(c=>c.pass&&!c.given))try{
   p=put({...fault,sure:true}).at(-1).probe;spent+=p.work||0;
   if(!p.open.length&&p.sound&&!p.empty)out={...out,halts:true,why:[...p.why,'The same holds for every such call, by induction.'],open:[]};
  }catch(e){if(!e?.diagnostic)throw e}
  cache.set(key,out);return out;
 }
 const settled=j=>j.empty||j.halts||j.never;
 const base=judge([]),f=base.f;
 const originals=f.params;
 const shown=new Map(originals.map((p,i)=>['$arg'+i,p.name]));
 const moved=new Set();walk(f.body,x=>{if(x.k==='var'&&shown.has(x.name))moved.add(shown.get(x.name))});

 // ---- Saying why
 function bound(p){   // p >= 0, as a comparison between source variables
  const name=n=>/^\$trips/.test(n)?'trips':shown.has(n)?shown.get(n):moved.has(n)?'the first '+n:n.replace(/\$arg(\d+)/g,(_,i)=>originals[i].name);
  const part=xs=>xs.map(([n,a],i)=>(i?' + ':'')+(a===1n?'':a+' * ')+name(n)).join('');
  const plus=p.t.filter(([,a])=>a>0n),minus=p.t.filter(([,a])=>a<0n).map(([n,a])=>[n,-a]);
  if(!plus.length)return part(minus)+' <= '+p.c;
  if(!minus.length)return part(plus)+' >= '+-p.c;
  const c=p.c;return part(plus)+(c>0n?' + '+c:'')+' >= '+part(minus)+(c<0n?' + '+-c:'');
 }
 function facts(ps){
  const seen=new Map(),out=[],flat=p=>p.t.map(([n,a])=>n+':'+a).sort().join(' ');
  for(const p of ps)seen.set(flat(p),p);
  for(const [k,p] of seen){
   const back={c:-p.c,t:p.t.map(([n,a])=>[n,-a])},other=seen.get(flat(back));
   if(other&&other.c===back.c){if(p.t[0][1]>0n)out.push(bound(p).replace(' >= ',' == '))}else out.push(bound(p));
  }
  return [...new Set(out)];
 }
 const at=w=>w.self?'the recursion':'the loop on line '+w.line;
 function because(cell,kind){
  const said=judge(cell,true),j=said.f?said:judge(cell),whys=[...j.why.values()],out=[],ends=j.f.probe.endless||new Map();
  if(kind==='halts'){
   const m=j.f.probe.measure;
   if(m&&!m.length)out.push('No run gets as far as a call to '+f.name+' again.');
   else if(m)out.push(m.length>1?'Every call lowers the first of ('+m.join(', ')+') that changes. Each has a floor, so the calls run out.':'Every call lowers '+m[0]+', which has a floor, so the calls run out.');
   for(const w of whys)if(w.falls&&!w.stays){
    const ms=w.falls.map(m=>m&&m.t.length?bound({c:0n,t:m.t}).replace(/ >= 0$/,'').replace(/^(.*) <= 0$/,'-($1)').replace(/^(.*) >= (.*)$/,(m,a,b)=>a+' - '+(/^[\w().]+$/.test(b)?b:'('+b+')')):null);
    // When the first trip always runs, the proof starts after it.
    const In=w.later?'From the second trip on, in '+at(w):'In '+at(w);
    if(w.classes){
     const x=w.classes.x.replace(/^\$arg(\d+)$/,(_,i)=>originals[i].name),n=w.classes.within,trip=w.self?'call':'trip';
     out.push('In '+at(w)+', '+x+' falls below where it was within '+(n===1?'one '+trip:n+' '+trip+'s')+', whatever '+x+' % '+w.classes.M+' is. The least '+x+' without an end would lead to a smaller one, so there is none.');
    }
    else if(w.prime)out.push('In '+at(w)+', '+w.prime+' goes up by 1 and no trip follows a prime number from 64 up. There is a prime between m and 2m for every m (Chebyshev), so it gets to one.');
    else if(w.ring)out.push(at(w).replace('the','The')+' goes round the '+w.ring.n+' places of '+w.ring.name+' and stops at the first that ends it. The compiler counts those places, and there is always one left.');
    else if(w.once)out.push(w.self?'The first run of the body already returns.':at(w).replace('the','The')+' ends during its first trip.');
    else if(!ms.length)out.push(w.later?'At most two trips can run in '+at(w)+'.':'At most one trip can run in '+at(w)+'.');
    else if(w.falls.some(m=>m?.until)&&!ms.some(x=>x===null||x.includes('$'))){
     // v + c counts down to 0. Said about v alone: v <= -c.
     const turns=w.falls.filter(m=>m?.until).map(m=>bound({c:-m.c,t:m.t.map(([n,a])=>[n,-a])})),k=w.falls.findIndex(m=>m?.until),before=ms.slice(0,k),rest=ms.filter((_,i)=>i>k&&!w.falls[i].until);
     // What comes first in dictionary order has to stand still before the rest counts.
     if(k)out.push(In+', '+(k>1?'no trip raises the first of ('+before.join(', ')+') that changes, and each has a floor. So none of them changes':before[0]+' never rises and has a floor. So it does not change')+' from some trip on. Then each trip gets closer to '+turns.join(' and ')+', which stays true once it holds. '+(rest.length?'After that '+(rest.length===1?rest[0]+' falls':'the first of ('+rest.join(', ')+') that changes falls')+' on every trip and has a floor, so the trips run out.':'No trip starts after that.'));
     else out.push(In+', '+turns.join(' and ')+' holds after some time and stays true, because each trip gets closer to it. '+(rest.length?'From then on '+(rest.length===1?rest[0]+' falls on every trip and has a floor':'every trip lowers the first of ('+rest.join(', ')+') that changes, and each has a floor')+', so the trips run out.':'No trip starts after that.'));
    }
    else if(ms.some(x=>x===null||x.includes('$')))out.push(In+', a measure with a floor falls on every trip.');
    else if(ms.length===1)out.push(In+', '+ms[0]+' falls on every trip and has a floor, so the trips run out.');
    else out.push(In+', every trip lowers the first of ('+ms.join(', ')+') that changes. Each has a floor, so the trips run out.');
   }
   if(!out.length)for(const p of j.f.proofs)if(/^Loop/.test(p)&&!ends.has(+/Line (\d+)/.exec(p)?.[1]))out.push(p.replace(/^Loop · /,''));
   if(!out.length)for(const [line,name] of ends)out.push('No run gets as far as the call to '+name+' on line '+line+', which never returns.');
   if(!out.length)out.push('No loop can run here without a fixed number of trips, so a return is always reached.');
   if(j.f.skeleton&&!m)out.push('Each call only leads to smaller calls, so the tree of calls is finite.');
  }else{
   const odd=cell.filter(c=>c.m),since=n=>odd.length?'Because '+say(odd)+', '+(n>1?'they rule':'it rules'):n>1?'They rule':'It rules';
   for(const w of whys)if(w.stays!==undefined&&!w.self&&ends.has(w.line))out.push('The call to '+ends.get(w.line)+' on line '+w.line+' never returns.');
   else if(w.stays!==undefined){
    const said=w.stays?.includes(null)?null:w.stays&&facts(w.stays),fs=said?.some(x=>x.includes('$'))?null:said,many=fs?.length>1;
    out.push(!fs?'In '+at(w)+', a condition that holds at the start of every trip also holds at the end, and it rules out every exit.':
     fs.length?(w.self?'In ':'At ')+at(w)+', '+fs.join(' and ')+(many?' hold':' holds')+(w.later?' after the first trip, and each later trip keeps ':' before the first trip, and each trip keeps ')+(many?'them':'it')+' true. '+since(fs.length)+' out every exit.':
     w.self?'Every path through the function calls it again, so nothing returns.':'The test of '+at(w)+' always passes, and nothing inside returns.');
   }
   if(!out.length&&j.f.probe.kept)out.push('Before it can return, every run must finish another call from this same case.');
   if(!out.length&&j.f.probe.calls)out.push('Every run reaches a call that never returns.');
   if(!out.length)out.push('For these inputs, no possible path reaches a return.');
  }
  return [...new Set(out)];
 }

 // ---- Running real inputs
 const runnable=!f.skeleton&&!f.vague&&!f.probe.kept&&!f.externalIO&&!f.usesFinite;
 const hidden=new Set();   // loops inside a for loop have a position that the variables do not show
 (function find(body,inside){for(const s of body){
  if(inside&&s.k==='while')hidden.add(s);
  for(const b of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(b)find(b,inside||s.k==='for');
 }})(f.body,false);
 /* Variables that can steer control. A counter that is only returned cannot
    change what happens next, so it is left out of the compared state. */
 const steers=(()=>{
  const keep=new Set(),names=x=>{const out=[];walk(x,y=>{if(['name','index','part'].includes(y.k)||y.k==='for'&&y.from)out.push(y.k==='for'?y.from:y.name);if(y.top)out.push(y.top)});return out},links=[];
  (function go(body){for(const s of body){
   if(s.k==='if'||s.k==='while'||s.k==='match')names(s.e).forEach(n=>keep.add(n));
   // A call that changes an array: what goes into it can depend on every argument.
   if(s.e?.changes)links.push([s.e.changes.map(i=>s.e.args[i].name),names(s.e)]);
   if(['let','var','set','array'].includes(s.k))links.push([[s.name],names(s.e)]);
   else if(s.k==='unpack')links.push([s.names,names(s.e)]);
   else if(s.k==='put')links.push([[s.name],names([s.e,s.at])]);
   else if(s.k==='for'&&s.from)links.push([[s.name],[s.from]]);
   else if(!['if','while','for','return','print'].includes(s.k)&&s.k!=='forever')names(s).forEach(n=>keep.add(n));
   for(const b of [s.body,s.yes,s.no,...(s.arms||[]).map(a=>a.body)])if(b)go(b);
  }})(f.body);
  for(let n=-1;n!==keep.size;){n=keep.size;for(const [to,from] of links)if(to.some(x=>keep.has(x)))from.forEach(x=>keep.add(x))}
  return keep;
 })();
 const number=new Map();walk(f.body,x=>{if(x.k==='while')number.set(x,number.size)});
 const variables=(name,v)=>!name.startsWith('$trips')&&!originals.some(p=>p.name===name&&moved.has(name))?[name.replace(/^\$arg(\d+)/,(_,i)=>originals[i].name),v]:null;
 function run(args,trips=limits.trips,log=null){
  if(!runnable)return {unknown:true};
  let n=0,power=1,lap=0,saved=null,cycle=null,big=false;
  // Nobody has to look through an array before a very long number has gone into one.
  const long=x=>typeof x==='bigint'&&(x>=huge||x<=-huge);let grown=args.some(a=>Array.isArray(a)&&a.some(long));
  const trip=(s,env,fn)=>{
   if(++n>trips)return true;
   if(log&&fn===f&&s.k==='while'&&log.length<200)log.push({line:s.line,state:[...env].filter(([k])=>!/^\$(next|side)/.test(k)).map(([k,c])=>variables(k,Array.isArray(c.value)?'['+c.value+']':String(c.value))).filter(Boolean)});
   const state=[],mine=fn===f&&s.k==='while'&&!hidden.has(s);let wide=false;
   for(const [name,cell] of env){
    const v=cell.value;if(Array.isArray(v)&&v.length>4096)n+=v.length>>6;   // looking at a long array takes as long as many trips
    if(Array.isArray(v)){if(grown)for(const x of v)if(typeof x==='bigint'&&(x>=huge||x<=-huge)){if(x>=vast||x<=-vast)return big=true;wide=true}}
    else if(typeof v==='bigint'&&(v>=huge||v<=-huge)){if(v>=vast||v<=-vast)return big=true;wide=true}
    if(!wide&&mine&&steers.has(name))state.push(name+'='+(Array.isArray(v)?'['+v+']':v));
   }
   // Comparing very long numbers costs more than it finds.
   if(wide||!mine)return false;
   // Brent's method: keep one old state, at distances that double.
   const now=number.get(s)+'|'+state.join('|');
   if(now===saved){
    cycle={line:s.line,trips:lap+1,state:state.filter(x=>!x.startsWith('$trips')&&!originals.some(p=>p.name===x.split('=')[0]&&moved.has(p.name))).map(x=>x.replace(/^\$arg(\d+)/,(_,i)=>originals[i].name).replace('=',' = '))};
    return true;
   }
   if(++lap===power){power*=2;lap=0;saved=now}
   return false;
  };
  const r=VM.execute(judge([]).fns,args,{trip,put:x=>{grown||=long(x)},writeLine:()=>{}});
  if(cycle)return {never:true,cycle,trips:n};
  if(r.ok)return {halts:true,value:r.value,trips:n};
  if(r.code==='FuelExhausted'||r.code==='HostLimit')return {unknown:true,trips:n,big};
  if(f.maybe||f.failures?.length)return {halts:true,error:r.code,trips:n};
  return {invalid:true,code:r.code,message:r.message};
 }
 const call=args=>f.name+'('+R.given(f,args).map(x=>typeof x==='string'?JSON.stringify(x):Array.isArray(x)?'['+x.join(', ')+']':String(x)).join(', ')+')';
 const texts=new Set();
 const literals=new Set();
 walk([f.body,f.when],x=>{if(x.k==='num'&&x.v<1n<<64n&&-x.v<1n<<64n)literals.add(x.v)});
 for(const p of originals)for(const v of [p.floor,p.ceiling,...(p.domain||[])])if(v!==undefined)literals.add(v);
 if(fault)walk(f.body,x=>{if(x.k==='array'&&x.exact)literals.add(BigInt(x.exact))});
 const envOf=args=>new Map(originals.map((p,i)=>[p.name,typeof args[i]==='string'?[...args[i]]:args[i]]));
 function admitted(args){
  const env=envOf(args);
  for(const [i,p] of originals.entries())if(p.type==='int'){
   const x=args[i];if(p.floor!==undefined&&x<p.floor||p.ceiling!==undefined&&x>p.ceiling||p.domain&&(x<p.domain[0]||x>p.domain[1])||p.nonzero&&x===0n)return false;
  }
  if(originals.some((p,i)=>p.cells&&args[i].some(x=>x<p.cells.domain[0]||x>p.cells.domain[1])))return false;
  return base.f.requires.every(s=>evaluate(s.e,env));
 }
 // An element of an array of u8 is a u8.
 const into=(p,v)=>{if(!p.cells)return v;const [lo,hi]=p.cells.domain,n=hi-lo+1n;return v>=lo&&v<=hi?v:lo+((v-lo)%n+n)%n};
 // Small inputs first, then values near every number in the program.
 const pool=(()=>{
  const near=[...literals].sort((a,b)=>(a<0n?-a:a)<(b<0n?-b:b)?-1:1).slice(0,12).flatMap(k=>[k,k+1n,k-1n]);
  const ints=[...new Set([0n,1n,2n,3n,-1n,-2n,5n,...near,10n,7n,-3n,12n,27n,100n])];
  return originals.map(p=>{
   if(p.type==='int')return ints;
   const cap=p.exact||Math.min(4,Number(p.type.match(/\d+/)?.[0]||4)),text=p.type.startsWith('text');
   const sizes=p.exact?[p.exact]:Array.from({length:cap+1},(_,i)=>i),fills=[i=>BigInt(i+1),()=>0n,i=>BigInt((i*7+3)%5),i=>BigInt(-i)];
   return text?sizes.map(n=>'abcd1234'.repeat(Math.ceil(n/8)).slice(0,n)):sizes.flatMap(n=>fills.map(g=>Array.from({length:n},(_,i)=>into(p,g(i)))));
  });
 })();
 function* inputs(){
  const total=pool.reduce((a,p)=>a*p.length,1),seen=new Set(),n=pool.length;
  // Visit by the sum of positions, so that no input is starved.
  let given=0;
  for(let level=0;level<=pool.reduce((a,p)=>a+p.length-1,0)&&given<Math.min(total,limits.examples);level++){
   const pick=[];
   yield* (function* go(i,left){
    if(i===n){if(!left){given++;yield pick.map((k,i)=>pool[i][k])}return}
    if(given>=limits.examples)return;
    for(let k=0;k<=Math.min(left,pool[i].length-1);k++){pick[i]=k;yield* go(i+1,left-k)}
   })(0,level);
  }
 }
 const samples=[];for(const a of inputs())if(admitted(a))samples.push(a);
 const matches=(cell,args)=>{const env=envOf(args);return cell.every(c=>test(c,env))};
 // A proved region is only counted once an input inside it is known.
 function example(cell){
  const old=samples.find(a=>matches(cell,a));if(old)return old;
  const pools=originals.map((p,i)=>{
   if(p.type!=='int'){
    if(p.exact)return pool[i];
    const cap=Number(p.type.match(/\d+/)?.[0]||4),mine=cell.filter(c=>c.term?.text==='len('+p.name+')'),want=[...literals,...mine.flatMap(c=>[c.lo,c.hi]).filter(x=>x!==undefined)].flatMap(x=>[x,x-1n,x+1n]);
    const sizes=[...new Set(want)].filter(x=>x>=0n&&x<=BigInt(Math.min(cap,4096))).map(Number).slice(0,40);
    return [...pool[i],...sizes.map(k=>p.type.startsWith('text')?'a'.repeat(k):Array(k).fill(into(p,1n)))];
   }
   const mine=cell.filter(c=>c.term?.text===p.name),near=[0n,...literals,...mine.flatMap(c=>[c.lo,c.hi]).filter(x=>x!==undefined)],out=new Set();
   for(const x of near)for(let d=0n;d<=60n;d++)for(const v of [x+d,x-d])if(mine.every(c=>test(c,new Map([[p.name,v]]))))out.add(v);
   return [...out].sort((a,b)=>(a<0n?-a:a)<(b<0n?-b:b)?-1:1).slice(0,originals.length>1?25:400);
  });
  let budget=50000,found=null;const pick=[];
  (function go(i){
   if(found||budget<=0)return;
   if(i===pools.length){budget--;if(admitted(pick)&&matches(cell,pick))found=[...pick];return}
   for(const v of pools[i]){pick[i]=v;go(i+1)}
  })(0);
  return found;
 }

 // ---- Splitting the inputs
 const terms=originals.flatMap(p=>p.type==='int'?[{text:p.name,e:ref(p.name)}]:p.exact?[]:[{text:'len('+p.name+')',e:{k:'call',name:'len',args:[ref(p.name)],line:0}}]);
 const cuts=(()=>{
  const ks=[...new Set([0n,...literals])].sort((a,b)=>(a<0n?-a:a)<(b<0n?-b:b)?-1:1).slice(0,8),out=[],seen=new Set();
  for(const k of ks)for(const t of terms)for(const c of [most(t,k-1n),most(t,k)])if(!seen.has(c.key)){seen.add(c.key);out.push(c)}
  for(const a of terms)for(const b of terms)if(a!==b)out.push(upto(a,b));
  // Where the arguments of a helper cross a line that matters to it.
  const mine=new Set(originals.filter(p=>p.type==='int').map(p=>p.name)),put=(e,to)=>e.k==='name'?to.get(e.name)||e:{...e,...(e.a?{a:put(e.a,to)}:{}),...(e.b?{b:put(e.b,to)}:{})};
  const flat=e=>e.k==='num'||e.k==='name'&&mine.has(e.name)||e.k==='binary'&&'+-*'.includes(e.op)&&flat(e.a)&&flat(e.b);
  const lines=[];
  walk(f.body,x=>{
   const g=x.k==='call'&&base.fns.find(g=>g.name===x.name&&g!==f&&g.zones);if(!g)return;
   const to=new Map(g.params.map((p,i)=>[p.name,x.args[i]]));
   for(const z of [...g.zones.halts,...g.zones.never])for(const c of z)if(flat(put(c,to)))lines.push(across(put(c,to)));
  });
  // The tests before a bad operation, as conditions on the inputs. These are guesses too.
  const early=lines.splice(0);
  if(fault){
   const known=new Map(),sums=new Map();
   const linear=e=>{   // [constant, name -> coefficient]
    if(e.k==='num')return [e.v,new Map()];
    if(e.k==='name')return known.get(e.name)||(mine.has(e.name)&&!moved.has(e.name)?[0n,new Map([[e.name,1n]])]:null);
    const a=e.k==='binary'&&'+-*'.includes(e.op)&&linear(e.a),b=a&&linear(e.b);if(!b)return null;
    if(e.op==='*'){const [n,x]=a[1].size?[b,a]:[a,b];return n[1].size?null:[n[0]*x[0],new Map([...x[1]].map(([v,c])=>[v,c*n[0]]))]}
    const sign=e.op==='+'?1n:-1n,m=new Map(a[1]);for(const [v,c] of b[1])m.set(v,(m.get(v)||0n)+sign*c);
    return [a[0]+sign*b[0],m];
   };
   walk(f.body,s=>{
    if(s.k==='let'||s.k==='match'){const p=linear(s.e),name=s.k==='let'?s.name:s.arms.find(a=>a.tag==='Ok')?.name;if(p&&name)known.set(name,p)}
    if(s.k!=='if'||lines.length>=8)return;
    (function each(e){
     if(e.k==='logic'){each(e.a);each(e.b);return}
     const p=['<','<=','>','>=','==','!='].includes(e.op)&&linear({k:'binary',op:'-',a:e.a,b:e.b});if(!p)return;
     let [c,m]=p,vs=[...m].filter(([,k])=>k);if(!vs.length||vs.length>3)return;
     const abs=x=>x<0n?-x:x,g=vs.map(([,k])=>abs(k)).reduce((a,b)=>{while(b)[a,b]=[b,a%b];return a}),flip=vs[0][1]<0n&&vs.every(([,k])=>k<=0n)||vs.length>1&&vs[0][1]<0n;
     vs=vs.map(([v,k])=>[v,(flip?-k:k)/g]);
     const down=(a,b)=>a>=0n||a%b===0n?a/b:a/b-1n,at=flip?c:-c;   // now: sum of vs OP at / g
     const op=flip?{'<':'>','<=':'>=','>':'<','>=':'<='}[e.op]||e.op:e.op;
     const text=vs.map(([v,k],i)=>(i?k<0n?' - ':' + ':k<0n?'-':'')+(abs(k)===1n?'':abs(k)+' * ')+v).join('');
     const piece=([v,k])=>abs(k)===1n?ref(v):bin('*',num(abs(k)),ref(v));
     const t=vs.length===1&&vs[0][1]===1n?terms.find(t=>t.text===vs[0][0]):sums.get(text)||sums.set(text,{text,e:vs.slice(1).reduce((a,x)=>bin(x[1]<0n?'-':'+',a,piece(x)),vs[0][1]<0n?bin('-',num(0),piece(vs[0])):piece(vs[0]))}).get(text);
     const two=vs.length===2&&vs[0][1]===1n&&vs[1][1]===-1n&&at===0n&&vs.map(([v])=>terms.find(t=>t.text===v));
     if(two){lines.push(upto(two[0],two[1]),upto(two[1],two[0]));return}
     const low=down(at,g);   // the largest k with g * k <= at
     if(op==='<'||op==='>=')lines.push(most(t,low*g===at?low-1n:low));
     else lines.push(most(t,low));
     if((op==='=='||op==='!=')&&low*g===at)lines.push(most(t,low-1n));
    })(s.e);
   });
  }
  const fresh=xs=>xs.filter(c=>!seen.has(c.key)&&seen.add(c.key));
  // Where runs were seen to change. The proof has to confirm it.
  const near=(fault?.near||[]).map(k=>most(terms[0],BigInt(k)));
  return [...fresh(early),...fresh(near),...out,...fresh(lines)];
 })();
 const moduli=[...literals].map(x=>x<0n?-x:x).filter(x=>x>1n&&x<=12n).sort((a,b)=>a<b?-1:1).slice(0,4);
 const done=[],left=[];
 function solve(cell,depth){
  const j=judge(cell);
  if(j.empty)return;
  if(settled(j)){done.push({cell,kind:j.halts?'halts':'never'});return}
  if(j.tired||depth>=limits.depth+(fault?3:0)){left.push(cell);return}
  let part=null;
  const consider=pieces=>{
   const js=pieces.map(c=>judge([...cell,c]));
   if(js.some(j=>j.empty)&&js.filter(j=>!j.empty).length<2)return false;   // no real split
   const good=js.filter(settled).length;
   if(good===pieces.length){pieces.forEach(c=>solve([...cell,c],depth+1));return true}
   // Of two cuts that settle one side, the one that settles more is better.
   const sure=pieces.find((c,i)=>settled(js[i])),was=part?.sure,wider=was&&sure?.term&&sure.term===was.term&&(sure.hi!==undefined&&was.hi!==undefined&&sure.hi>was.hi||sure.lo!==undefined&&was.lo!==undefined&&sure.lo<was.lo);
   if(good&&(!part||pieces.length-good<part.bad||pieces.length-good===part.bad&&wider))part={pieces,sure,bad:pieces.length-good};
   return false;
  };
  for(const c of cuts)if(consider([c,...c.not()]))return;
  for(const m of moduli)for(const t of terms){const c=rest(t,m,0n);if(consider([c,...c.not()]))return}
  if(!part){
   // Nothing is settled by one cut. Divide by sign and look inside each part.
   const t=terms.find(t=>!t.text.startsWith('len(')&&!cell.some(c=>c.term===t));
   if(!t){left.push(cell);return}
   const c=most(t,0n),d=done.length,l=left.length;
   for(const p of [c,...c.not()])solve([...cell,p],depth+1);
   if(done.length===d){left.length=l;left.push(cell)}   // no gain, so say it once
   return;
  }
  for(const c of part.pieces)solve([...cell,c],depth+1);
 }
 const within=(a,b)=>b.every(c=>a.some(x=>x.key===c.key)||c.not().every(n=>judge([...a,n]).empty));
 function tidy(kind){
  let cells=done.filter(d=>d.kind===kind).map(d=>{
   let cell=d.cell;
   // Drop every condition that the proof does not need.
   for(const c of d.cell){const less=cell.filter(x=>x!==c);if(judge(less)[kind])cell=less}
   return cell;
  });
  cells=cells.filter((c,i)=>!cells.some((d,j)=>i!==j&&within(c,d)&&(!within(d,c)||j<i)));
  // Some regions add nothing to the simple ones, such as len(xs) <= 0 next to i <= -1 and len(xs) <= i.
  if(fault)for(const c of [...cells]){const rest=cells.filter(d=>d!==c&&d.length===1).map(([d])=>d.not());if(rest.length>1&&rest.every(n=>n.length===1)&&judge([...c,...rest.flat()]).empty)cells=cells.filter(d=>d!==c)}
  return cells;
 }
 function region(cell,kind){
  const args=example(cell),out={when:say(cell),cell,why:because(cell,kind)};
  if(!args)return {...out,bare:true};
  const r=run(args);out.example=call(args);if(fault)out.args=args;
  // The proof and the run must never disagree.
  if(kind==='halts'&&r.never||kind==='never'&&r.halts)throw Error('The proof and the run disagree on '+out.example);
  if(r.halts){out.value=r.error||String(r.value);out.trips=r.trips}
  return out;
 }
 // Guess the halting inputs from small runs and prove the guess for every integer.
 let foreseen;
 const predict=()=>{
  if(foreseen===undefined){if(last.source!==source||last.entry!==entry||last.under!==under||last.fault!==about)last={source,entry,under,fault:about,answer:foresee()};foreseen=last.answer}
  return foreseen;
 };
 function foresee(){
  if(f.usesFinite||f.vague||f.probe.kept||f.probe.calls)return null;
  if(f.externalIO)return streams();
  const line=runnable&&f.params.length===1?Guess.predict(f):null;
  return line?{...line,line,says:args=>line.says(args[0])}:Areas.predict(f);
 }
 /* A program that reads. The stream never ends: each read_byte() gives any byte, the end
    of the file or an error. Two predictions are combined. */
 function streams(){
  const every=Areas.predict(f,undefined,'every'),some=Areas.predict(f,undefined,'some');
  if(!every&&!some)return null;
  const says=args=>{
   const e=every?.says(args),s=some?.says(args);
   return e==='out'||s==='out'?'out':e==='halts'?'halts':s==='never'?'never':e&&s?'depends':'unknown';
  };
  return {every,some,says,stream:true};
 }
 const tape=s=>{
  const word=x=>x==='EndOfFileError'?'end of file':x==='ReadError'?'a read error':String(x),list=xs=>xs.map(word).join(', ');
  if(!s)return null;
  if(s.again)return !s.again.length?null:(s.reads.length?list(s.reads)+', then ':'')+list(s.again)+(s.again.length>1?', in turn, ':' ')+'again and again';
  return s.open?list(s.reads)+' and so on':s.reads.length?list(s.reads):'nothing';
 };
 // Both conditions at once, with the bounds on one term joined.
 function both(a,b){
  const low=new Map(),high=new Map(),more=new Set();
  for(const c of [a,b].flatMap(r=>r.when==='always'?[]:r.when.split(' and '))){
   const two=/^(-?\d+) <= (.+) <= (-?\d+)$/.exec(c),one=/^(.+) (>=|<=|==) (-?\d+)$/.exec(c);
   const up=(t,v)=>{if(!low.has(t)||low.get(t)<v)low.set(t,v)},down=(t,v)=>{if(!high.has(t)||high.get(t)>v)high.set(t,v)};
   if(two){up(two[2],BigInt(two[1]));down(two[2],BigInt(two[3]))}
   else if(one){if(one[2]!=='<=')up(one[1],BigInt(one[3]));if(one[2]!=='>=')down(one[1],BigInt(one[3]))}
   else more.add(c);
  }
  const out=[];
  for(const t of new Set([...low.keys(),...high.keys()])){
   const l=low.get(t),h=high.get(t);if(l!==undefined&&h!==undefined&&l>h)return null;
   out.push(l===h?t+' == '+l:l===undefined?t+' <= '+h:h===undefined?t+' >= '+l:l+' <= '+t+' <= '+h);
  }
  return {when:[...out,...more].join(' and ')||'always',holds:v=>a.holds(v)&&b.holds(v)};
 }
 function streamed(){
  const {every,some,says}=predict(),ways=' Every byte, the end of the file and a read error were followed.';
  const halts=every?areas(every,'halts').map(x=>({...x,why:x.why.map(w=>w+ways)})):[];
  const never=some?areas(some,'never').map(x=>({...x,why:['Whatever is read, the trips lead only to states of a few kinds. Each kind leads only to those kinds again, and none of them returns.']})):[];
  if(every&&some){
   const found=new Map();for(const a of every.describe('never'))for(const b of some.describe('halts')){const r=both(a,b);if(r)found.set(r.when,r)}
   let rs=[...found.values()];if(rs.some(r=>r.when==='always'))rs=rs.filter(r=>r.when==='always');
   const mixed=[];for(const r of rs){
    const spots=near(every).filter(a=>r.holds(a)&&says(a)==='depends');if(!spots.length)continue;
    const cell=r.when==='always'?[]:[{key:'depends'+r.when,text:r.when,plain:false,pass:env=>r.holds(every.inputs.map(v=>env.get(v)))}];
    const got=spots.slice(0,40).map(a=>[a,tape(some.stream(a)),tape(every.stream(a))]),[a,h,n]=got.find(x=>x[1]&&x[1]!=='nothing'&&x[2])||got[0];
    mixed.push({when:r.when,cell,predicted:true,example:call(a),ends:h,runs:n,
     why:['From each of these inputs, some answers of read_byte() lead to a return, and others keep the run going forever.']});
   }
   const real=xs=>xs.some(x=>!x.bare),kinds=[real(halts),real(never),mixed.length>0].filter(Boolean).length;
   if([...halts,...never].some(x=>x.bare)&&!kinds)return null;
   const h=halts.filter(x=>!x.bare),n=never.filter(x=>!x.bare);
   return {verdict:mixed.length||h.length&&n.length?'depends':h.length?'halts':'never',exact:h.length===halts.length&&n.length===never.length,halts:h,never:n,mixed,
    unknown:[...halts,...never].filter(x=>x.bare).map(x=>x.when)};
  }
  // Only one of the two questions was answered.
  const p=every||some,other=areas(p,every?'never':'halts').filter(x=>!x.bare),mine=(every?halts:never).filter(x=>!x.bare);
  if(!other.length&&mine.length)return {verdict:every?'halts':'never',exact:true,halts,never,mixed:[],unknown:[]};
  const half=other.map(x=>x.when+(every?' (some stream runs forever, but it is not known whether one halts)':' (some stream halts, but it is not known whether every one does)'));
  return {verdict:mine.length&&other.length?'depends':'unknown',exact:false,halts,never,mixed:[],unknown:half};
 }
 // Small inputs, the smallest first.
 const near=p=>{
  const n=p.inputs.length,line=Array.from({length:61},(_,i)=>BigInt((i%2?-1:1)*Math.ceil(i/2))),far=a=>a.reduce((s,v)=>s+(v<0n?1n-2n*v:2n*v),0n);
  return (n<1?[[]]:n<2?line.map(a=>[a]):n<3?line.flatMap(a=>line.map(b=>[a,b])):[...samples,...p.seen.map(v=>v.map(BigInt))]).sort((x,y)=>Number(far(x)-far(y)));
 };
 // The answers for two inputs, or for a function that calls itself twice.
 function areas(p,kind){
  const list=p.describe(kind),names=p.inputs,name=v=>v.replace(/^\$arg(\d+)/,(_,i)=>originals[i].name),q=r=>{
   const one=(form,size)=>{
    const part=s=>form.map((c,i)=>c*s>0?(s<0?' - ':' + ')+(Math.abs(c)===1?'':Math.abs(c)+' * ')+name(r.vars[i]):'').join(''),t=(part(1)+part(-1)).replace(/^ \+ /,'').replace(/^ - /,'-');
    if(!size)return t;const on=form.map((c,i)=>c?i:-1).filter(i=>i>=0);
    return on.length===2&&form[on[0]]===1&&form[on[1]]===-1?'the distance between '+name(r.vars[on[0]])+' and '+name(r.vars[on[1]]):'the size of '+t;
   };
   return r.plain.map(x=>one(x,r.size)).join(' plus ');
  };
  const within=n=>n<=1?'On every trip':'At least once in every '+n+' trips',more=p.heads>1?', or the run goes on to a loop further down':'';
  let why;
  if(kind==='never')why=['From these inputs, the trips lead only to states of a few kinds. Each kind leads only to those kinds again, and none of them returns.'];
  else{
   const first=p.ranks?.first,second=[...new Set((p.ranks?.second||[]).map(x=>q(x.rank)))];
   if(!first&&!second.length)why=['Every one of them returns. Whole classes of them were followed together, and each returns within '+p.ranks?.trips+' trip'+(p.ranks?.trips===1?'':'s')+(p.ranks?.ran?' or comes to a single state that was run to its end.':'.')];
   else why=[within(p.ranks.trips)+' the run returns, or '+(first?q(first)+' gets smaller'+(second.length?', or it stays the same and '+second.join(' or ')+' gets smaller':more?', or it stays the same':''):second.join(' or ')+' gets smaller')+more+(p.ranks.ran?', or the run comes to a single state that was run to its end':'')+'. '+(first||second.length>1?'These have a floor and':'It has a floor and')+' cannot get smaller forever.'];
   if(!p.ranks)why=['Every one of them returns before its first trip ends.'];
  }
  const spots=near(p);
  return list.map(r=>{
   const cell=r.when==='always'?[]:[{key:kind+r.when,text:r.when,plain:!/ is | leaves /.test(r.when),pass:env=>r.holds(names.map(v=>env.get(v)))}],x={when:r.when,cell,why,predicted:true};
   const best=spots.find(a=>r.holds(a)&&p.says(a)===kind);if(!best)return {...x,bare:true};
   const out=run(best);x.example=call(best);if(fault)x.args=best;
   if(kind==='halts'&&out.never||kind==='never'&&out.halts)throw Error('The prediction and the run disagree on '+x.example);
   if(out.halts){x.value=out.error||String(out.value);x.trips=out.trips}
   return x;
  });
 }
 function predicted(kind){
  if(!predict().line)return areas(predict(),kind);
  const p=predict().line,t=terms[0],name=t.text,{rays,left}=Guess.describe(p,kind),admits=a=>p.says(a)===kind;
  if(!rays.length&&!left.length)return [];
  const list=rs=>rs.length<2?String(rs[0]):rs.slice(0,-1).join(', ')+' or '+rs.at(-1);
  const clause=({m,rs,lo,hi})=>[...(lo!==null?[name+' >= '+lo]:hi!==null?[name+' <= '+hi]:[]),...(m===1n?[]:m===2n?[name+' is '+(rs[0]?'odd':'even')]:[name+' leaves '+list(rs)+' when divided by '+m])].join(' and ')||'always';
  const cell=rays.length===1&&!left.length&&rays[0].m===1n?[...(rays[0].lo!==null?[least(t,rays[0].lo)]:[]),...(rays[0].hi!==null?[most(t,rays[0].hi)]:[])]:
   [{key:kind,text:[...rays.map(clause),...(left.length?[name+' is '+spans(left)]:[])].join(', or '),pass:env=>admits(env.get(name))}];
  const why=kind==='halts'?[p.smaller?'Each input either returns or comes to a point that a smaller number also passes through. Numbers cannot get smaller forever, so every one of them returns.':p.longest===Infinity?'Every one of them returns. Whole classes of them pass through one state, and a run from there settles each class.':'Every one of them returns within '+p.longest+' trip'+(p.longest===1?'':'s')+'.']:
   ['From these inputs, the trips lead only to states of a few kinds. Each kind leads only to those kinds again, and none of them returns.'];
  let best=null;for(let a=0n;best===null&&a<2000n;a++)best=admits(a)?a:admits(-a)?-a:null;
  const x={when:say(cell),cell,why,predicted:true};
  if(best===null)return [{...x,bare:true}];
  const r=run([best]);x.example=call([best]);if(fault)x.args=[best];
  if(kind==='halts'&&r.never||kind==='never'&&r.halts)throw Error('The prediction and the run disagree on '+x.example);
  if(r.halts){x.value=r.error||String(r.value);x.trips=r.trips}
  return [x];
 }
 return {predict,predicted,streamed,tape,judge,solve,tidy,region,run,call,samples,left,admitted,base,f,example,matches,because,terms,runnable,originals,say,stats:()=>({judgements:count,work:spent})};
}
let last={};   // the prediction for the last program, since inputs are often asked one by one
const huge=1n<<256n,vast=1n<<BigInt(limits.bits),words={halts:'halt',never:'nohalt',depends:'splithalt',unknown:'mayhalt'};
function told(r){   // what one run showed
 if(!r.halts&&!r.cycle.state.length)return 'At line '+r.cycle.line+', nothing that could stop the program ever changes, so it repeats forever.';
 if(r.halts)return 'It returned '+(r.error||r.value)+' after '+r.trips+' trip'+(r.trips===1?'':'s')+'.';
 return 'At line '+r.cycle.line+', '+r.cycle.state.join(', ')+' comes back after '+r.cycle.trips+' more trip'+(r.cycle.trips===1?'':'s')+'. The same state always does the same thing, so it repeats forever.';
}
// One run without a proof. Only a return settles anything.
function tried(fns,args,options){
 if(fns.some(x=>x.externalIO))return '';
 const r=VM.execute(fns,args,{fuel:options.trips??1000000,writeLine:()=>{}});
 return r.ok?String(r.value):['FuelExhausted','HostLimit'].includes(r.code)?'':r.code;
}
const supplied=(f,ps,args)=>args.length!==ps.length?{ok:false,code:'Arity',line:f.line,message:'Supply exactly '+ps.length+' inputs.'}:
 ps.map((p,i)=>p.type==='int'?BigInt(args[i]):Array.isArray(args[i])?args[i].map(BigInt):args[i]);
function beyond(fns,options,e){
 const f=fns.at(-1),out={ok:true,name:f.name,declared:f.claim,params:f.params.map(p=>p.name),verdict:'unknown',inputs:f.params.map(p=>({name:p.name,type:p.type,low:p.floor??p.domain?.[0],high:p.ceiling??p.domain?.[1]})),side:()=>null,keyword:'mayhalt',exact:false,halts:[],never:[],unknown:['anything. '+e.message.replace(/\.$/,'')],judgements:0,work:0};
 if(!options.args)return out;
 const args=supplied(f,f.params,options.args);if(!Array.isArray(args))return args;
 const r=tried(fns,args,options);
 if(r==='Invalid')return {ok:false,code:r,line:f.line,message:'The program does not admit this input.'};
 return {...out,input:f.name+'('+options.args.map(x=>JSON.stringify(x,(k,v)=>typeof v==='bigint'?String(v):v)).join(', ')+')',verdict:r?'halts':'unknown',why:[r?'It returned '+r+'.':'It was still running when the machine stopped it, and no proof was found either way.'],value:r||undefined,keyword:undefined};
}
function decide(source,options={}){
 let m;
 try{source=R.ranged(source)}catch(e){if(!e?.diagnostic)throw e;return {ok:false,code:e.code,line:e.line,message:e.message}}
 try{m=machine(source,options.entry,options.given,options.fault)}
 catch(e){
  if(!e?.diagnostic)throw e;
  // A shape of recursion that the machine has no method for. The program may still be safe.
  let fns=null;
  if(e.code==='Unbounded')try{fns=R.compile(source,{trust:true,entry:options.entry})}catch(x){if(!x?.diagnostic)throw x;e=x}
  return fns?beyond(fns,options,e):{ok:false,code:e.code,line:e.line,message:e.message};
 }
 if(options.given&&m.base.empty)return {ok:true,none:true};
 options.see?.(m);
 const {f,base}=m,head={ok:true,name:f.name,declared:f.declared||'mayhalt',params:m.originals.map(p=>p.name)};
 // For one input: which side it is on, whether by proof, and its first trips.
 const side=regions=>args=>{
  if(args.length!==m.originals.length||!m.admitted(args))return null;
  const known=['halts','never','mixed'].find(k=>regions[k]?.some(x=>x.runs!==true&&m.matches(x.cell,args)))?.replace('mixed','depends'),log=[],r=m.run(args,3000,log);
  const p=known==='depends'?m.predict():null,both=p?.every&&p.some?{ends:m.tape(p.some.stream(args)),loops:m.tape(p.every.stream(args))}:{};
  return {...both,verdict:known||(r.halts?'halts':r.never?'never':'unknown'),proved:!!known,value:r.halts?String(r.error||r.value):undefined,trips:r.trips,cycle:r.cycle,log};
 };
 // What an unproved helper does is not known, so neither is what its caller does.
 const calls=f.probe.calls;
 const finish=(verdict,more)=>{
  // Not every input is decided, but what is known to halt can still be promised.
  const promise=options.args||options.brief||more.exact!==false?null:promised(source,f,more.halts),keyword=promise?'somehalt':more.exact===false?'mayhalt':words[verdict];
  return {...head,verdict,inputs:m.originals.map(p=>({name:p.name,type:p.type,low:p.floor??p.domain?.[0],high:p.ceiling??p.domain?.[1]})),side:side(more),keyword,...more,...m.stats(),...(promise||{}),...(f.when&&!options.args&&!options.brief?{broken:R.check(source).message,condition:/\)[^#]*? when ([^#]*?)\s*:\s*(#.*)?$/.exec(source.split('\n')[f.line-1]||'')?.[1]}:{}),...(options.args||options.brief||promise?{}:{refused:accepts(source,f,keyword)})};
 };
 const offer=halts=>options.brief?undefined:finite(source,m,halts);
 if(options.args){
  const args=supplied(f,m.originals,options.args);if(!Array.isArray(args))return args;
  if(!m.admitted(args))return {ok:false,code:'Invalid',line:f.line,message:'The program does not admit this input.'};
  if(calls){
   const r=tried(m.judge([]).fns,args,options);
   return finish(r?'halts':'unknown',{input:m.call(args),why:[r?'It returned '+r+'.':'It calls '+calls.join(' and ')+', which '+(calls.length>1?'have':'has')+' no halting proof.'],value:r||undefined,keyword:undefined});
  }
  let r=m.run(args,Math.min(10000,options.trips??10000));const one={input:m.call(args)};
  if(r.invalid)return {ok:false,code:r.code,line:f.line,message:r.message};
  const ran=()=>finish(r.halts?'halts':'never',{...one,why:[told(r)],value:r.halts?String(r.error||r.value):undefined,trips:r.trips,keyword:undefined});
  if(!r.unknown)return ran();
  const cell=m.terms.flatMap(t=>{const v=evaluate(t.e,new Map(m.originals.map((p,i)=>[p.name,args[i]])));return [most(t,v),least(t,v)]}),j=m.judge(cell);
  if(j.never)return finish('never',{...one,why:m.because(cell,'never'),keyword:undefined});
  if(j.halts)return finish('halts',{...one,why:m.because(cell,'halts'),keyword:undefined});
  r=m.run(args,options.trips??1000000);if(!r.unknown)return ran();
  const how=m.predict()?.says(args);
  if(f.externalIO&&how==='depends'){
   const p=m.predict(),h=m.tape(p.some.stream(args)),n=m.tape(p.every.stream(args));
   return finish('depends',{...one,why:['The stream decides.',...(h?['It halts if it reads: '+h+'.']:[]),...(n?['It runs forever if it reads: '+n+'.']:[])],keyword:undefined});
  }
  if(f.externalIO&&(how==='halts'||how==='never'))return finish(how,{...one,why:m.streamed()[how][0].why,keyword:undefined});
  if(how==='never'||how==='halts')return finish(how,{...one,why:m.predicted(how)[0].why,keyword:undefined});
  return finish('unknown',{...one,why:[r.trips?'It was still running after '+(r.trips-1)+' trips, and no proof was found either way.':'No proof was found either way.'],keyword:undefined});
 }
 if(!m.samples.length&&base.never)return finish('never',{exact:true,halts:[],never:[{when:'always',why:m.because([],'never')}],unknown:[]});
 const reading=f.externalIO&&m.predict()?m.streamed():null,given=r=>finish(r.verdict,{...r,finite:r.verdict==='depends'&&r.halts.length?offer(r.halts):undefined});
 if(reading?.exact&&!base.halts&&!base.never)return given(reading);   // the quicker way, for a program that reads
 m.solve([],0);
 const halts=m.tidy('halts').map(c=>m.region(c,'halts')),never=m.tidy('never').map(c=>m.region(c,'never'));
 let unknown=m.left.map(m.say),exact=!unknown.length;
 // The machine looks at each case with little effort. The checker looks at the whole program with more, so it can know better.
 if(!exact&&!never.length&&!calls&&!options.fault&&!options.given&&!f.externalIO){
  let g=null;try{g=R.compile(source,{optimize:false,machine:false,entry:options.entry}).at(-1)}catch(e){if(!e?.diagnostic)throw e}
  if(g?.mode==='finite'&&!g.service&&g.name===f.name)return finish('halts',{exact:true,halts:[{when:'always',why:['The checker proves it for the whole program: every loop and every call has an end.']}],never:[],unknown:[]});
 }
 // Without a known input on that side, the two answers cannot be told apart.
 const dark=()=>finish('unknown',{exact:false,halts:[],never:[],unknown:['anything, because '+calls.join(' and ')+(calls.length>1?' have':' has')+' no halting proof']});
 const real=xs=>xs.some(x=>!x.bare),unclear=halts.length&&never.length&&!(real(halts)&&real(never));
 if(exact&&!unclear){
  if(!never.length)return finish('halts',{exact,halts,never,unknown});
  if(!halts.length)return finish('never',{exact,halts,never,unknown});
  return finish('depends',{exact,halts,never,unknown,finite:offer(halts)});
 }
 if(reading)return given(reading);
 // Something is undecided. Try real inputs.
 // A condition can leave only a few inputs too.
 const inside=under(m.originals,f.requires);
 const size=inside.reduce((n,p)=>{const lo=[p.floor,p.domain?.[0]].filter(x=>x!==undefined),hi=[p.ceiling,p.domain?.[1]].filter(x=>x!==undefined);
  return p.type==='int'&&lo.length&&hi.length?n*(hi.reduce((a,b)=>a<b?a:b)-lo.reduce((a,b)=>a>b?a:b)+1n):1n<<64n},1n);
 const cases={halts:[],never:[]};let open=0;
 if(m.runnable){
  const all=size<=BigInt(limits.inputs),list=all?every(inside).filter(m.admitted):m.samples.filter(a=>m.left.some(c=>m.matches(c,a))).slice(0,40);
  let budget=all?3000000:400000,late=[];
  const attempt=(a,trips)=>{
   const r=budget>0?m.run(a,trips):{unknown:true};budget-=r.trips||0;
   if(r.halts)cases.halts.push([a,r]);else if(r.never)cases.never.push([a,r]);else return false;
   return true;
  };
  for(const a of list)if(!attempt(a,all?5000:1500))late.push(a);
  // When every input is tried, the slow ones share what is left.
  if(all&&budget>0)for(const [i,a] of late.entries()){if(!attempt(a,Math.floor(budget/(late.length-i))))open++}else open=late.length;
  if(all&&!open){
   const show=xs=>({when:some(m,xs),count:xs.length,why:[told(xs[0][1])],example:m.call(xs[0][0]),...(options.fault?{args:xs[0][0]}:{}),runs:true});
   const h=cases.halts.length?[show(cases.halts)]:[],n=cases.never.length?[show(cases.never)]:[];
   return finish(!n.length?'halts':!h.length?'never':'depends',{exact:true,halts:h,never:n,unknown:[],tried:list.length});
  }
 }
 if(!f.externalIO&&m.predict()){
  const h=m.predicted('halts'),n=m.predicted('never');
  if(!(h.length&&n.length&&!(real(h)&&real(n))))return finish(!n.length?'halts':!h.length?'never':'depends',{exact:true,halts:h,never:n,unknown:[],finite:h.length&&n.length?offer(h):undefined});
 }
 if(calls&&!halts.length&&!never.length&&!cases.halts.length)return dark();
 if(unclear)return finish('unknown',{exact:false,halts,never,unknown:[...unknown,'whether any input has '+[...halts,...never].find(x=>x.bare).when]});
 const seen=(xs,kind)=>xs.length?[{when:some(m,xs),why:[told(xs[0][1])],example:m.call(xs[0][0]),...(options.fault?{args:xs[0][0]}:{}),runs:true}]:[];
 const h=[...halts,...seen(cases.halts,'halts')],n=[...never,...seen(cases.never,'never')];
 return finish(h.length&&n.length?'depends':'unknown',{exact:false,halts:h,never:n,unknown,finite:halts.length?offer(halts):undefined});
}
// The parameters with the bounds that the requirements put on them.
function under(params,requires){
 const out=params.map(p=>({...p})),turned={'<':'>','<=':'>=','>':'<','>=':'<=','==':'=='};
 const go=e=>{
  if(e.k==='logic'){if(e.op==='and'){go(e.a);go(e.b)}return}
  const [a,b,op]=e.a.k==='name'&&e.b.k==='num'?[e.a,e.b,e.op]:e.b.k==='name'&&e.a.k==='num'?[e.b,e.a,turned[e.op]]:[],p=a&&out.find(p=>p.name===a.name&&p.type==='int');if(!p)return;
  const v=BigInt(b.v),lo=op==='>'?v+1n:op==='>='||op==='=='?v:null,hi=op==='<'?v-1n:op==='<='||op==='=='?v:null;
  if(lo!==null&&(p.floor===undefined||p.floor<lo))p.floor=lo;if(hi!==null&&(p.ceiling===undefined||p.ceiling>hi))p.ceiling=hi;
 };
 for(const s of requires)go(s.e);
 return out;
}
function every(params){
 let out=[[]];
 for(const p of params){
  const lo=[p.floor,p.domain?.[0]].filter(x=>x!==undefined).reduce((a,b)=>a>b?a:b),hi=[p.ceiling,p.domain?.[1]].filter(x=>x!==undefined).reduce((a,b)=>a<b?a:b),vs=[];
  for(let v=lo;v<=hi;v++)vs.push(v);
  out=out.flatMap(a=>vs.map(v=>[...a,v]));
 }
 return out;
}
// A sorted list of integers, written as ranges and steps.
function spans(v){
 const step=v.length>4?v[1]-v[0]:0n;
 if(step>1n&&v.every((x,i)=>!i||x-v[i-1]===step))return v[0]+' to '+v.at(-1)+' in steps of '+step;
 const runs=[];
 for(const x of v){const r=runs.at(-1);if(r&&r[1]+1n===x)r[1]=x;else runs.push([x,x])}
 return runs.slice(0,12).map(([a,b])=>a===b?String(a):b===a+1n?a+', '+b:a+' to '+b).join(', ')+(runs.length>12?' and '+(runs.length-12)+' more groups':'');
}
/* Exactly these inputs, as few boxes: values of the first input that allow the
   same values of the others are written together. */
function boxes(names,rows){
 const by=new Map();
 for(const [x,...more] of rows){if(!by.has(x))by.set(x,[]);by.get(x).push(more)}
 const sort=v=>v.sort((a,b)=>a<b?-1:1);
 if(names.length===1)return [names[0]+' is '+spans(sort([...by.keys()]))];
 const same=new Map();
 for(const [x,more] of by){const inner=boxes(names.slice(1),more),key=JSON.stringify(inner)+(inner.join().includes('more groups')?x:'');if(!same.has(key))same.set(key,{xs:[],inner});same.get(key).xs.push(x)}
 return [...same.values()].flatMap(({xs,inner})=>inner.map(t=>names[0]+' is '+spans(sort(xs))+' and '+t));
}
function some(m,xs){
 if(m.originals.length&&m.originals.every(p=>p.type==='int')&&(m.originals.length===1||xs.length>6)){
  const text=boxes(m.originals.map(p=>p.name),xs.map(([a])=>a));
  if(text.length<=6)return text.join(', or ');
 }
 const names=[...new Set(xs.map(([a])=>m.call(a)))];
 return names.slice(0,6).join(', ')+(names.length>6?' and '+(names.length-6)+' more':'');
}
// Is the program safe under this keyword? The answer itself is the proof of the claim.
const modifier=/^((halt|nohalt|mayhalt|somehalt|splithalt|open|forever|finite) +)?def/;
// The line of the function under another keyword. A condition stays only where it is allowed.
const renamed=(line,keyword)=>{const s=line.replace(modifier,keyword+' def');return ['somehalt','splithalt'].includes(keyword)?s:s.replace(/(\)(?:\s*->[^:#]*?)?)\s+when\s[^:#]*:/,'$1:')};
function accepts(source,f,keyword){
 const src=source.replace(/\r\n/g,'\n').split('\n');
 src[f.line-1]=renamed(src[f.line-1],keyword);
 const r=R.check(src.join('\n'),{trust:true});return r.ok?undefined:r.message;
}
/* The inputs that are proved to halt, as the condition of a somehalt function.
   The compiler must accept the result, or none is offered. */
function promised(source,f,halts){
 const part=c=>c.pass?null:!c.m?c.term?say([c]):c.text:c.r===0n?c.term.text+' % '+c.m+' == 0':c.m===2n?c.term.text+' % 2 != 0':null;
 const usable=halts.filter(h=>!h.bare&&!h.runs&&h.cell.length).map(h=>{
  const odd=h.cell.filter(c=>c.m||c.pass||!c.term),even=h.cell.filter(c=>!odd.includes(c)),parts=[...(even.length?[say(even)]:[]),...odd.map(part)];
  return parts.includes(null)?null:parts.join(' and ');
 }).filter(Boolean);
 for(const when of usable.length>1?[usable.map(x=>x.includes(' and ')?'('+x+')':x).join(' or '),usable[0]]:usable){
  const src=source.replace(/\r\n/g,'\n').split('\n'),at=f.line-1,line=renamed(src[at],'halt').replace(modifier,'somehalt def').replace(/(\)(?:\s*->[^:#]*?)?)\s*:/,'$1 when '+when+':');
  src[at]=line;if(R.check(src.join('\n')).ok)return {when,promise:line.replace(/\s*#.*$/,'').trim()};
 }
 return null;
}
/* The same function with the halting condition as a requirement. The ordinary
   checker must accept the result, or none is offered. */
function finite(source,m,halts){
 const f=m.f,usable=halts.filter(h=>h.cell.length&&!h.cell.some(c=>c.m||c.pass&&!c.plain));
 const plain=h=>say(h.cell).split(' and ').map(c=>{const r=/^(-?\d+) <= (.+) <= (-?\d+)$/.exec(c);return r?r[2]+' >= '+r[1]+' and '+r[2]+' <= '+r[3]:c});
 const tries=[...(usable.length>1&&usable.length===halts.length?[[usable.map(h=>{const p=plain(h).join(' and ');return p.includes(' and ')?'('+p+')':p}).join(' or ')]]:[]),...usable.map(plain)];
 for(const lines of tries){
  const src=source.replace(/\r\n/g,'\n').split('\n'),at=f.line-1;
  src[at]=renamed(src[at],'halt');
  let put=at+1;while(/^\s*require\b/.test(src[put]||''))put++;
  src.splice(put,0,...lines.map(c=>'    require '+c));
  const text=src.join('\n');
  if(R.check(text,{machine:false}).ok)return text;
 }
}
const titles={halts:'HALTS',never:'NEVER HALTS',depends:'DEPENDS ON THE INPUT',unknown:'UNKNOWN'};
function report(r){
 const out=[],put=(...x)=>out.push(...x);
 if(r.input){put(titles[r.verdict]+' · '+r.input,...r.why.map(w=>'  '+w));return out.join('\n')}
 put(titles[r.verdict]+' · '+r.name+(r.exact?'':r.verdict==='unknown'?'':', though not every input was decided'));
 if('broken' in r&&!r.broken)put('','The claim is proved: it halts '+(r.declared==='splithalt'?'exactly ':'')+(r.condition?'when '+r.condition:'when its condition holds')+'.');
 const part=(title,xs)=>{for(const x of xs){
  put('',title+(x.when==='always'?'for every admitted input':'when '+x.when)+(x.runs===true?'   (shown by running)':x.predicted?'   (guessed from small inputs, then proved)':''),...x.why.map(w=>'  '+w));
  if(title==='The stream decides '){
   if(x.ends)put('  Example: '+x.example+' halts if it reads: '+x.ends+'.');
   if(x.runs)put('  Example: '+x.example+' runs forever if it reads: '+x.runs+'.');
  }else if(!x.runs&&x.example)put('  Example: '+x.example+(x.value!==undefined?' returns '+x.value+'.':'.'));
 }};
 part('Halts ',r.halts);part('Never halts ',r.never);part('The stream decides ',r.mixed||[]);
 for(const p of r.proved||[])if(p.time||p.space)put('','Proved'+(p.when==='always'?' for every admitted input':' when '+p.when),...(typeof module!=='undefined'&&module.exports?require('./cost.js'):Cost).spoken(p).map(w=>'  '+w));
 if(r.unknown.length)put('','Not decided: '+r.unknown.map(u=>u==='always'?'every other input':u).join('; ')+'.');
 put('','Keyword: '+r.keyword+' def'+(r.keyword===r.declared?', as declared.':r.declared==='mayhalt'?'. The function makes no claim yet.':'. It is declared '+r.declared+'.'));
 if(r.broken)put('The compiler refuses the claim: '+r.broken);
 if(r.promise&&r.declared!=='somehalt')put('It can make this promise: '+r.promise);
 if(r.refused)put('The compiler does not take it yet: '+r.refused);
 if(r.finite)put('','With this requirement it always halts:','',...r.finite.trimEnd().split('\n').map(l=>'  '+l));
 return out.join('\n');
}
return {decide,report,limits,say};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Halting;
